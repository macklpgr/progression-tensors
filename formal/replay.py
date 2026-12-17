"""Build the six modules in a clean directory and check each axiom report."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

MODULES = dict(SliceRank=9, Certificate=8, Cyclic=7, TwoPower=6, Main=13, Sharp=4)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def replay():
    root = Path(__file__).resolve().parent
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    require(lean, "Provide the Lean 4.24.0 binary in LEAN or PATH.")
    lean = str(Path(lean).absolute())
    deps = [str(Path(d).resolve()) for d in os.getenv("LEAN_PATH", "").split(os.pathsep) if d]
    require(deps, "Set LEAN_PATH to the built Mathlib dependencies.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require(re.search(r"\bversion 4\.24\.0\b", version), version)
    print(version, flush=True)
    require({s.stem for s in root.glob("*.lean")} == set(MODULES), "Unexpected set of Lean files")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, *deps]))
        for module, count in MODULES.items():
            source = root / (module + ".lean")
            content = source.read_bytes()
            print(module, hashlib.sha256(content).hexdigest(), flush=True)
            (work / source.name).write_bytes(content)
            names = re.findall(r"^#print axioms\s+(\S+)", content.decode(), re.M)
            require(len(names) == len(set(names)) == count, f"Unexpected axiom directives in {module}")
            proc = subprocess.run([lean, "-j1", "-o", module + ".olean", source.name],
                                  cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            print(proc.stdout, end="", flush=True)
            require(proc.returncode == 0 and (work / (module + ".olean")).is_file(),
                    f"Lean failed on {module}")
            lines = proc.stdout.strip().splitlines()
            require(len(lines) == count, f"Unexpected Lean output in {module}")
            for name, line in zip(names, lines):
                pattern = (rf"'{re.escape(name)}' (?:does not depend on any axioms|"
                           r"depends on axioms: \[([^\]]*)\])")
                match = re.fullmatch(pattern, line)
                require(match is not None, f"Missing axiom report for {name}")
                axioms = set(match[1].split(", ")) if match[1] else set()
                require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {axioms - ALLOWED}")
    print(f"{len(MODULES)} modules, {sum(MODULES.values())} axiom reports checked")


if __name__ == "__main__":
    replay()
