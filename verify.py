"""Run the finite proofs, exhaustive searches and control tests offline.

Only the Python standard library and a C++17 compiler are required.
For the separate Lean proofs use formal/replay.py.
"""
import os
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PYTHON = [sys.executable, "-B", "-u"]
TABLES = [f"critical/cert_{p}.txt" for p in (2, 3, 5, 7, 11, 13, 17, 19)]


def require(value, message):
    if not value:
        raise SystemExit(message)


def python(file, *args):
    print(f"\n{file}", flush=True)
    run([*PYTHON, file, *args], cwd=ROOT, check=True)


def check_tables():
    actual = {p.name for p in (ROOT / "critical").glob("*.txt")}
    require(actual == {Path(t).name for t in TABLES} | {"submodular23.txt"},
            "Expected the eight order tables and the Z/23 identity")
    for file in ("critical/verify.py", "fraccheck/fraccert.py"):
        python(file, *TABLES)
        for bad in ([], TABLES[:-1], TABLES[:-1] + [TABLES[0]]):
            r = run([*PYTHON, file, *bad], cwd=ROOT, capture_output=True)
            require(r.returncode != 0, f"{file} accepted an incomplete list")
    python("checks/submodular23.py")
    python("checks/expand23.py")


def searches():
    with TemporaryDirectory() as work:
        exe = str(Path(work) / "search")
        run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
             str(ROOT / "checks/search.cpp"), "-o", exe], check=True)
        for n, nodes in [(5, 535), (7, 22121), (11, 5161592)]:
            p = run([exe, str(n), "4", "1", str(int(n == 11))],
                    text=True, capture_output=True, check=True)
            require(p.stdout.strip() == f"NONE ({nodes} nodes)", f"Unexpected Z/{n} search result")
            print(f"Z/{n}, four orders: {p.stdout.strip()}", flush=True)
        for n, k, normalize in [(2, 4, 1), (4, 4, 0), (5, 5, 1), (7, 5, 1), (8, 4, 0)]:
            p = run([exe, str(n), str(k), str(normalize), "0"],
                    text=True, capture_output=True, check=True)
            first, *lines = p.stdout.splitlines()
            require(first.startswith("FOUND ") and first.endswith("verified: yes") and len(lines) == k,
                    f"Missing positive control for Z/{n}")
            orders = [list(map(int, line.split())) for line in lines]
            require(all(sorted(s) == list(range(n)) for s in orders), "Expected permutations")
            for a in range(n):
                for x in range(n):
                    for d in range(n):
                        if (x, d) != (a, 0):
                            require(any(s.index((x+i*d) % n) < s.index(a) for i, s in enumerate(orders)),
                                    f"Invalid witness for Z/{n}")
            print(f"Z/{n}, {k} orders: independent witness check passed")
        for invalid in ("4 4 1 0", "4 4 0 1", "5 5 1 1", "3x 4 1 0", "3 4 2 0"):
            p = run([exe, *invalid.split()], capture_output=True)
            require(p.returncode == 1, f"Wrong exit status for {invalid}")


if __name__ == "__main__":
    require(__debug__, "Run with assertions enabled")
    require(sys.version_info >= (3, 10), "Use Python 3.10 or later")
    require(len(sys.argv) == 1, "Run python3 -B verify.py with no arguments")
    check_tables()
    searches()
    for file in ("checks/check.py", "checks/windows.py", "checks/lifting.py", "checks/flags.py",
                 "checks/flows.py", "checks/controls23.py", "fraccheck/controls.py"):
        python(file)
    print("\nAll finite checks passed. Lean and PDF builds are separate.")
