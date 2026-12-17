"""Exercise both verifiers on equivalent encodings and corrupt input."""
import subprocess
import sys
from pathlib import Path

import expand23
import submodular23

if not __debug__:
    raise RuntimeError("Checks require assertions")


def run():
    rows = submodular23.TABLE.read_text(encoding="ascii").splitlines()
    # Reversing summation and multiplying the entire identity by two preserves it.
    doubled = [str(2 * int(rows[0]))]
    for row in reversed(rows[1:]):
        tag, weight, *args = row.split()
        doubled.append(" ".join([tag, str(2 * int(weight)), *args]))
    boxes = [i for i, r in enumerate(rows) if r.startswith("B ")]
    m = next(i for i, r in enumerate(rows) if r.startswith("M "))
    s = next(i for i, r in enumerate(rows) if r.startswith("S "))
    box = boxes[0]
    w, *args = map(int, rows[box].split()[1:])
    corrupt = [
        (0, str(int(rows[0])+1)),
        (box, "B 1 4095 4095 4095 4095"),  # right sizes, many progressions
        (box, "B 1 4094 4095 4095 8191"),  # no zero in the first component
        (box, "B 1 8388609 1 1 1"),
        (box, rows[boxes[1]]),
        (box, rows[box].replace(str(w), str(w + 1), 1)),
        (box, rows[box].replace(str(w), "0", 1)),
        (m, "M 1 8388607 0"),
        (m, "M -1 8388607 0"),
        (s, "S 1 3 0 0"),
        (s, "S 1 3 0 2"),
        (s, "X 1 3 0 1"),
        (s, "S 1 3 0 1 2"),
    ]
    for verify in (submodular23.verify, expand23.expand):
        verify("\n".join(doubled))
        for i, replacement in corrupt:
            edited = list(rows)
            edited[i] = replacement
            try:
                verify("\n".join(edited))
            except (AssertionError, ValueError):
                continue
            raise AssertionError(f"{verify.__module__} accepted row {i+1}: {replacement}")
        # Refuse optimized imports as well as optimized CLI calls.
        result = subprocess.run([sys.executable, "-B", "-O", "-c", f"import {verify.__module__}"],
                                cwd=Path(__file__).resolve().parent, capture_output=True, text=True)
        assert result.returncode and "RuntimeError" in result.stderr and "assertion" in result.stderr
    print(f"Both Z/23 checks accepted the scaled identity and rejected {len(corrupt)} mutations each")


if __name__ == "__main__":
    run()
