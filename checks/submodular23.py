"""Check the submodular inequality on Z/23 in Section 5.

A node is an affine orbit of subsets. Accumulate the formal coefficients
of an affine-invariant function on the nodes, using integers throughout.
"""
from collections import Counter
from functools import cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P = 23
ALL = (1 << P) - 1
TABLE = Path(__file__).resolve().parents[1] / "critical" / "submodular23.txt"


@cache
def orbit(mask):
    """Least bit mask among all 506 affine images."""
    best = ALL
    for u in range(1, P):
        t = sum(1 << (u*x % P) for x in range(P) if (mask >> x) & 1)
        for _ in range(P):
            best = min(best, t)
            t = (t >> 1) | ((t & 1) << (P-1))
    return best


def verify(text):
    lines = text.splitlines()
    assert len(lines) == 388
    D = int(lines[0])
    assert D > 0
    counts, coeff = Counter(), Counter()
    W = 0
    assert len(set(lines[1:])) == 387
    for row in lines[1:]:
        kind, weight, *args = row.split()
        w = int(weight)
        assert w > 0
        counts[kind] += 1
        if kind == "B":
            box = list(map(int, args))
            assert len(box) == 4 and all(0 < c <= ALL and c & 1 for c in box)
            assert sum(c.bit_count() for c in box) == 2*P+2
            for x in range(P):
                for d in range(P):
                    if x or d:
                        assert any((c >> ((x+i*d) % P)) & 1 == 0 for i, c in enumerate(box))
            for c in box:
                coeff[orbit(c)] += w
                coeff[orbit(c-1)] -= w
            W += w
        elif kind == "M":
            a, x = map(int, args)
            assert (a, x) == (ALL, 0)
            coeff[orbit(a)] += w
            coeff[orbit(a ^ (1 << x))] -= w
        else:
            assert kind == "S"
            a, x, y = map(int, args)
            assert 0 < a <= ALL and 0 <= x < y < P
            assert a & (1 << x) and a & (1 << y)
            b, c = a ^ (1 << x), a ^ (1 << y)
            coeff[orbit(b)] += w
            coeff[orbit(c)] += w
            coeff[orbit(b & c)] -= w
            coeff[orbit(a)] -= w
    assert {s: w for s, w in coeff.items() if w} == {ALL: D, 0: -D}
    assert counts == {"B": 333, "M": 1, "S": 53}
    assert 1015 * P * D < 1016 * 4 * W <= 1016 * P * D
    # For every positive integer in the claimed range, including 529.
    assert all(4 * W * m > P * D * (m-1) for m in range(1, 1017))
    return D, W


if __name__ == "__main__":
    import sys
    if len(sys.argv) != 1:
        sys.exit("This program reads critical/submodular23.txt and takes no arguments.")
    D, W = verify(TABLE.read_text(encoding="ascii"))
    print("Z/23: 333 isolating boxes, 1 monotonicity and 53 submodularity terms")
    print(f"Exact factor 4W/(23D) = {4*W}/{P*D} > 1015/1016")
    print(f"At m = 529, 92W - 528D = {92*W - 528*D} > 0")
