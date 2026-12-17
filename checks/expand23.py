"""Independent check for Section 5, with no orbit representatives.

Use all four position maps, all dilations, and all translated subsets of
Z/23. Check the identity separately for each of the four positions.
"""
from collections import Counter
from functools import cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Checks require assertions")

q = 23
U = range(q)
whole = (1 << q) - 1
path = Path(__file__).resolve().parents[1] / 'critical' / 'submodular23.txt'


def points(m):
    assert 0 <= m <= whole
    return [i for i in U if m & (1 << i)]


def mask(A):
    return sum(1 << a for a in A)


@cache
def times(m, u):
    return mask((x*u) % q for x in points(m))


# Bits encode (x,d) by q*x+d. Bit zero is the constant progression at zero.
inc = [[0]*q for _ in U[:4]]
for x in U:
    for d in U:
        for i in range(4):
            inc[i][(x+i*d) % q] |= 1 << (q*x+d)


@cache
def hits(i, m):
    return sum(inc[i][x] for x in points(m))


def expand(text):
    header, *rows = text.splitlines()
    assert len(set(rows)) == len(rows) == 387
    assert Counter(row.split()[0] for row in rows) == {"B":333, "M":1, "S":53}
    target = int(header)
    tables = [Counter() for _ in range(4)]
    extra = Counter()
    count = mass = 0
    for line in rows:
        op, *values = line.split()
        w, *arg = map(int, values)
        assert w >= 1
        if op == 'B':
            mass += w
            a, b, c, d = arg
            assert sum(len(points(z)) for z in arg) == 48
            pair = times(b, 3), a, times(d, -1), times(c, -3)
            for C in (arg, arg[::-1], pair, pair[::-1]):
                for u in U[1:]:
                    r = (1 << (q*q)) - 1
                    for i, z in enumerate(C):
                        m = times(z, u)
                        r &= hits(i, m)
                        tables[i][m] += w
                        tables[i][m & ~1] -= w
                    assert r == 1
                    count += 1
        else:
            # Build the elementary inequalities from actual sets.
            A = set(points(arg[0]))
            if op == 'S':
                _, i, j = arg
                assert i < j and {i,j} <= A
                L, R = A - {i}, A - {j}
                terms = [(L, w), (R, w), (L | R, -w), (L & R, -w)]
            else:
                assert op == 'M'
                _, i = arg
                assert A == set(U) and i == 0
                terms = [(A, w), (A - {i}, -w)]
            for S, value in terms:
                for u in U[1:]:
                    extra[times(mask(S), u)] += value

    assert count == 333*4*22
    assert 0 < 1015*q*target < 1016*4*mass <= 1016*q*target
    for table in tables:
        table.update(extra)
        # Expand all shifts explicitly. No affine or dilation classes.
        totals = Counter()
        for S, value in table.items():
            if value:
                for t in U:
                    totals[((S << t) & whole) | (S >> (q-t))] += value
        scale = q*(q-1)*target
        assert totals.pop(whole) == scale and totals.pop(0) == -scale
        assert all(v == 0 for v in totals.values())
    print(f'{count:,} transformed boxes isolated at zero, all four expanded identities passed')


if __name__ == '__main__':
    import sys
    if len(sys.argv) != 1:
        sys.exit("This program reads critical/submodular23.txt and takes no arguments.")
    expand(path.read_text(encoding="ascii"))
