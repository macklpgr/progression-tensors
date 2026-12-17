"""Recover the two subset flows of Section 5 from the final box lists.

Independently checks position symmetry and rational flow conservation. The
two certificate verifiers are still needed for the actual suffix laws.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def test(p, expected):
    full = (1 << p) - 1

    @lru_cache(None)
    def dil(m, u):
        return sum(1 << (u*x % p) for x in range(p) if m >> x & 1)

    @lru_cache(None)
    def affine_class(m):
        rotations = [(m >> v) | ((m << (p-v)) & full) for v in range(p)]
        return min(dil(rot, u) for rot in rotations if rot & 1 for u in range(1, p)) if m else 0

    def canonical(box):
        return min(tuple(dil(m, u) for m in box) for u in range(1, p))

    def orbit(box):
        a, b, c, d = box
        other = (dil(b, 3), a, dil(d, -1), dil(c, -3))
        return {canonical(B) for B in (box, box[::-1], other, other[::-1])}

    # Verify that the two generators preserve the relation.
    progs = {(x, (x+d) % p, (x+2*d) % p, (x+3*d) % p)
             for x in range(p) for d in range(p)}
    assert {z[::-1] for z in progs} == progs
    assert {(3*b % p, a, -d % p, -3*c % p) for a, b, c, d in progs} == progs

    path = Path(__file__).resolve().parents[1] / 'critical' / f'cert_{p}.txt'
    weights = Counter()
    for row in path.read_text().splitlines():
        if row.startswith('box '):
            _, w, *components = row.split()
            weights[canonical(tuple(map(int, components)))] += Fraction(w)
    assert sum(weights.values()) == 1
    balance = Counter()
    count = 0
    while weights:
        B = next(iter(weights))
        w = weights[B]
        orb = orbit(B)
        for C in orb:
            mass = weights.pop(C)
            assert mass == w
        for m in B:
            value = w * len(orb) * p / 4
            balance[affine_class(m)] += value
            balance[affine_class(m ^ 1)] -= value
        count += 1
    assert count == expected
    assert {C: w for C, w in balance.items() if w} == {full: 1, 0: -1}
    print(f'Z/{p}: rational unit flow recovered from {count} box orbits')


if __name__ == '__main__':
    test(17, 117)
    test(19, 571)
