"""Exact check of fractional certificates for four-term progressions in Z_p.

Standard library only.  Usage: python3 -B verify.py cert_*.txt (all eight files)

A certificate file lists total orders of Z_p with rational weights for each position
i = 1..4, and boxes at 0 with rational weights.  Write Aff for the maps x -> ux + v
(u != 0).  The certificate means:

  Lambda_i = law of  g(s)  where s is a listed order of position i chosen with its
             weight and g is uniform in Aff  (g(s) orders g(x) as s orders x);
  nu_c     = law of  c + u*B  where B is a listed box chosen with its weight and u is
             uniform among units.

The program checks, with exact arithmetic,
  (1) weights are positive and sum to 1 for each position and for the boxes;
  (2) every box B = (B_1,..,B_4) has 0 in each B_i, and B_1 x B_2 x B_3 x B_4 holds no
      progression (b, b+d, b+2d, b+3d) of Z_p other than (0,0,0,0);
  (3) for each position i and each class k of subsets of Z_p containing 0 under
      dilation, the weight of boxes with B_i in k equals
         sum over listed orders s of position i of  weight(s) * #{c : U_c(s) - c in k} / p,
      where U_c(s) = {x : x >=_s c}.
By (3), for every c the i-th set of a nu_c-random box has the law of the up-set at c
of a Lambda_i-random order (both are uniform on each dilation class, with equal class
masses).  So (1)-(3) say exactly that (Lambda_i, nu_c) is a fractional certificate.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)


def check(path, expected=None):
    p = None; orders = []; boxes = []
    with open(path, encoding="ascii") as data:
        for line in data:
            t = line.split("#", 1)[0].split()
            if not t:
                continue
            if t[0] == "p":
                assert p is None and len(t) == 2
                p = int(t[1])
                assert p in PRIMES and (expected is None or p == expected), "wrong prime"
            elif t[0] == "order":
                assert p is not None and len(t) == 3 + p and 1 <= int(t[1]) <= 4
                orders.append((int(t[1]), Fraction(t[2]), tuple(map(int, t[3:]))))
            elif t[0] == "box":
                assert p is not None and len(t) == 6
                boxes.append((Fraction(t[1]), tuple(map(int, t[2:]))))
            else:
                raise ValueError(f"unknown keyword {t[0]}")
    K = 4
    assert p is not None
    assert len({(j, o) for j, w, o in orders}) == len(orders), "duplicate order"
    assert len({B for w, B in boxes}) == len(boxes), "duplicate box"
    units = [u for u in range(1, p)]

    @lru_cache(maxsize=None)
    def canon(A):
        return min(sum(1 << (u * x % p) for x in range(p) if A >> x & 1) for u in units)

    # (1)
    for i in range(1, K + 1):
        ws = [w for (j, w, o) in orders if j == i]
        assert ws and all(w > 0 for w in ws) and sum(ws) == 1, f"position {i} weights"
    assert all(w > 0 for w, _ in boxes) and sum(w for w, _ in boxes) == 1, "box weights"
    for (j, w, o) in orders:
        assert sorted(o) == list(range(p)), "not an order"
    # (2)
    aps = [tuple((b + i * d) % p for i in range(K)) for b in range(p) for d in range(p)]
    for w, B in boxes:
        assert all(B[i] & 1 for i in range(K)), "0 missing"
        assert all(0 < B[i] < (1 << p) for i in range(K))
        assert sum(m.bit_count() for m in B) == 2*p+2
        inside = [t for t in aps if all(B[i] >> t[i] & 1 for i in range(K))]
        assert inside == [(0,) * K], f"box {B} holds {inside}"
    # (3)
    for i in range(1, K + 1):
        lhs = {}
        for w, B in boxes:
            k = canon(B[i - 1]); lhs[k] = lhs.get(k, 0) + w
        rhs = {}
        for (j, w, o) in orders:
            if j != i: continue
            U = 0
            for c in reversed(o):
                U |= 1 << c
                k = canon(sum(1 << ((x - c) % p) for x in range(p) if U >> x & 1))
                rhs[k] = rhs.get(k, 0) + w / p
        keys = set(lhs) | set(rhs)
        assert all(lhs.get(k, 0) == rhs.get(k, 0) for k in keys), f"marginal mismatch at position {i}"
    print(f"{path}: Z_{p}, {len(orders)} orders, {len(boxes)} boxes: valid fractional certificate")


if __name__ == "__main__":
    expected = {f"cert_{p}.txt": p for p in PRIMES}
    paths = [Path(x) for x in sys.argv[1:]]
    if sorted(p.name for p in paths) != sorted(expected):
        sys.exit("Supply each of the eight cert_*.txt files exactly once")
    for path in paths:
        check(path, expected[path.name])
    print("verify.py passed")
