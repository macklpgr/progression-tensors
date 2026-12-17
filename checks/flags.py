"""Small tests of the weighted-flag proof. Python standard library only.

Check the triangular basis change on every ordered binary basis of dimension
three under all six coordinate orders. Verify character projections for a
group of order three over F_4 and suffix coupling at all nine progressions.
These test ingredients of Theorem 15.
"""
from itertools import permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def span(vectors):
    S = {0}
    for v in vectors:
        S |= {v ^ w for w in S}
    return S


def test_flags():
    count = 0
    for basis in permutations(range(1, 8), 3):
        if len(span(basis)) < 8:
            continue
        for order in permutations(range(3)):
            # Columns are given in decreasing weight order. Eliminate earlier
            # pivots to obtain an upper triangular matrix after relabelling.
            cols = {}
            for i, v in enumerate(basis):
                for c in reversed(order):
                    if v >> c & 1:
                        if c in cols:
                            v ^= cols[c]
                        else:
                            cols[c] = v
                            break
                assert span(cols.values()) == span(basis[:i+1])
            for i, c in enumerate(order):
                assert span(cols[d] for d in order[:i+1]) == span(1 << d for d in order[:i+1])
                dual, = [v for v in range(8)
                         if all((v & cols[d]).bit_count() % 2 == int(c == d) for d in order)]
                assert dual >> c & 1
                assert not any(dual >> d & 1 for d in order[:i])
            count += 1
    assert count == 1008
    print(count, 'complete flag and coordinate order pairs passed')


def test_characters():
    # F_4 = F_2[t]/(t^2+t+1). Its nonzero elements are 1,t,t^2.
    powers = [1, 2, 3]
    for unit, h, y in product((1, -1), range(3), range(3)):
        total = 0
        for k in range(3):
            total ^= powers[k*unit*(y-h) % 3]
        # 3 = 1 in the coefficient field.
        assert total == int(h == y)
    print('Character projections on Z/3 over F_4 passed')


def test_coupling():
    Q = set(range(3))
    A, B = {0, 1}, {0, 2}
    boxes = [({0}, {0}, Q, Q), (A, A, A, B), (Q, Q, {0}, {0})]
    progs = [tuple((a+i*d) % 3 for i in range(4)) for a, d in product(Q, repeat=2)]
    for q in progs:
        laws = [Counter() for _ in range(4)]
        for box, u in product(boxes, (1, 2)):
            shifted = [frozenset((c+u*x) % 3 for x in S) for c, S in zip(q, box)]
            assert [r for r in progs if all(y in S for y, S in zip(r, shifted))] == [q]
            for law, S in zip(laws, shifted):
                law[S] += 1
        for law, c in zip(laws, q):
            assert law == Counter(frozenset(s[s.index(c):]) for s in permutations(Q))
    print('Suffix laws and isolation at every four-term progression on Z/3 passed')


if __name__ == '__main__':
    test_flags()
    test_characters()
    test_coupling()
