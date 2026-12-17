"""Independent finite tests for cyclic relabelling and suffix and fixed box lifting.

Over F_2, fix the four spaces V_i of one-variable factors. The tensors
decomposable using these spaces are exactly those vanishing in the product
of the four quotient spaces. Compute all possible support points by column
dependencies in that quotient, without using any properties of the boxes.
Check the lifted vertex costs at every such point.

Only standard Python 3.10 or later is needed. This tests small cases,
and does not prove the general theorem.
"""
from itertools import permutations, product
from math import factorial
from functools import cache
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def span(generators):
    ans = {0}
    for g in generators:
        ans |= {v ^ g for v in ans}
    return ans


def possible_entries(spaces, progressions):
    """Quotient projection via a basis of the binary orthogonal complement."""
    n = max(max(t) for t in progressions) + 1
    images = []
    for V in spaces:
        B = []
        known = {0}
        for x in range(1, 1 << n):
            if x in known or any((x & v).bit_count() % 2 for v in V):
                continue
            B.append(x)
            known |= {v ^ x for v in known}
        assert len(known) * len(V) == 1 << n
        images.append((len(B), [[j for j, v in enumerate(B) if v >> a & 1] for a in range(n)]))

    # Reduce columns, recording dependency supports as a second bit mask.
    pivots = {}
    possible = 0
    for j, t in enumerate(progressions):
        # Tensor product in a fixed coordinate order.
        col, size = 1, 1
        for (dim, labels), x in zip(images, t):
            col = sum(col << (z * size) for z in labels[x])
            size *= dim
        mark = 1 << j
        while col:
            r = col.bit_length()
            if r not in pivots:
                pivots[r] = col, mark
                break
            v, w = pivots[r]
            col ^= v
            mark ^= w
        else:
            possible |= mark
    return [t for j, t in enumerate(progressions) if possible >> j & 1]


def lifts(V, h, q, sign):
    """Sum cyclic window costs over all q! orders. Store multiples of 1/h."""
    out = [0] * (h*q)
    for s in permutations(range(q)):
        suffix = 0
        for c in reversed(s):
            # This component is one H-fibre of h consecutive bits.
            K = {(v >> (c*h)) & ((1 << h)-1) for v in V if v & suffix == 0}
            suffix |= ((1 << h)-1) << (c*h)
            for a in range(h):
                mask = 0
                for t in range(h):
                    if not any(v >> a & 1 and not v & mask for v in K):
                        break
                    out[c*h+a] += 1
                    mask |= 1 << ((a + sign*(t+1)) % h)
    assert sum(out) == factorial(q) * h * (len(V).bit_length()-1)
    return out


@cache
def isolating(q):
    """All four-component boxes at zero, including smaller ones."""
    out = []
    for box in product(range(1, 1 << q, 2), repeat=4):
        if all(any(not (C >> ((x+i*d) % q)) & 1 for i, C in enumerate(box))
               for x, d in product(range(q), repeat=2) if x or d):
            out.append(box)
    assert out
    return out


def fixed_costs(V, h, q, sign, C):
    """Cyclic costs times h for all translates of just one component."""
    ans = []
    total = 0
    H = (1 << h)-1
    for a in range(q):
        other = sum(H << (h*((a+j) % q)) for j in range(1, q) if C >> j & 1)
        kernel = {(v >> (h*a)) & H for v in V if not v & other}
        # Ascertain the rank difference directly from the two restriction images.
        whole = other | (H << (h*a))
        k = len({v & whole for v in V}).bit_length() - len({v & other for v in V}).bit_length()
        assert 1 << k == len(kernel)
        total += k
        for b in range(h):
            width = 0
            for v in kernel:
                if (v >> b) & 1:
                    first = next((t for t in range(1, h) if v >> ((b+sign*t) % h) & 1), h)
                    width = max(width, first)
            ans.append(width)
    assert sum(ans) == h * total
    return ans


def fixed_check(spaces, h, q, valid):
    by_component = [{C: fixed_costs(V, h, q, sign, C)
                     for C in range(1, 1 << q, 2)}
                    for V, sign in zip(spaces, (1, -1, -1, 1))]
    for box in isolating(q):
        tables = [d[C] for d, C in zip(by_component, box)]
        assert sum(map(sum, tables)) % h == 0
        for t in valid:
            assert sum(row[x] for row, x in zip(tables, t)) >= h


def sample(h, q):
    # q = 2 or 3, so the uniform affine group is the full symmetric group.
    n = h*q
    rng = Random(1000*h+q)
    progs = [tuple(((b+i*d) % h) + h*((u+i*v) % q) for i in range(4))
             for b, d, u, v in product(range(h), range(h), range(q), range(q))]
    assert len(set(progs)) == n*n
    seen = partial = 0
    for trial in range(64):
        sizes = [0]*4
        for _ in range(n-1-(trial % 3)):
            sizes[rng.randrange(4)] += 1
        if trial % 2:
            spaces = [span(rng.randrange(1 << n) for _ in range(d)) for d in sizes]
        else:
            spaces = [span(1 << x for x in rng.sample(range(n), d)) for d in sizes]
        costs = [lifts(V, h, q, a) for V, a in zip(spaces, [1,-1,-1,1])]
        valid = possible_entries(spaces, progs)
        fixed_check(spaces, h, q, valid)
        for t in valid:
            assert sum(v[x] for v, x in zip(costs, t)) >= factorial(q)*h
            seen += 1
        partial += 0 < len(valid) < n*n
    assert partial > 0
    print(f'Z/{h} x Z/{q}: {seen} possible support entries, {partial} proper nonempty supports, '
          f'{len(isolating(q))} fixed boxes per trial')


def cyclic_minimum():
    for n in range(1, 65):
        double = {(2*y) % n for y in range(n)}
        reps = {t: next(y for y in range(n) if (2*y) % n == t) for t in double}
        edges = [(y, -t % n, y) for t, y in reps.items()]
        assert all(sum(e) % n == 0 for e in edges)
        assert all(len(set(a)) == len(double) for a in zip(*edges))
        assert len(double) == (n if n % 2 else n//2)
        # The proposed factorisation of the indicator has one slice per t.
        assert {(x, y, (2*y-x) % n) for x, y in product(range(n), repeat=2)} == {
            (x, y, (t-x) % n) for t in double for x in range(n)
            for y in range(n) if 2*y % n == t}
    print('Three-term matching and indicator factorisation passed through order 64')


if __name__ == '__main__':
    cyclic_minimum()
    for h, q in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]:
        sample(h, q)
