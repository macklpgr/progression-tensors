"""Checks for the paper "Five orders for progression tensors".

Standard library only, Python 3.10 or later.  Run from any folder:

    python3 -B check.py           # about a minute
    python3 -B check.py --quick   # smaller ranges, a few seconds

A certificate of length k on a finite abelian group G is a list of k total
orders on G such that for every a in G and every pair (x, d) other than
(a, 0) some term x + i*d lies strictly below a in the i-th order.  An order
is given by a sort key (smaller key = lower).  The program checks:

  1. Theorem 2: the five orders certify Z/n for every odd n up to a bound,
     and each half of the case split uses only the positions it names.
  2. Lemma 5, Theorem 1 and Theorem 6: the construction of the extension
     lemma, run along chains of subgroups and over products of cyclic
     groups, certifies every group in a list at length five, and every
     2-group in a list at length four.  On Z/2^m it equals bit reversal.
  3. Proposition 7: no length-four certificate on Z/3, by running over all
     6^4 tuples of orders.  Also none of length three on Z/2 and Z/3.
  4. Lemma 8: the bound (k-2)(p-1) on boxes, by exhaustion for small p, k.
  5. Proposition 10 for p = 5 and 7 by search, with a second method at 5.
     Both use only the definition. The case p = 11 is in search.cpp.
  6. Remark in Section 7: forward and reverse cut orders, the family of
     Tao and Sawin with free cut points, give no length-five certificate on
     Z/7, Z/11, Z/13 and do give one of length six.
  7. Borst's seven orders (r, r, s, r, s, s, s) certify Z/n for n <= 60, and
     his six orders (s, s, r, s, r, r) certify Z/7 but not Z/8 or Z/9.
"""
import itertools
import math
import sys
import time

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

if sys.argv[1:] not in ([], ["--quick"]):
    sys.exit("Usage: check.py [--quick]")
QUICK = "--quick" in sys.argv


# ------------------------------------------------------------ groups

def group(mods):
    """Elements of Z/m_1 x ... x Z/m_r as tuples, with an index."""
    elems = list(itertools.product(*[range(m) for m in mods]))
    return elems, {g: j for j, g in enumerate(elems)}


def violations(mods, keys):
    """Number of (a, x, d) with (x, d) != (a, 0) and x + i d >=_i a for all i.

    For each progression the set of dominated a is the intersection of the
    down-sets of its terms, computed as bitmasks."""
    elems, index = group(mods)
    N = len(elems)
    k = len(keys)
    down = []
    for key in keys:
        assert len(key) == N and len(set(key)) == N, "orders must be total"
        masks = [0] * N
        acc = 0
        for j in sorted(range(N), key=lambda j: key[j]):
            acc |= 1 << j
            masks[j] = acc
        down.append(masks)
    bad = 0
    for x in elems:
        for d in elems:
            dom = (1 << N) - 1
            t = x
            for i in range(k):
                dom &= down[i][index[t]]
                if not dom:
                    break
                t = tuple((u + v) % m for u, v, m in zip(t, d, mods))
            if dom and not any(d):
                dom &= ~(1 << index[x])      # (x, 0) dominates x: allowed
            bad += bin(dom).count("1")
    return bad


# -------------------------------------------- the orders of the paper

def five_orders(n):
    """Theorem 2 on Z/n, n odd: keys for positions 0..4."""
    h = (n - 1) // 2
    k0 = [y for y in range(n)]
    k1 = [(y + h) % n for y in range(n)]
    k2 = [-((2 * y) % n) for y in range(n)]
    return [k0, k1, k2, k1, k0]


def prime_keys(p, k):
    """A certificate of length k on Z/p: Theorem 2 for odd p (k >= 5),
    Lemma 5(b) for p = 2 (k >= 4).  Extra positions repeat the last one."""
    if p == 2:
        base = [[1, 0], [1, 0], [0, 1], [0, 1]]       # 1 < 0, then 0 < 1
    else:
        base = five_orders(p)
    assert k >= len(base)
    return base + [base[-1]] * (k - len(base))


def chain_keys(primes, k):
    """Extension lemma along Z/n > p1 Z/n > p1 p2 Z/n > ..., n = prod(primes).

    Write y = c0 + p1 c1 + p1 p2 c2 + ... with 0 <= cj < p_{j+1}.  The
    quotient by p1 Z/n is Z/p1, the coset representatives are 0..p1-1, and
    the subgroup p1 Z/n is identified with Z/(n/p1) by division by p1.  So
    the order of the lemma compares c0 first, then the rest recursively."""
    n = 1
    for p in primes:
        n *= p
    base = [prime_keys(p, k) for p in primes]
    keys = []
    for i in range(k):
        key = []
        for y in range(n):
            digits = []
            for j, p in enumerate(primes):
                digits.append(base[j][i][y % p])
                y //= p
            key.append(tuple(digits))
        keys.append(key)
    return n, keys


def product_keys(factor_primes, k):
    """Lexicographic product of chain certificates on the cyclic factors.
    This is the extension lemma with H the product of the later factors."""
    parts = [chain_keys(ps, k) for ps in factor_primes]
    mods = [n for n, _ in parts]
    elems, _ = group(mods)
    keys = [[tuple(parts[f][1][i][g[f]] for f in range(len(parts))) for g in elems]
            for i in range(k)]
    return mods, keys


def bitrev(y, m):
    r = 0
    for _ in range(m):
        r, y = 2 * r + (y & 1), y >> 1
    return r


# -------------------------------------------------------------- checks

def check_theorem_2():
    top = 81 if QUICK else 301
    for n in range(1, top + 1, 2):
        assert violations([n], five_orders(n)) == 0, n
    print(f"1. Theorem 2: the five orders certify Z/n for every odd n <= {top}")
    for n in (3, 7, 9, 11, 15, 25, 27):
        h = (n - 1) // 2
        key = five_orders(n)
        for a in range(n):
            used = (1, 2, 3) if a <= h else (0, 2, 4)
            for x in range(n):
                for d in range(n):
                    if (x, d) != (a, 0):
                        assert any(key[i][(x + i * d) % n] < key[i][a] for i in used)
    print("   case <a> <= h settled by positions 1,2,3 and case <a> > h by 0,2,4"
          " (n = 3, 7, 9, 11, 15, 25, 27)")
    n = 11
    bad = five_orders(n)
    bad[2] = list(range(n))
    assert violations([n], bad) > 0
    print("   control: with the usual order in position 2 it fails on Z/11")


def check_extension():
    # cyclic groups along several chains, including different prime orders
    chains = [[2], [3], [2, 2], [2, 3], [3, 2], [5, 2], [2, 2, 2], [3, 3], [2, 2, 3],
              [3, 2, 2], [2, 3, 2], [7, 2], [2, 2, 2, 2], [5, 3], [3, 5], [2, 2, 2, 3],
              [3, 3, 2], [13], [2, 7], [2, 2, 2, 2, 2]]
    if QUICK:
        chains = chains[:12]
    for ps in chains:
        n, keys = chain_keys(ps, 5)
        assert violations([n], keys) == 0, ps
        n, keys = chain_keys(ps, 6)
        assert violations([n], keys) == 0, ps
    print("2. Extension lemma: lengths 5 and 6 certified on Z/n along the chains "
          + ", ".join(".".join(map(str, ps)) for ps in chains))
    prods = [[[2], [2]], [[3], [3]], [[2], [3]], [[2, 2], [3]], [[3], [2, 2]], [[5], [5]],
             [[2], [2], [2]], [[2], [2, 3]], [[3], [3, 3]], [[7], [7]], [[2, 2], [2, 3]]]
    if QUICK:
        prods = prods[:7]
    for fp in prods:
        mods, keys = product_keys(fp, 5)
        assert violations(mods, keys) == 0, fp
    print("   length 5 certified on the products "
          + ", ".join(" x ".join("Z/%d" % math.prod(ps) for ps in fp)
                      for fp in prods))
    top = 4 if QUICK else 7
    for m in range(1, top + 1):
        n, keys = chain_keys([2] * m, 4)
        assert violations([n], keys) == 0, m
        for i in range(4):
            sign = -1 if i < 2 else 1
            ref = [sign * bitrev(y, m) for y in range(n)]
            assert sorted(range(n), key=lambda y: keys[i][y]) == \
                sorted(range(n), key=lambda y: ref[y]), (m, i)
    print(f"   Theorem 6: Z/2^m certified at length 4 for m <= {top}, and the orders"
          " are bit reversal (down, down, up, up)")
    for fp in ([[2], [2]], [[2], [2, 2]], [[2, 2], [2, 2]], [[2], [2], [2]], [[2, 2, 2], [2]],
               [[2], [2], [2, 2]]):
        mods, keys = product_keys(fp, 4)
        assert violations(mods, keys) == 0, fp
    print("   Theorem 6: Z/2^2, Z/2 x Z/4, Z/4^2, Z/2^3, Z/8 x Z/2, Z/2^2 x Z/4 at length 4")
    for n in (3, 5, 6, 12):
        ps = {3: [3], 5: [5], 6: [2, 3], 12: [2, 2, 3]}[n]
        _, keys = chain_keys(ps, 5)
        assert violations([n], keys[:4]) > 0
    print("   control: dropping position 4 fails on Z/3, Z/5, Z/6, Z/12")


def all_orders(n):
    """Every total order on Z/n as a key list."""
    out = []
    for perm in itertools.permutations(range(n)):
        key = [0] * n
        for r, y in enumerate(perm):
            key[y] = r
        out.append(key)
    return out


def check_small_exhaustive():
    t = time.time()
    found = {}
    for n, k in ((2, 3), (3, 3), (3, 4), (2, 4)):
        orders = all_orders(n)
        found[(n, k)] = sum(1 for ks in itertools.product(orders, repeat=k)
                            if violations([n], list(ks)) == 0)
    assert found[(2, 3)] == 0 and found[(3, 3)] == 0 and found[(3, 4)] == 0
    assert found[(2, 4)] > 0
    print("3. Proposition 7: none of the 1296 quadruples of orders on Z/3 is a"
          " certificate.\n   None of length 3 on Z/2 or Z/3."
          f" Control: Z/2 has {found[(2, 4)]} of length 4. ({time.time() - t:.1f} s)")
    # the explicit triple of the proof
    for ks in itertools.product(all_orders(3), repeat=4):
        o1, o2 = ks[1], ks[2]
        t1, t2 = o1.index(2), o2.index(2)              # tops of orders 1 and 2
        if t1 != t2:
            c, u, v = 3 - t1 - t2, t1, t2
        else:
            c = o1.index(0)                            # least element of order 1
            u, v = 3 - c - t1, t1
        assert len({c, u, v}) == 3 and o1[u] >= o1[c] and o2[v] >= o2[c]
        d = (u - c) % 3
        assert (c + 2 * d) % 3 == v and (c + 3 * d) % 3 == c
    print("   the triple (c, u, v) of the proof is a dominating progression in every case")


def check_lemma_8():
    cases = [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (5, 3), (5, 4)]
    if QUICK:
        cases = cases[:6]
    for p, k in cases:
        subsets = [frozenset((0,) + S) for r in range(p)
                   for S in itertools.combinations(range(1, p), r)]
        progs = [tuple((x + i * d) % p for i in range(k))
                 for x in range(p) for d in range(p) if (x, d) != (0, 0)]
        best = 0
        for box in itertools.product(subsets, repeat=k):
            if all(any(t[i] not in box[i] for i in range(k)) for t in progs):
                best = max(best, sum(len(S) - 1 for S in box))
        assert best == (k - 2) * (p - 1), (p, k, best)
    print("4. Lemma 8: the maximum of sum(|U_i| - 1) is (k-2)(p-1) for (p, k) in "
          + ", ".join(f"({p},{k})" for p, k in cases))


def search_topdown(n, k, normalise):
    """Exhaustive search for a length-k certificate on Z/n.

    Ranks are assigned from the top: step s puts an element at height
    n-1-(s//k) of order s%k.  For an element a not yet placed in order i,
    every element placed in order i lies above a, so the up-set of a in
    order i contains placed[i] | {a}.  A branch is cut as soon as these
    known parts of the up-sets of some a contain a progression other than
    (a, ..., a); that progression would dominate a in any completion.
    normalise: n prime, top of order 0 is 0 and the next element is 1
    (translation, then a unit scaling, which fixes 0)."""
    rank = [[-1] * n for _ in range(k)]
    placed = [0] * k
    progs = [(x, d, [(x + i * d) % n for i in range(k)]) for x in range(n) for d in range(n)]
    nodes = 0

    def upset(i, a):
        if rank[i][a] < 0:
            return placed[i] | (1 << a)
        m = 0
        for y in range(n):
            if rank[i][y] >= rank[i][a]:
                m |= 1 << y
        return m

    def dead(a):
        U = [upset(i, a) for i in range(k)]
        for x, d, t in progs:
            if (x, d) != (a, 0) and all(U[i] >> t[i] & 1 for i in range(k)):
                return True
        return False

    def rec(s):
        nonlocal nodes
        nodes += 1
        if s == n * k:
            return [list(r) for r in rank]
        i, h = s % k, n - 1 - s // k
        for a in range(n):
            if placed[i] >> a & 1:
                continue
            if normalise and s == 0 and a != 0:
                continue
            if normalise and s == k and a != 1:
                continue
            rank[i][a] = h
            placed[i] |= 1 << a
            if not any(dead(b) for b in range(n)):
                res = rec(s + 1)
                if res:
                    return res
            rank[i][a] = -1
            placed[i] &= ~(1 << a)
        return None

    res = rec(0)
    return res, nodes


def search_last_order(p):
    """Second method for length four on Z/p, p prime.  Run over orders 0, 1, 2
    (order 0 normalised as above) and decide whether a fourth order exists.
    It exists iff no surviving (a, x, d) has x + 3d = a, and the relation
    'x + 3d below a' over the survivors is acyclic."""
    orders = all_orders(p)
    first = [o for o in orders if o.index(p - 1) == 0 and o.index(p - 2) == 1]
    progs = [(x, d, [(x + i * d) % p for i in range(4)]) for x in range(p) for d in range(p)]
    count = 0
    for o0 in first:
        for o1 in orders:
            for o2 in orders:
                below = set()
                ok = True
                for a in range(p):
                    for x, d, t in progs:
                        if (x, d) == (a, 0):
                            continue
                        if o0[t[0]] >= o0[a] and o1[t[1]] >= o1[a] and o2[t[2]] >= o2[a]:
                            if t[3] == a:
                                ok = False
                                break
                            below.add((t[3], a))
                    if not ok:
                        break
                if not ok:
                    continue
                # acyclicity by repeatedly removing elements with no larger neighbour
                left = set(range(p))
                while left:
                    tops = [y for y in left if not any((y, z) in below for z in left)]
                    if not tops:
                        break
                    left -= set(tops)
                if not left:
                    count += 1
    return count


def check_searches():
    t = time.time()
    for n, k, norm in ((2, 4, False), (4, 4, False), (3, 5, True), (5, 5, True)):
        res, nodes = search_topdown(n, k, norm)
        assert res is not None, (n, k)
        assert violations([n], res) == 0
    print("5. Positive controls: the search finds and verifies certificates on Z/2, Z/4"
          " (length 4)\n   and Z/3, Z/5 (length 5)")
    cases = [(3, 4), (5, 4)] + ([] if QUICK else [(7, 4)])
    for p, k in cases:
        res, nodes = search_topdown(p, k, True)
        assert res is None, p
        print(f"   Z/{p}, length 4: no certificate, top-down search ({nodes} nodes)")
    if not QUICK:
        assert search_last_order(5) == 0
        print("   Z/5, length 4: no certificate, second method over orders 0, 1, 2")
    print(f"   ({time.time() - t:.0f} s)")


def check_cut_orders():
    """Orders y -> <s(y - c)>, s = +1 or -1, c in Z/p, in each position."""
    t = time.time()
    primes = (7, 11) if QUICK else (7, 11, 13)
    for p in primes:
        fam = [[(s * (y - c)) % p for y in range(p)] for s in (1, -1) for c in range(p)]
        result = {}
        for k in (5, 6):
            start = [(a, [(x + i * d) % p for i in range(k)])
                     for a in range(p) for x in range(p) for d in range(p) if (x, d) != (a, 0)]

            def rec(j, alive):
                if j == k:
                    return not alive
                cands = fam[:1] if j == 0 else fam   # translation and reflection
                for key in cands:
                    nxt = [(a, tt) for a, tt in alive if key[tt[j]] >= key[a]]
                    if rec(j + 1, nxt):
                        return True
                return False
            result[k] = rec(0, start)
        assert result == {5: False, 6: True}, (p, result)
    print("6. Cut orders: no length-5 certificate on Z/" + ", Z/".join(map(str, primes))
          + f", length 6 exists ({time.time() - t:.0f} s)")


def check_borst():
    top = 30 if QUICK else 60

    def keys(word, n):
        return [list(range(n)) if c == "s" else [-y for y in range(n)] for c in word]

    for n in range(1, top + 1):
        assert violations([n], keys("rrsrsss", n)) == 0, n
    six = {n: violations([n], keys("ssrsrr", n)) == 0 for n in (7, 8, 9)}
    assert six == {7: True, 8: False, 9: False}, six
    print(f"7. Borst: (r,r,s,r,s,s,s) certifies Z/n for n <= {top}."
          " (s,s,r,s,r,r) certifies Z/7, not Z/8 or Z/9")


if __name__ == "__main__":
    t0 = time.time()
    check_theorem_2()
    check_extension()
    check_small_exhaustive()
    check_lemma_8()
    check_searches()
    check_cut_orders()
    check_borst()
    print(f"check.py passed ({time.time() - t0:.0f} s)")
