"""Source-data validation, positive controls and adversarial mutations for fraccert.py.

Usage (from fraccheck):  python3 -B controls.py [seed]
Every line prints PASS or FAIL.  The program exits nonzero if any expectation fails.
Certificates are read from ../critical as data.  Nothing from that folder is imported.
"""

import os
import random
import sys
from fractions import Fraction
from itertools import product, permutations

from fraccert import (CertError, parse, check, check_explicit, expand, is_box, progressions,
                      upset, units, check_tables)

HERE = os.path.dirname(os.path.abspath(__file__))
CRIT = os.path.join(HERE, '..', 'critical')
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19]
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
failures = 0


def report(ok, msg):
    global failures
    print(('PASS ' if ok else 'FAIL ') + msg)
    if not ok:
        failures += 1


def expect_fail(fn, msg):
    try:
        fn()
    except CertError as e:
        report(True, f'{msg} rejected ({str(e)[:70]})')
        return
    report(False, f'{msg} was ACCEPTED')


def load(p):
    with open(os.path.join(CRIT, f'cert_{p}.txt')) as f:
        return parse(f.read())


def is_box_alt(sets, c, n):
    """Second box test, by (start, step) with the start taken from the first set."""
    if any(c not in S for S in sets):
        return False
    for b in sets[0]:
        for d in range(n):
            if b == c and d == 0:
                continue
            if all((b + t * d) % n in sets[t] for t in range(1, len(sets))):
                return False
    return True


# ---------------------------------------------------------------------------
# 1. Source data
# ---------------------------------------------------------------------------
print('== source data')
data = {}
for p in PRIMES:
    n, orders, boxes = load(p)
    data[p] = (n, orders, boxes)
    report(n == p, f'cert_{p}.txt declares p = {n}')
    report(all(w > 0 for _, w, _ in orders) and all(w > 0 for w, _ in boxes),
           f'cert_{p}.txt all {len(orders)} order and {len(boxes)} box weights strictly positive')
    report(all(0 in S for _, B in boxes for S in B), f'cert_{p}.txt every listed set contains 0')
    sizes = {sum(len(S) for S in B) for _, B in boxes}
    report(sizes == {2 * p + 2}, f'cert_{p}.txt every box has total size 2p+2 = {2*p+2} (found {sorted(sizes)})')
    progs = progressions(p, 4)
    agree = all(is_box(B, 0, progs) == is_box_alt(B, 0, p) for _, B in boxes)
    report(agree, f'cert_{p}.txt two independent box tests agree on every listed box')
    report(len({B for _, B in boxes}) == len(boxes), f'cert_{p}.txt no box listed twice')
    report(len({(i, s) for i, _, s in orders}) == len(orders), f'cert_{p}.txt no order listed twice in a position')

# ---------------------------------------------------------------------------
# 2. Positive controls built here from the explicit constructions
# ---------------------------------------------------------------------------
print('== positive controls')

# 2a. Latin tables: (L1..L4 / u1..u4)
LATIN = {
    3: [((0, 0, 2, 2), (1, 1, 1, 1)), ((1, 1, 1, 1), (1, 1, 1, 2)), ((2, 2, 0, 0), (1, 1, 1, 1))],
    5: [((0, 0, 4, 4), (1, 1, 1, 1)), ((1, 1, 3, 3), (1, 1, 4, 2)), ((2, 3, 2, 1), (1, 1, 3, 3)),
        ((3, 2, 1, 2), (1, 2, 4, 2)), ((4, 4, 0, 0), (1, 1, 1, 1))],
    7: [((0, 0, 6, 6), (1, 1, 1, 1)), ((1, 2, 4, 5), (1, 3, 1, 5)), ((2, 1, 5, 4), (1, 4, 1, 2)),
        ((3, 5, 1, 3), (1, 1, 2, 4)), ((4, 6, 0, 2), (1, 1, 1, 4)), ((5, 3, 3, 1), (1, 5, 1, 5)),
        ((6, 4, 2, 0), (1, 1, 3, 1))],
}
for p, rows in LATIN.items():
    latin = all(sorted(r[0][i] for r in rows) == list(range(p)) for i in range(4))
    report(latin, f'Z_{p} Latin table: each position uses lengths 0..{p-1} once')
    boxes = [(Fraction(1, p), tuple(frozenset((u * t) % p for t in range(L + 1)) for L, u in zip(*r)))
             for r in rows]
    orders = [(i, Fraction(1), tuple(range(p))) for i in range(4)]
    try:
        r = check(p, orders, boxes)
        report(True, f'Z_{p} Latin certificate rebuilt from the table passes ({r["boxes_checked"]} boxes)')
    except CertError as e:
        report(False, f'Z_{p} Latin certificate rebuilt from the table: {e}')
    direct = check_tables(p, orders, boxes)
    report(direct["boxes_checked"] == r["boxes_checked"], f'Z_{p} bit sets agree with direct enumeration')
    filed = sorted([sorted(S) for S in B] for _, B in data[p][2])
    report(sorted([sorted(S) for S in B] for _, B in boxes) == filed,
           f'Z_{p} table and cert_{p}.txt list the same boxes')
    # a worked example for p = 5
    if p == 5:
        B = boxes[1][1]
        report([sorted(S) for S in B] == [[0, 1], [0, 1], [0, 2, 3, 4], [0, 1, 2, 4]],
               'Z_5 second box is {0,1}x{0,1}x{0,2,3,4}x{0,1,2,4} as stated')


def ordinary(n, k, keys):
    """Point-mass certificate from total orders given by key functions (smaller key = lower)."""
    ords = [tuple(sorted(range(n), key=f)) for f in keys]
    Lam = [{s: Fraction(1)} for s in ords]
    nu = {c: {tuple(upset(s, c) for s in ords): Fraction(1)} for c in range(n)}
    return Lam, nu


def bitrev(x, m):
    return int(format(x, f'0{m}b')[::-1], 2) if m else 0


# 2b. ordinary certificates, as point masses
cases = [('Z_2 length 4, Lemma 5', 2, 4,
          [lambda y: y, lambda y: y, lambda y: -y, lambda y: -y])]
for m in (1, 2, 3, 4):
    n = 2 ** m
    cases.append((f'Z_{n} length 4, Theorem 6 (bit reversal)', n, 4,
                  [lambda y, m=m: -bitrev(y, m)] * 2 + [lambda y, m=m: bitrev(y, m)] * 2))
for n in (3, 5, 7, 9, 11, 15):
    h = (n - 1) // 2
    cases.append((f'Z_{n} length 5, Theorem 2', n, 5,
                  [lambda y: y, lambda y, n=n, h=h: (y + h) % n, lambda y, n=n: -((2 * y) % n),
                   lambda y, n=n, h=h: (y + h) % n, lambda y: y]))
for name, n, k, keys in cases:
    try:
        check_explicit(n, k, *ordinary(n, k, keys))
        report(True, name)
    except CertError as e:
        report(False, f'{name}: {e}')

# 2c. Linear equations on three positions, every admissible box, p = 5..13
REL = {4: {1: 1, 2: -2, 3: 1}, 1: {2: 1, 3: -2, 4: 1}, 3: {1: 2, 2: -3, 4: 1}, 2: {1: 1, 3: -3, 4: 2}}
for x in [(b, b + d, b + 2 * d, b + 3 * d) for b in range(-3, 4) for d in range(-3, 4)]:
    for m, rel in REL.items():
        assert sum(a * x[i - 1] for i, a in rel.items()) == 0
for p in (5, 7, 11, 13):
    progs = progressions(p, 4)
    count = bad = 0
    for m, rel in REL.items():
        S = sorted(rel)
        inv = {i: pow(rel[i] % p, -1, p) for i in S}
        for Ls in product(range(p), repeat=3):
            tot = sum(Ls)
            if tot not in (p - 1, p):
                continue
            C = [None] * 4
            for i, L in zip(S, Ls):
                C[i - 1] = frozenset((inv[i] * t) % p for t in range(L + 1))
            if tot == p - 1:
                C[m - 1] = frozenset(range(p))
            else:
                b, d = None, None
                xs = {i: (inv[i] * L) % p for i, L in zip(S, Ls)}
                sol = [(b, d) for b in range(p) for d in range(p)
                       if all((b + (i - 1) * d) % p == xs[i] for i in S)]
                assert len(sol) == 1
                b, d = sol[0]
                xm = (b + (m - 1) * d) % p
                if xm == 0:
                    continue
                C[m - 1] = frozenset((-xm * t) % p for t in range(p - 1))
            count += 1
            C = tuple(C)
            if not (is_box(C, 0, progs) and sum(map(len, C)) == 2 * p + 2):
                bad += 1
    report(bad == 0, f'Three-position equations at p = {p}: {count} boxes, all boxes of size 2p+2')

# 2d. symmetries that must preserve validity: reversal of positions, a common dilation
for p in (5, 7, 11):
    n, orders, boxes = data[p]
    rev_o = [(3 - i, w, s) for i, w, s in orders]
    rev_b = [(w, B[::-1]) for w, B in boxes]
    try:
        check(n, rev_o, rev_b)
        report(True, f'Z_{p} certificate with positions reversed passes')
    except CertError as e:
        report(False, f'Z_{p} reversed: {e}')
    u = 2
    dil_o = [(i, w, tuple((u * x) % p for x in s)) for i, w, s in orders]
    dil_b = [(w, tuple(frozenset((u * x) % p for x in S) for S in B)) for w, B in boxes]
    try:
        check(n, dil_o, dil_b)
        report(True, f'Z_{p} certificate dilated by 2 passes')
    except CertError as e:
        report(False, f'Z_{p} dilated: {e}')

# ---------------------------------------------------------------------------
# 3. Negative controls and adversarial mutations
# ---------------------------------------------------------------------------
print('== negative controls and mutations')
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261217
rng = random.Random(seed)

# 3a. length three must fail (Lemma 8 and uniform mean suffix size), and naive orders must fail
for p in (3, 5, 7):
    n, orders, boxes = data[p]
    o3 = [(i, w, s) for i, w, s in orders if i < 3]
    b3 = [(w, B[:3]) for w, B in boxes]
    expect_fail(lambda: check(n, o3, b3, k=3), f'Z_{p} certificate cut to length three')
expect_fail(lambda: check_explicit(3, 4, *ordinary(3, 4, [lambda y: y] * 4)), 'Z_3 usual order in every position')
expect_fail(lambda: check_explicit(2, 4, *ordinary(2, 4, [lambda y: y] * 4)),
            'Z_2 usual order in every position (marginals right, boxes wrong)')
expect_fail(lambda: check_explicit(9, 4, *ordinary(9, 4, [lambda y: y, lambda y: (y + 4) % 9,
                                                         lambda y: (y + 4) % 9, lambda y: y])),
            'Z_9 orders of Theorem 2 cut to length four')


def class_law(n, orders, pos):
    """Second computation of an up-set law: weight of each dilation class of U_a(s) - a."""
    law = {}
    for i, w, s in orders:
        if i != pos:
            continue
        for a in range(n):
            U = [(x - a) % n for x in upset(s, a)]
            key = min(tuple(sorted((u * x) % n for x in U)) for u in units(n))
            law[key] = law.get(key, 0) + w / n
    return {k: v for k, v in law.items() if v}


def mutate_runs(p, trials):
    n, orders, boxes = data[p]
    out = {'bit flip in a box': [0, 0], 'transposition in an order': [0, 0],
           'weight moved between boxes': [0, 0], 'weight moved between orders': [0, 0],
           'one box deleted, rest rescaled': [0, 0], 'recoupling of two boxes': [0, 0]}

    def run(kind, o, b):
        out[kind][0] += 1
        try:
            # Mutations may merge identical rows. Consolidate their mass before
            # calling the strict file checker, which expects distinct rows.
            merged_order, merged_box = {}, {}
            for i, w, order in o:
                merged_order[i, order] = merged_order.get((i, order), 0) + w
            for w, B in b:
                merged_box[B] = merged_box.get(B, 0) + w
            check_tables(n, [(i, w, order) for (i, order), w in merged_order.items()],
                         [(w, B) for B, w in merged_box.items()])
        except CertError:
            out[kind][1] += 1
            return True
        return False

    accepted_recouplings = []
    for _ in range(trials):
        j = rng.randrange(len(boxes)); i = rng.randrange(4); x = rng.randrange(1, n)
        b = list(boxes); w, B = b[j]
        B = list(B); B[i] = B[i] ^ {x}; b[j] = (w, tuple(B))
        run('bit flip in a box', orders, b)

        j = rng.randrange(len(orders)); a = rng.randrange(n - 1)
        o = list(orders); i, w, s = o[j]; s = list(s); s[a], s[a + 1] = s[a + 1], s[a]
        o[j] = (i, w, tuple(s))
        same = class_law(n, o, i) == class_law(n, orders, i)
        rejected = run('transposition in an order', o, boxes)
        if rejected == same:
            out['transposition in an order'].append('disagreement')

        j1, j2 = rng.sample(range(len(boxes)), 2); eps = min(boxes[j1][0], boxes[j2][0]) / 3
        b = list(boxes); b[j1] = (b[j1][0] + eps, b[j1][1]); b[j2] = (b[j2][0] - eps, b[j2][1])
        run('weight moved between boxes', orders, b)

        pos = rng.randrange(4); idx = [t for t, (i, _, _) in enumerate(orders) if i == pos]
        if len(idx) >= 2:
            j1, j2 = rng.sample(idx, 2); eps = min(orders[j1][1], orders[j2][1]) / 3
            o = list(orders); o[j1] = (pos, o[j1][1] + eps, o[j1][2]); o[j2] = (pos, o[j2][1] - eps, o[j2][2])
            run('weight moved between orders', o, boxes)

        j = rng.randrange(len(boxes)); rest = 1 - boxes[j][0]
        b = [(w / rest, B) for t, (w, B) in enumerate(boxes) if t != j]
        run('one box deleted, rest rescaled', orders, b)

        # exchange the i-th sets of two boxes on a common mass: all marginals are unchanged
        j1, j2 = rng.sample(range(len(boxes)), 2); i = rng.randrange(4)
        (w1, B1), (w2, B2) = boxes[j1], boxes[j2]
        if B1[i] != B2[i]:
            mm = min(w1, w2)
            S1 = list(B1); S1[i] = B2[i]; S2 = list(B2); S2[i] = B1[i]
            b = [x for t, x in enumerate(boxes) if t not in (j1, j2)]
            b += [(w1 - mm, B1), (w2 - mm, B2), (mm, tuple(S1)), (mm, tuple(S2))]
            b = [(w, B) for w, B in b if w]
            if not run('recoupling of two boxes', orders, b):
                accepted_recouplings.append((tuple(S1), tuple(S2)))
    return out, accepted_recouplings


for p, trials in ((3, 200), (5, 200), (7, 200), (11, 15), (13, 8)):
    out, acc = mutate_runs(p, trials)
    for kind, (tried, rejected, *_) in out.items():
        if kind == 'transposition in an order':
            report(len(out[kind]) == 2, f'Z_{p} {kind}: {rejected}/{tried} rejected, each exactly when '
                                         f'the up-set law changes (second computation)')
        elif kind == 'weight moved between orders' and tried == 0:
            print(f'SKIP Z_{p} {kind}: one order per position')
        elif kind == 'recoupling of two boxes':
            # a recoupling may happen to produce genuine boxes, then acceptance is correct;
            # confirm each accepted one with the second box test
            ok = all(is_box_alt(S, 0, p) for pair in acc for S in pair)
            report(ok, f'Z_{p} {kind}: {rejected}/{tried} rejected, '
                       f'{tried - rejected} accepted and confirmed as genuine boxes')
        else:
            report(tried > 0 and rejected == tried, f'Z_{p} {kind}: {rejected}/{tried} rejected')

# 3c. parser robustness
expect_fail(lambda: parse('p 5\norder 1 1 0 1 2 3 3\n'), 'order that is not a permutation')
expect_fail(lambda: parse('p 5\nbox 1 1 1 64 1\n'), 'mask out of range')
expect_fail(lambda: parse('p 5\norder 5 1 0 1 2 3 4\n'), 'position 5 in a length-four file')
n, orders, boxes = data[5]
expect_fail(lambda: check(n, orders, [(-w, B) for w, B in boxes]), 'negated box weights')

# A wrong box and a wrong order mixture must also fail the file verifier.
n, orders, boxes = data[5]
wrong = [(boxes[0][0], (frozenset(range(n)),) * 4)] + boxes[1:]
expect_fail(lambda: check_tables(n, orders, wrong), 'bit-set verifier, non-isolating boxes')
n, orders, boxes = data[11]
i, w, order = orders[0]
# Reversal of the arithmetic order is itself affine. It must be accepted.
reversal = [(i, w, tuple(reversed(order)))] + orders[1:]
report(check_tables(n, reversal, boxes)["boxes_checked"] > 0, 'affine change preserves the order law')
wrong_order = [(i, w, order[:4] + (order[5], order[4]) + order[6:])] + orders[1:]
assert class_law(n, wrong_order, i) != class_law(n, orders, i)
expect_fail(lambda: check_tables(n, wrong_order, boxes), 'bit-set verifier, wrong marginal')
print(f'== {failures} failure(s)')
sys.exit(1 if failures else 0)
