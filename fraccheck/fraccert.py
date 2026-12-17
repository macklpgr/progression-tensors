"""Independent exact checker for fractional certificates on Z_n.

Uses no code from critical/. Standard library only, exact rational arithmetic throughout.

Definition checked.  A fractional certificate of length k on Q = Z_n is
  * for each position i, a probability law Lambda_i on total orders of Q, and
  * for each c in Q, a probability law nu_c on k-tuples (C_1, ..., C_k) of subsets of Q
    that are boxes at c: every C_i contains c and the only k-term progression
    (b, b+d, ..., b+(k-1)d) of Q inside C_1 x ... x C_k is (c, ..., c),
such that for every c and i the i-th set of a nu_c-random box has the law of
U_c(sigma) = {x : x >=_sigma c} for sigma drawn from Lambda_i.

File semantics (format of critical/cert_*.txt, read here as data).  Lines
  'p n', 'order i w e_0 ... e_{n-1}' (listed least to greatest), 'box w m_1 ... m_k'
(m_i a bit mask, bit x <-> element x).  With Aff = {x -> u x + v : u a unit} the file means
  Lambda_i = law of g(s), s a listed order of position i drawn with its weight, g uniform in Aff,
  nu_c     = law of c + u B, B a listed box drawn with its weight, u a uniform unit.
This program builds Lambda_i and every nu_c explicitly as finite exact distributions and
compares the two families of marginal laws set by set, for every c and every i.  It also
checks every box c + uB directly against every progression of Q.  It does not use the
reduction to dilation classes, and it does not assume the boxes at 0 transport correctly.
"""

import sys
from fractions import Fraction
from math import gcd
from pathlib import Path
from itertools import product


class CertError(Exception):
    pass


def parse(text, k=4):
    n = None
    orders = []  # (position 0-based, weight, tuple least->greatest)
    boxes = []   # (weight, tuple of frozensets)
    for lineno, raw in enumerate(text.splitlines(), 1):
        line = raw.split('#', 1)[0].strip()
        if not line:
            continue
        tok = line.split()
        if tok[0] == 'p':
            if n is not None or len(tok) != 2:
                raise CertError(f'line {lineno}: bad or repeated p line')
            n = int(tok[1])
            if n < 1:
                raise CertError('n must be positive')
        elif tok[0] == 'order':
            if n is None or len(tok) != 3 + n:
                raise CertError(f'line {lineno}: order line has wrong length')
            pos = int(tok[1])
            if not 1 <= pos <= k:
                raise CertError(f'line {lineno}: position {pos} out of range')
            w = Fraction(tok[2])
            elems = tuple(int(t) for t in tok[3:])
            if sorted(elems) != list(range(n)):
                raise CertError(f'line {lineno}: not a permutation of Z_{n}')
            orders.append((pos - 1, w, elems))
        elif tok[0] == 'box':
            if n is None or len(tok) != 2 + k:
                raise CertError(f'line {lineno}: box line has wrong length')
            w = Fraction(tok[1])
            sets = []
            for t in tok[2:]:
                m = int(t)
                if not 0 <= m < (1 << n):
                    raise CertError(f'line {lineno}: mask {m} out of range')
                sets.append(frozenset(x for x in range(n) if m >> x & 1))
            boxes.append((w, tuple(sets)))
        else:
            raise CertError(f'line {lineno}: unknown keyword {tok[0]!r}')
    if n is None:
        raise CertError('missing p line')
    return n, orders, boxes


def progressions(n, k):
    """All k-term progressions of Z_n as tuples, with repetitions removed."""
    return sorted({tuple((b + t * d) % n for t in range(k)) for b in range(n) for d in range(n)})


def is_box(sets, c, progs):
    if any(c not in s for s in sets):
        return False
    target = (c,) * len(sets)
    for x in progs:
        if x != target and all(x[i] in sets[i] for i in range(len(sets))):
            return False
    return True


def units(n):
    return [u for u in range(1, n) if gcd(u, n) == 1] if n > 1 else [0]


def upset(order, c):
    """order is a tuple least->greatest; returns {x : x >= c}."""
    return frozenset(order[order.index(c):])


def add(dist, key, w):
    dist[key] = dist.get(key, Fraction(0)) + w


def expand(n, orders, boxes, k=4, affine=True):
    """Return Lambda (list of dicts order->prob) and nu (dict c -> dict box->prob)."""
    U = units(n)
    maps = [(u, v) for u in U for v in range(n)] if affine else [(1, 0)]
    Lam = [dict() for _ in range(k)]
    for pos, w, s in orders:
        for u, v in maps:
            add(Lam[pos], tuple((u * x + v) % n for x in s), w / len(maps))
    nu = {}
    dil = U if affine else [1]
    for c in range(n):
        d = {}
        for w, B in boxes:
            for u in dil:
                add(d, tuple(frozenset((c + u * x) % n for x in S) for S in B), w / len(dil))
        nu[c] = d
    return Lam, nu


def check(n, orders, boxes, k=4, affine=True):
    """Raise CertError on the first failure, else return a summary dict."""
    if not boxes:
        raise CertError('no boxes')
    for pos, w, s in orders:
        if w < 0:
            raise CertError(f'negative order weight {w}')
    for w, B in boxes:
        if w < 0:
            raise CertError(f'negative box weight {w}')
    for i in range(k):
        tot = sum((w for pos, w, s in orders if pos == i), Fraction(0))
        if tot != 1:
            raise CertError(f'order weights of position {i+1} sum to {tot}')
    tot = sum((w for w, B in boxes), Fraction(0))
    if tot != 1:
        raise CertError(f'box weights sum to {tot}')
    return check_explicit(n, k, *expand(n, orders, boxes, k, affine))


def check_explicit(n, k, Lam, nu):
    """Check the definition for explicit laws Lam[i] (order -> prob) and nu[c] (box -> prob)."""
    progs = progressions(n, k)
    for i in range(k):
        if any(w < 0 for w in Lam[i].values()) or any(sorted(s) != list(range(n)) for s in Lam[i]):
            raise CertError('Lambda has a negative weight or a non-order')
        if sum(Lam[i].values()) != 1:
            raise CertError('internal: Lambda not normalised')
    nboxes = sum(check_anchor(c, k, progs, Lam, nu[c]) for c in range(n))
    return {'n': n, 'orders_in_support': [len([1 for w in L.values() if w]) for L in Lam],
            'boxes_checked': nboxes}


def check_anchor(c, k, progs, Lam, boxes):
    nboxes = 0
    if any(w < 0 for w in boxes.values()) or sum(boxes.values()) != 1:
        raise CertError('internal: nu not normalised')
    for B, w in boxes.items():
        if w == 0:
            continue
        nboxes += 1
        if not is_box(B, c, progs):
            raise CertError(f'not a box at {c}: {[sorted(S) for S in B]}')
    for i in range(k):
        lhs = {}
        for B, w in boxes.items():
            add(lhs, B[i], w)
        rhs = {}
        for s, w in Lam[i].items():
            add(rhs, upset(s, c), w)
        keys = set(lhs) | set(rhs)
        for S in keys:
            if lhs.get(S, 0) != rhs.get(S, 0):
                raise CertError(f'marginal mismatch at c={c}, position {i+1}, set {sorted(S)}: '
                                f'boxes {lhs.get(S, 0)} vs up-sets {rhs.get(S, 0)}')
    return nboxes


def check_tables(n, orders, boxes, k=4):
    """Expand every map directly. Use integer weights and bit sets of progressions.

    A bit at index b*n+d denotes the progression with start b and step d.
    There is no quotient by translations or dilations in this verification.
    """
    from collections import Counter
    from math import lcm

    U = units(n)
    if any(i not in range(k) or sorted(o) != list(range(n)) for i, w, o in orders):
        raise CertError('invalid position or permutation')
    if any(len(B) != k or any(0 not in A or not A <= set(range(n)) for A in B) for w, B in boxes):
        raise CertError('invalid box components')
    if len({(i, o) for i, w, o in orders}) != len(orders) or len({B for w, B in boxes}) != len(boxes):
        raise CertError('duplicate order or box')
    if not boxes or any(w <= 0 for w, _ in boxes) or sum(w for w, _ in boxes) != 1:
        raise CertError('the supplied box table must be a positive probability law')
    if any(w <= 0 for i, w, order in orders):
        raise CertError('nonpositive order weight')
    scale = lcm(*(w.denominator for w, _ in boxes), *(w.denominator for _, w, _ in orders))
    unit_mass = n * len(U) * scale
    rhs = [[Counter() for _ in range(k)] for _ in range(n)]
    sizes = []
    for i in range(k):
        rows = [(w, o) for j, w, o in orders if i == j]
        if sum(w for w, o in rows) != 1:
            raise CertError(f'order mass at position {i+1}')
        law = Counter()
        for w, o in rows:
            mass = int(scale * w)
            for u, v in product(U, range(n)):
                law[tuple((u*x + v) % n for x in o)] += mass
        if sum(law.values()) != unit_mass:
            raise CertError('transformed order mass')
        sizes.append(len(law))
        for order, mass in law.items():
            suffix = 0
            for c in reversed(order):
                suffix |= 1 << c
                rhs[c][i][suffix] += mass

    terms = [[0] * n for _ in range(k)]
    for b, d in product(range(n), repeat=2):
        for i in range(k):
            terms[i][(b + i*d) % n] |= 1 << (b*n + d)
    count = 0
    for c in range(n):
        law = Counter()
        for w, box in boxes:
            mass = n * int(scale * w)
            for u in U:
                masks = tuple(sum(1 << ((c + u*x) % n) for x in component) for component in box)
                law[masks] += mass
        if sum(law.values()) != unit_mass:
            raise CertError('transformed box mass')
        count += len(law)
        lhs = [Counter() for _ in range(k)]
        allowed = [{} for _ in range(k)]
        for masks, mass in law.items():
            inside = (1 << (n*n)) - 1
            for i, mask in enumerate(masks):
                if mask not in allowed[i]:
                    # For a fixed position, the n bit sets are disjoint.
                    allowed[i][mask] = sum(terms[i][x] for x in range(n) if (mask >> x) & 1)
                inside &= allowed[i][mask]
                lhs[i][mask] += mass
            if inside != 1 << (c*n):
                raise CertError(f'bad progression mask at {c} in {masks}')
        for i in range(k):
            if lhs[i] != rhs[c][i]:
                raise CertError(f'marginal mismatch at {c}, position {i+1}')
    return {'n': n, 'orders_in_support': sizes, 'boxes_checked': count,
            'draws': n*len(U)*len(boxes)}


def check_file(path, k=4, expected=None):
    with open(path, encoding="ascii") as f:
        n, orders, boxes = parse(f.read(), k)
    if expected is not None and n != expected:
        raise CertError("wrong modulus for this file")
    r = check_tables(n, orders, boxes, k)
    r.update(orders_listed=len(orders), boxes_listed=len(boxes))
    return r


if __name__ == '__main__':
    names = {f'cert_{n}.txt': n for n in (2, 3, 5, 7, 11, 13, 17, 19)}
    if sorted(Path(x).name for x in sys.argv[1:]) != sorted(names):
        sys.exit("Supply the eight prime tables exactly once")
    bad = draws = total = 0
    for path in sys.argv[1:]:
        try:
            r = check_file(path, expected=names[Path(path).name])
            draws += r["draws"]
            total += r["boxes_checked"]
            print(f'PASS {path}: Z_{r["n"]}, {r["orders_listed"]} orders and {r["boxes_listed"]} boxes '
                  f'listed, {r["boxes_checked"]} boxes c+uB checked, '
                  f'support of Lambda_i {r["orders_in_support"]}')
        except (CertError, ValueError, ZeroDivisionError, OSError) as e:
            bad += 1
            print(f'FAIL {path}: {e}')
    if not bad and (total, draws) != (963236, 965546):
        sys.exit("The distribution counts differ from Section 5")
    if not bad:
        print(f"{total:,} distinct transformed boxes from {draws:,} draws")
    sys.exit(1 if bad else 0)
