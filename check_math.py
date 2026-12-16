"""Exact checks accompanying the paper. Run with Python >= 3.8, standard library.

Checks finite examples, polynomial identities of known bounded degree, and
rational constants. Does not infer uniform theorems from samples, prove
the analytic estimates or Smyth's theorem, or check any Lean declaration.
All comparisons use integers or fractions. No external files are needed.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, gcd


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def d2(n):
    return 2*n*n - n


def d3(n):
    return 6*n**3 - 9*n*n + 4*n


def reduce_key(x, period):
    return x % period if period else x


def differences(a, b, period=0):
    return Counter(reduce_key(x-y, period) for x in a for y in b)


def ordered_counts(a, k, period):
    """Discard permutations directly, without using D_2 or D_3."""
    counts = Counter()
    permutation_pairs = 0
    for group in combinations_with_replacement(a, k):
        if k == 2:
            weight = 1 if group[0] == group[1] else 2
        else:
            weight = (0, 1, 3, 6)[len(set(group))]
        counts[reduce_key(sum(group), period)] += weight
        permutation_pairs += weight**2
    check(sum(counts.values()) == len(a)**k)
    check(permutation_pairs == (d2 if k == 2 else d3)(len(a)))
    return sum(c*c for c in counts.values()) - permutation_pairs


def table_counts(c, period):
    energy = sum(v*(v-1) for key, v in c.items() if key)
    sixth = sum(a*b*c[reduce_key(x-y, period)]
                for x, a in c.items() for y, b in c.items())
    return energy, sixth - d3(c[0])


def best_alignment(a, b, period=0):
    """All translations with a nonempty intersection arise as differences."""
    candidates = []
    for sign in (-1, 1):
        oriented = {reduce_key(sign*y, period) for y in b}
        shift, overlap = differences(a, oriented, period).most_common(1)[0]
        candidates.append((len(a)-overlap, sign, shift))
    tau, sign, shift = min(candidates)
    aligned = {reduce_key(sign*y+shift, period) for y in b}
    check(len(a - aligned) == tau)
    return tau, aligned


def check_alignment(n, energy, collisions, tau):
    check(n*energy <= collisions)
    if tau:
        check(max(0, n-4*tau)**2 <= 4*tau*energy)
        if n >= 3:
            check(tau*(n*(n-1)*(n-2)-collisions)
                  <= (n-2)*(2*collisions+energy))


def verify_pair(a, b, count, expected, period=0, via_table=True):
    check(len(a) == len(b) == count)
    c = differences(a, a, period)
    check(c == differences(b, b, period))
    tau, aligned = best_alignment(a, b, period)
    check(tau > 0, "equivalent pair", a, b)
    actual = tuple(ordered_counts(a, k, period) for k in (2, 3))
    check(actual == expected, actual, expected)
    if via_table:
        check(table_counts(c, period) == actual)
    check_alignment(count, *actual, tau)
    if not period:
        check_mixed(a, aligned, actual[0])


def cyclic_pair(s, polynomial):
    j = s*s
    if polynomial:
        q = 7*(j+1)**3
        symbols = [sum((q*i)**k for k in range(4)) for i in range(1, j+2)]
        p = 8*s*symbols[-1]+1
    else:
        symbols = [10**k for k in range(j+1)]
        p = s*10**(j+2)+1
    z, b = symbols[:-1], symbols[-1]
    check(p > 6*b and gcd(p, s) == 1)
    check(len({sum(t) for t in combinations_with_replacement(symbols, 3)})
          == comb(len(symbols)+2, 3))

    def crt(u, v):
        x = (u + p*((v-u) % s)) % (p*s)
        check(x % p == u % p and x % s == v % s)
        return x

    core = {crt(x, 0) for x in z} | {crt(-x, i) for i, x in enumerate(z)}
    return (core | {crt(b, v) for v in range(s)},
            core | {crt(-b, v) for v in range(s)}, p*s)


def switch_counts(s):
    return (5*s**3 - 6*s**2 + s,
            127*s**5 - 108*s**4 - 96*s**3 + 81*s*s - 4*s)


def check_cyclic():
    # Equality at six distinct arguments determines polynomials of degree <= 5.
    for s in range(2, 8):
        j = s*s
        e = 4*s**3-4*j + s**3-d2(s)
        m = (18*j*(s**3-d2(s)) + s**5-d3(s)
             + 2*j*((6*s-3)**2 + (s-1)*(6*s)**2 - 36*(j-1) - 9)
             + 36*s*j*(j-1))
        check((e, m) == switch_counts(s))
    for s, polynomial in product(range(2, 6), (False, True)):
        a, b, period = cyclic_pair(s, polynomial)
        check(period % 2 == s % 2)
        verify_pair(a, b, 2*s*s+s, switch_counts(s), period, via_table=s <= 3)
    print("15B  degree <= 5 identities, both CRT encodings for s=2..5,"
          " table cross-check for s=2,3")


def high_labels(r, polynomial):
    q = 3*r**3+1
    if polynomial:
        return [i + q*i*i + q*q*i**3 for i in range(r)]
    return [0] + [4**i for i in range(r-1)]


def check_direct():
    for r, s, use_poly in product(range(3, 6), range(3, 8), (False, True)):
        low = high_labels(r, False)
        high = high_labels(s, use_poly)
        v = [u*(3*max(low)+1) for u in high]
        a = {x+y for x in low for y in v}
        b = {max(low)-x+y for x in low for y in v}
        n = r*s
        verify_pair(a, b, n, (d2(r)*d2(s)-d2(n), d3(r)*d3(s)-d3(n)))
    check(6*Q(d3(3), 27)-6 == Q(44, 3))
    check(6**2-6 == 30)
    print("16C  30 direct sums, limiting constants 44/3 and 30")


def multiply(a, b):
    """Finite Laurent coefficient dictionaries, including negative coefficients."""
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += x*y
    return Counter({k: v for k, v in out.items() if v})


blocks = ((0, 4, 5), (0, 4, 6, 12, 13), (0, 3, 5, 6))
reflected = tuple(tuple(max(g)-x for x in g) for g in blocks)
corr = [differences(g, g) for g in blocks]


def mixed_low(weights):
    h = Counter()
    for c, w in zip(corr, weights):
        h.update({i: w*v for i, v in c.items()})
    return h


def mixed_coefficients(weights):
    """Return coefficients in descending order, suppressing the zero constant."""
    h = mixed_low(weights)
    n = h[0]
    h2 = multiply(h, h)
    h3 = multiply(h, h2)
    squares = [multiply(c, c) for c in corr]
    q2 = sum(w*d[0] for w, d in zip(weights, squares))
    q21 = sum(w*multiply(d, h)[0] for w, d in zip(weights, squares))
    q3 = sum(w*multiply(c, d)[0] for w, c, d in zip(weights, corr, squares))
    return n, (2*h2[0]-2*n*n, n-q2), (6*h3[0]-6*n**3, 9*(n*n-q21), 4*(q3-n))


def check_blocks():
    f, rev = {0: 1, 1: -1, 3: 1}, {0: 1, 2: -1, 3: 1}
    for g, gr in zip(blocks, reflected):
        check(multiply(Counter(g), rev) == multiply(Counter(gr), f))
    for i, j in product(range(3), repeat=2):
        check(differences(blocks[i], blocks[j]) == differences(reflected[i], reflected[j]))
    first, second = (12, 2, 1), (11, 2, 1)
    check(mixed_coefficients(first) == (50, (2592, -260), (1621476, -252954, 11208)))
    ratios = []
    for w in product(range(1, 14), repeat=3):
        if sum(w) <= 15:
            n, _, cubic = mixed_coefficients(w)
            ratios.append((Q(cubic[0], n**3), w))
    check(len(ratios) == comb(15, 3))
    check(min(ratios) == (Q(1346544, 103823), second))
    check((Q(405369, 31250), first) in ratios)
    check(Q(1346544, 103823) < Q(405369, 31250) < Q(44, 3))
    for w, m, use_poly in product((first, second), (1, 2), (False, True)):
        n, (a2, a1), (b3, b2, b1) = mixed_coefficients(w)
        types = [i for i, k in enumerate(w) for _ in range(k*m)]
        high = high_labels(len(types), use_poly)
        a, b = ({40*u+x for u, i in zip(high, types) for x in group[i]}
                for group in (blocks, reflected))
        verify_pair(a, b, n*m, (a2*m*m+a1*m, b3*m**3+b2*m*m+b1*m), via_table=m == 1)
    print("16C  9 cross-correlations, 8 mixed pairs up to 100 points,"
          " 455 ratios, minimum 1346544/103823 for (11,2,1)")


def check_negative_moment():
    def weight(a):
        return a + Q(comb(a+2, 3)-a, 729)

    x = Q(13247, 10000)
    check(x > 1 and x**3 < x+1)
    check(weight(5) == Q(5*735, 729) and weight(5)**30 < x**173)
    check((3-Q(173, 60))/7 == Q(1, 60))
    # The first block factors as (1-x+x^3)(1+x+x^2). Use independent
    # copies with spacings 1, 16, ... to test cancellations in signed products.
    signal = Counter({0: 1})
    for depth in range(1, 4):
        d = 16**(depth-1)
        signal = multiply(signal, {0: 1, d: -1, 3*d: 1})
        signal = multiply(signal, {0: 1, d: 1, 2*d: 1})
        check(set(signal.values()) == {1} and len(signal) == 3**depth)
        triple = multiply(signal, multiply(signal, signal))
        t = sum(c*c for c in triple.values())
        s = sum(Q(1, c**6) for c in triple.values())
        check(s <= weight(3)**(2*depth) and len(signal)**24 <= t**7*s)
    print("B4   rational exponent certificate and 3 signed-product moment tests")


def check_mixed(a, b, energy):
    """Count ordered pairs at repeated mixed differences, including zero."""
    c = differences(a, b)
    n = len(a)
    repeated = sum(v for v in c.values() if v > 1)
    check(repeated <= n + 3*n*len(a-b) + energy)


def check_small_tables():
    count = inequivalent = 0
    for period in (0, *range(2, 11)):
        width = period or 12
        classes = defaultdict(list)
        for mask in range(1, 1 << width):
            if not period and mask % 2 == 0:
                continue  # translate each line set to minimum 0
            a = {j for j in range(width) if mask >> j & 1}
            c = differences(a, a, period)
            key = tuple(sorted(c.items()))
            classes[key].append(a)
        for key, family in classes.items():
            e, m = table_counts(Counter(dict(key)), period)
            for a, b in combinations_with_replacement(family, 2):
                count += 1
                tau, aligned = best_alignment(a, b, period)
                check_alignment(len(a), e, m, tau)
                if not period:
                    check_mixed(a, b, e)
                    check_mixed(a, aligned, e)
                if tau:
                    inequivalent += 1
                    check(256**2*m*m > len(a)**5)
        if period == 0:
            check(inequivalent > 0, "line sample contains no ambiguity")
    print("15A  finite alignment bounds on", count, "pairs including", inequivalent,
          "inequivalent pairs (line [0,11], cyclic orders 2..10)")


def check_bohr_arithmetic():
    # B7 exponent identity in the ring Z[z]/(z^q-1), allowing gcd(a,q)>1
    # and multiple support elements represented by the same residue.
    support = (-18, -11, -2, 0, 3, 8, 12, 19)
    for q in range(1, 24):
        for a in range(q):
            residues = [(w*a + q//2) % q - q//2 for w in support]
            d = max(map(abs, residues))
            check(2*d <= q)
            for k in range(q):
                for w, r in zip(support, residues):
                    exponent = r + d
                    check(0 <= exponent <= 2*d)
                    check((k*(exponent-d-w*a)) % q == 0)
                    check((k*(2*d-exponent-d+w*a)) % q == 0)
    # B8 uses pi < 4, the sixth moment <= 7 n^3 and L <= n^2 / 32.
    eps = Q(1, 2**18)
    check(16*8*4*eps*49 < Q(1, 8))
    check((2 - Q(4, 32) - Q(1, 2))/2 >= Q(1, 2))
    check(7/Q(1, 2)**3 == 56)
    print("B7-8 residue exponents for q<=23, Holder and measure constants")


if __name__ == "__main__":
    check_cyclic()
    check_direct()
    check_blocks()
    check_negative_moment()
    check_small_tables()
    check_bohr_arithmetic()
    print("All finite arithmetic checks passed.")
