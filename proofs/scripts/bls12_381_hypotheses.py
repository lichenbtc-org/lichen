#!/usr/bin/env python3
"""The three facts about BLS12-381's E(Fp) that the Lean lemmas take as hypotheses, checked by computation.

H1: the order of E(Fp) is odd (no point has y = 0).
H2: H_EFF = 1 - z is invertible modulo q, the order of G1.
H3: H_EFF * P lies in G1 for every point P of E(Fp).

Standard library only, deterministic. Prints one line per check and exits nonzero if any fails.
"""

import math
import sys

Z = -0xD201000000010000
P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
Q = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
B = 4
G = (
    0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
    0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
)
H_EFF = 0xD201000000010001
H = 0x396C8C005555E1568C00AAAB0000AAAB
N = P + 1 - (Z + 1)
M_PRIMES = (11, 10177, 859267, 52437899)
M = math.prod(M_PRIMES)
SCALAR_BITS = 319
MILLER_RABIN_BASES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
)

failures = []


def check(name, condition, detail=""):
    print(f"{'ok  ' if condition else 'FAIL'} {name}{': ' + detail if detail else ''}")
    if not condition:
        failures.append(name)


def on_curve(a):
    """Whether a is the point at infinity (None) or satisfies y^2 = x^3 + 4."""
    return a is None or (a[1] * a[1] - a[0] ** 3 - B) % P == 0


def neg(a):
    return None if a is None else (a[0], -a[1] % P)


def add(a, b):
    """The chord and tangent law on E(Fp), affine, with every exceptional case."""
    if a is None:
        return b
    if b is None:
        return a
    (x1, y1), (x2, y2) = a, b
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        slope = 3 * x1 * x1 * pow(2 * y1, -1, P) % P
    else:
        slope = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (slope * slope - x1 - x2) % P
    return (x3, (slope * (x1 - x3) - y1) % P)


def mul(k, a):
    """k * a for an integer k >= 0, by double and add."""
    result = None
    while k:
        if k & 1:
            result = add(result, a)
        a = add(a, a)
        k >>= 1
    return result


def points():
    """Points of E(Fp) in a fixed order: x = 1, 2, 3, ... where x^3 + 4 is a square, with the smaller root y."""
    x = 0
    while True:
        x += 1
        rhs = (x**3 + B) % P
        y = pow(rhs, (P + 1) // 4, P)
        if y * y % P == rhs:
            yield (x, min(y, P - y))


def prime_by_trial_division(n):
    """Exact primality for small n."""
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def strong_probable_prime(n):
    """Miller-Rabin to 40 fixed prime bases. A probabilistic test: the primality of p and q is a standard published fact about BLS12-381, rechecked here, not proved."""
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for base in MILLER_RABIN_BASES:
        x = pow(base, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def in_span(t1, t2, order):
    """Whether t2 = k * t1 for some 0 <= k < order, by baby-step giant-step: every such k is i + j * b with 0 <= i, j < b = ceil(sqrt(order)), and t2 = k * t1 iff t2 - j * b * t1 = i * t1."""
    b = math.isqrt(order - 1) + 1
    baby, current = set(), None
    for _ in range(b):
        baby.add(current)
        current = add(current, t1)
    step, current = neg(mul(b, t1)), t2
    for _ in range(b):
        if current in baby:
            return True
        current = add(current, step)
    return False


def constants():
    """C0. The relations among the constants, as the note and the Rust code use them."""
    check("C0 p = (z-1)^2 (z^4 - z^2 + 1)/3 + z", (Z - 1) ** 2 * (Z**4 - Z**2 + 1) % 3 == 0 and P == (Z - 1) ** 2 * (Z**4 - Z**2 + 1) // 3 + Z)
    check("C0 q = z^4 - z^2 + 1", Q == Z**4 - Z**2 + 1)
    check("C0 h_eff = 1 - z = 3m, m = 11 * 10177 * 859267 * 52437899", H_EFF == 1 - Z == 3 * M)
    check("C0 h = (z-1)^2 / 3 = 3 m^2", H == (Z - 1) ** 2 // 3 == 3 * M * M)
    check("C0 N = p + 1 - (z + 1) = h q = 3 m^2 q", N == H * Q == 3 * M * M * Q)
    check("C0 p = 3 mod 4 (square roots by one exponentiation), p = 1 mod 3", P % 4 == 3 and P % 3 == 1)
    check("C0 0 < h_eff < q", 0 < H_EFF < Q)


def primality():
    """C1. 3 and the primes of m by trial division (exact), pairwise distinct; p and q by Miller-Rabin (probabilistic)."""
    small = (3,) + M_PRIMES
    check("C1 3, 11, 10177, 859267, 52437899 are distinct primes", all(map(prime_by_trial_division, small)) and len(set(small)) == len(small))
    check("C1 p is a strong probable prime to 40 bases", strong_probable_prime(P))
    check("C1 q is a strong probable prime to 40 bases", strong_probable_prime(Q))
    check("C1 q is prime to 3m", math.gcd(Q, 3 * M) == 1)


def group_order():
    """C2. #E(Fp) = N. The generator g is a point other than O with q * g = O, so it has order q (q is prime) and q divides #E(Fp) (Lagrange). Hasse: #E(Fp) lies in [p + 1 - 2 sqrt p, p + 1 + 2 sqrt p], an interval of length 4 sqrt p < q, which therefore holds at most one multiple of q. N is a multiple of q in it."""
    check("C2 g is on the curve, g != O, q g = O", G is not None and on_curve(G) and mul(Q, G) is None)
    check("C2 N is in the Hasse interval: (N - p - 1)^2 <= 4p", (N - P - 1) ** 2 <= 4 * P)
    check("C2 q > 4 sqrt p: q^2 > 16 p", Q * Q > 16 * P)
    check("C2 q divides N", N % Q == 0)
    check("C2 hence #E(Fp) = N", not failures, f"{N.bit_length()} bits")


def h1():
    """C3. H1: N is odd. Independently: a point with y = 0 has x^3 = -4, and -4 is not a cube in Fp (p = 1 mod 3, Euler's criterion for cubes)."""
    check("C3 H1: #E(Fp) is odd", N % 2 == 1)
    check("C3 H1: -4 is not a cube mod p, so no point has y = 0", pow(-B % P, (P - 1) // 3, P) != 1)


def h2():
    """C4. H2: h_eff is invertible modulo q."""
    check("C4 H2: gcd(h_eff, q) = 1", math.gcd(H_EFF, Q) == 1, f"h_eff^-1 mod q = {pow(H_EFF, -1, Q):#x}")


def h3():
    """C5. H3 by certificate. #E(Fp) = 3 m^2 q with 3, the four primes of m and q pairwise distinct, so E(Fp) is the direct sum of its Sylow subgroups, of orders 3, l^2 (l | m) and q. h_eff = 3m kills the part of order 3. It kills the part of order l^2 iff that part is not cyclic, which holds iff it contains two points t1, t2 of order l with t2 outside <t1>: then <t1, t2> has l^2 elements, so it is the whole Sylow subgroup, of exponent l. Then h_eff * P has order dividing q for every P, that is, lies in G1 = E(Fp)[q], the only subgroup of order q. Regrouping the Sylow subgroups (m is squarefree and prime to 3q): E(Fp) = Z/m x Z/(3 m q)."""
    for l in M_PRIMES:
        cofactor, found = N // (l * l), []
        for tried, point in enumerate(points()):
            if len(found) == 2 or tried == 200:
                break
            t = mul(cofactor, point)
            if t is None:
                continue
            if mul(l, t) is not None:
                check(f"C5 H3: COUNTEREXAMPLE, a point of order {l}^2", False, f"(N / {l}^2) * {point}")
                return
            if not found or not in_span(found[0], t, l):
                found.append(t)
        ok = len(found) == 2 and all(on_curve(t) and t is not None and mul(l, t) is None for t in found) and not in_span(found[0], found[1], l)
        check(f"C5 H3: two independent points of order {l}", ok)
    check("C5 H3: h_eff kills the cofactor part, E(Fp) = Z/m x Z/(3 m q)", not failures)


def spot_checks():
    """C6. H3's statement and the Rust code's definitions on 16 points of the whole curve: q * (h_eff * P) = O; g1_part(P) = (h_eff^-1 mod q) * (h_eff * P) is in G1 and P - g1_part(P) is killed by h_eff; and the INTEGER h_eff * s times P is r * g1_part(P) for r = h_eff * s mod q."""
    inverse = pow(H_EFF, -1, Q)
    scalars = (0, 1, Q - 1, 0x1234567890ABCDEF1234567890ABCDEF1234567890ABCDEF1234567890ABCDEF % Q, Q // 3)
    sample = [point for point, _ in zip(points(), range(16))]
    check("C6 a sampled point is outside G1", any(mul(Q, point) is not None for point in sample))
    cleared = [mul(H_EFF, point) for point in sample]
    check("C6 q (h_eff P) = O", all(mul(Q, c) is None for c in cleared))
    parts = [mul(inverse, c) for c in cleared]
    check("C6 g1_part(P) is in G1, P - g1_part(P) is killed by h_eff", all(mul(Q, part) is None and mul(H_EFF, add(point, neg(part))) is None for point, part in zip(sample, parts)))
    check("C6 (h_eff s) P = (h_eff s mod q) g1_part(P), h_eff s an integer", all(mul(H_EFF * s, point) == mul(H_EFF * s % Q, part) for point, part in zip(sample, parts) for s in scalars))


def sizes():
    """C7. The sizes the note quotes: n = 319 scalar bits, and the statistical distance bound 2n / #E(Fp)."""
    check("C7 n = 319 = 255 + 63 + 1 bits hold h_eff (q - 1)", SCALAR_BITS == Q.bit_length() + H_EFF.bit_length() and H_EFF * (Q - 1) < 2**SCALAR_BITS)
    check("C7 2n / #E(Fp) < 2^-371", 2 * SCALAR_BITS * 2**371 < N, f"log2 = {math.log2(2 * SCALAR_BITS) - math.log2(N):.1f}")


def main():
    for step in (constants, primality, group_order, h1, h2, h3, spot_checks, sizes):
        step()
    if failures:
        print(f"{len(failures)} check(s) failed")
        sys.exit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
