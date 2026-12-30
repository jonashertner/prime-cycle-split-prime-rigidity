#!/usr/bin/env python3
"""
Standalone zero-dependency exact verifier for:
"Intrinsic Positive-Characteristic Rigidity and Structural Boundaries on Split Prime Cycles"

Runs cleanly under `python3 -W error verify_split_prime_rigidity.py` (exit 0).
Verifies every computational table, exact rational inequality, finite-field witness,
characteristic-2 / odd-characteristic PGL_2-inverted subfield dichotomy, and
Sidon-floor / codimension-4 certificate in the manuscript.
"""

import cmath
from fractions import Fraction
from itertools import product
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def rat_cbrt_lo(num: int, den: int, scale: int = 10000) -> Fraction:
    target = (num * (scale ** 3)) // den
    k = int(round(target ** (1.0 / 3.0)))
    while (k + 1) ** 3 <= target:
        k += 1
    while k ** 3 > target:
        k -= 1
    assert den * (k ** 3) <= num * (scale ** 3)
    return Fraction(k, scale)


def rat_cbrt_hi(num: int, den: int, scale: int = 10000) -> Fraction:
    target = (num * (scale ** 3) + den - 1) // den
    k = int(round(target ** (1.0 / 3.0)))
    while k > 0 and (k - 1) ** 3 >= target:
        k -= 1
    while k ** 3 < target:
        k += 1
    assert den * (k ** 3) >= num * (scale ** 3)
    return Fraction(k, scale)


def rat_sqrt_lo(frac: Fraction, scale: int = 10000) -> Fraction:
    target = (frac.numerator * (scale ** 2)) // frac.denominator
    k = math.isqrt(target)
    assert frac.denominator * (k ** 2) <= frac.numerator * (scale ** 2)
    return Fraction(k, scale)


def rat_sqrt_hi(frac: Fraction, scale: int = 10000) -> Fraction:
    target = (frac.numerator * (scale ** 2) + frac.denominator - 1) // frac.denominator
    k = math.isqrt(target)
    if k * k < target:
        k += 1
    assert frac.denominator * (k ** 2) >= frac.numerator * (scale ** 2)
    return Fraction(k, scale)


def icbrt_floor(n: int) -> int:
    r = int(round(n ** (1.0 / 3.0)))
    while r ** 3 > n:
        r -= 1
    while (r + 1) ** 3 <= n:
        r += 1
    return r


def poly_trim(a: list[int], q: int) -> list[int]:
    res = [c % q for c in a]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_add(a: list[int], b: list[int], q: int) -> list[int]:
    n = max(len(a), len(b))
    return poly_trim(
        [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)],
        q,
    )


def poly_sub(a: list[int], b: list[int], q: int) -> list[int]:
    n = max(len(a), len(b))
    return poly_trim(
        [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)],
        q,
    )


def poly_mul(a: list[int], b: list[int], q: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % q
    return poly_trim(res, q)


def poly_deriv(a: list[int], q: int) -> list[int]:
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % q for i in range(1, len(a))], q)


def poly_divmod(a: list[int], b: list[int], q: int) -> tuple[list[int], list[int]]:
    aa = poly_trim(a, q)
    bb = poly_trim(b, q)
    assert bb != [0]
    db = len(bb) - 1
    inv = pow(bb[-1], q - 2, q)
    if len(aa) - 1 < db:
        return [0], aa
    quo = [0] * (len(aa) - db)
    for i in range(len(aa) - 1, db - 1, -1):
        if aa[i] != 0:
            c = (aa[i] * inv) % q
            quo[i - db] = c
            for j in range(db + 1):
                aa[i - db + j] = (aa[i - db + j] - c * bb[j]) % q
    return poly_trim(quo, q), poly_trim(aa, q)


def poly_gcd(a: list[int], b: list[int], q: int) -> list[int]:
    aa = poly_trim(a, q)
    bb = poly_trim(b, q)
    while bb != [0]:
        _, rem = poly_divmod(aa, bb, q)
        aa, bb = bb, rem
    inv = pow(aa[-1], q - 2, q)
    return [(c * inv) % q for c in aa]


def check_section_1_1_minimality_example() -> None:
    """Verify why minimal F_q-linear dependence is strictly stronger than minimal vanishing subsum."""
    q = 101
    fs = [
        ([2, 0, 0], (0, 0)),
        ([0, 3, 0], (1, 0)),
        ([0, 0, 1], (2, 0)),
        ([(-2) % q, (-2) % q, 0], (0, 1)),
        ([0, (-1) % q, (-1) % q], (1, 1)),
    ]
    assert len({e for _, e in fs}) == 5
    assert [sum(f[0][d] for f in fs) % q for d in range(3)] == [0, 0, 0]
    for mask in range(1, 31):
        sub = [sum(fs[i][0][d] for i in range(5) if (mask >> i) & 1) % q for d in range(3)]
        assert sub != [0, 0, 0]
    # 3*f1 + 2*f2 + 3*f4 = 0 gives a minimal F_q-linearly dependent triple (K = 3),
    # whereas the 5-term minimal vanishing sum has rank 3 < 4.
    assert [(3 * fs[0][0][d] + 2 * fs[1][0][d] + 3 * fs[3][0][d]) % q for d in range(3)] == [0, 0, 0]
    print("[PASS] Section 1.1: minimal F_q-linear dependence vs minimal vanishing subsum verified.")


def check_theorem_1_2_exact() -> None:
    """Exact rational certification of Theorem 1.2 for u in [9, 399] and tail u >= 400."""
    # 1. Six-sector hexagonal norm identity on a signed grid
    for h in (1, 2, 3, 5):
        for m in range(-12, 13):
            for n in range(-12, 13):
                lhs = max(0, -m) + h * max(0, -n) + max(0, m + h * n)
                rhs = max(abs(m), abs(h * n), abs(m + h * n))
                assert lhs == rhs

    # 2. Finite range u in [9, 399]
    worst_F = Fraction(0)
    worst_pair = None
    max_deg_ratio = Fraction(0)
    for u in range(9, 400):
        X_dn = rat_cbrt_lo(9 * (u ** 3), 4)
        X_up = rat_cbrt_hi(9 * ((u + 1) ** 3), 4)
        c2_min = Fraction(12 * u, 1) / X_up
        C_min = math.isqrt(c2_min.numerator // c2_min.denominator)
        C_max = math.isqrt(u)
        assert C_min >= 2
        for C in range(C_min, C_max + 1):
            B = u // C
            U = B * C
            M = (732 * U) // 1000
            assert U >= 3 and B >= C and M >= 1
            a_lo = max(Fraction(4, 1), C * rat_sqrt_lo(X_dn / u))
            b_hi = min(
                rat_sqrt_hi(Fraction(4, 3) * X_up),
                (C + 1) * rat_sqrt_hi(Fraction(4, 3) * X_up / u),
            )
            if a_lo > b_hi:
                continue
            beta = Fraction(4 * (C - 1), 3) * X_up
            val_lo = (Fraction(U, 1) / X_dn + (B - 1) * a_lo + beta / a_lo) / M
            val_hi = (Fraction(U, 1) / X_dn + (B - 1) * b_hi + beta / b_hi) / M
            val = max(val_lo, val_hi)
            assert val <= Fraction(4, 1)
            assert Fraction(2 * U + B - 2, 1) <= 2 * a_lo * X_dn
            assert Fraction(3 * U - 2, 1) <= 2 * (X_dn ** 2) / b_hi
            deg_p = (M * val) / (X_dn ** 2)
            assert deg_p < Fraction(2, 1)
            if val > worst_F:
                worst_F = val
                worst_pair = (u, C)
            if deg_p > max_deg_ratio:
                max_deg_ratio = deg_p

    # 3. Tail u >= 400 exact rational inequalities (matching Lean thm5)
    assert 4 * (12 * 65) ** 3 > (9 ** 4) * (66 ** 3)
    assert 4 * (131 ** 3) < 9 * (100 ** 3)
    assert 9 * (401 ** 3) * (1000 ** 3) < 4 * (1314 ** 3) * (400 ** 3)
    assert 4 * 1314 * 1000 < 3 * (1324 ** 2)
    assert (732 * 381 - 1000) * 19 > 692 * 381 * 20
    assert 1000 * 12 + 25 * 1324 * 524 < 2761 * 12 * 524
    assert 2761 < 4 * 692
    assert 7 * 100 < 3 * 8 * 131
    assert 3 * 100 < 2 * 131 * 20
    assert 4 * 10000 < 2 * (131 ** 2) * 400

    # 4. Exact trinomial root check on minimal split primes
    for p, q in ((3, 7), (5, 11), (7, 29), (11, 23), (13, 53), (23, 47)):
        assert is_prime(p) and is_prime(q) and (q - 1) % p == 0
        g = next(pow(a, (q - 1) // p, q) for a in range(2, q) if pow(a, (q - 1) // p, q) != 1)
        H = [pow(g, i, q) for i in range(p)]
        s = icbrt_floor(p)
        if s ** 3 < p:
            s += 1
        cap = 4 * s
        max_roots = 0
        for r in range(1, p):
            for c1 in range(1, q):
                counts: dict[int, int] = {}
                for u in H:
                    val = (pow(u, r, q) - c1 * u) % q
                    counts[val] = counts.get(val, 0) + 1
                m_here = max((v for k, v in counts.items() if k != 0), default=0)
                if m_here > max_roots:
                    max_roots = m_here
        assert max_roots <= cap

    print(
        f"[PASS] Theorem 1.2: u in [9, 399] worst F = {float(worst_F):.6f} at {worst_pair} "
        f"(max deg/p = {float(max_deg_ratio):.4f} < 2); tail u >= 400 ratio < 2761/692 = {2761/692:.4f} < 4."
    )


def check_theorem_1_3_simplex() -> None:
    """Verify Ehrhart lattice counts |Z^d cap K_M| = (M+1)^t - M^t => Vol(K_1) = t."""
    for t in range(2, 7):
        d = t - 1
        for M in range(1, 5):
            count = 0
            for y in product(range(-M, M + 1), repeat=d):
                if max((0,) + y) - min((0,) + y) <= M:
                    count += 1
            assert count == (M + 1) ** t - (M ** t)
    print("[PASS] Theorem 1.3: simplex-difference body Ehrhart identity (M+1)^t - M^t verified for t in [2, 6].")


def check_theorem_1_4_hbk_and_census() -> None:
    """Verify Theorem 1.4 (N in [37, 255], tail N >= 256) and all 19 census table rows."""
    # 1. Exact rational Stepanov-Karamata hull for all 110 odd N in [37, 255]
    max_ratio_sq = Fraction(0)
    max_N = 0
    for N in range(37, 256, 2):
        q = math.isqrt(N ** 3)
        if q * q < N ** 3:
            q += 1
        assert q * q >= N ** 3 and (q - 1) ** 2 < N ** 3
        S = [0]
        K = 1
        while S[-1] < N:
            b0 = max(1, icbrt_floor(2 * K * N))
            best = N
            for B in range(max(1, b0 - 1), b0 + 3):
                if (B - 1) * N >= q:
                    continue
                A = min(N // B, q - 1 - (B - 1) * N)
                if A < 1:
                    continue
                M = min(q, 2 * A)
                if M < 1:
                    continue
                C = (K * (M * A + M * (M - 1) // 2)) // (A * B) + 1
                assert A * B <= N
                assert (B - 1) * N + (A - 1) < q
                assert A * B * C > K * (M * A + M * (M - 1) // 2)
                val = ((A - 1) + (B + C - 2) * N) // M
                if val < best:
                    best = val
            S.append(max(S[-1], min(N, best)))
            K += 1
        assert (K - 2) ** 2 < N  # K_last <= ceil(sqrt(N))
        hull = [(0, 0)]
        for i in range(1, len(S)):
            pt = (i, S[i])
            while len(hull) >= 2:
                x1, y1 = hull[-2]
                x2, y2 = hull[-1]
                x3, y3 = pt
                if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) >= 0:
                    hull.pop()
                else:
                    break
            hull.append(pt)
        assert hull[-1][1] >= N
        sum_sq = sum(
            Fraction((hull[i + 1][1] - hull[i][1]) ** 2, hull[i + 1][0] - hull[i][0])
            for i in range(len(hull) - 1)
        )
        ratio_sq = (sum_sq * sum_sq) / (N ** 3)
        assert ratio_sq <= Fraction(36, 1)
        if ratio_sq > max_ratio_sq:
            max_ratio_sq = ratio_sq
            max_N = N

    # 2. Tail N >= 256 exact rational inequalities (matching Lean thm6)
    assert Fraction(16 * (27 ** 3), 9 * (10 ** 3)) == Fraction(34992, 1000) < Fraction(36, 1)
    assert Fraction(10, 27) ** 3 < Fraction(1, 19)
    assert Fraction(1, 19) < Fraction(23, 100) ** 2
    assert Fraction(23, 100) + Fraction(1, 16) < Fraction(1, 2)
    assert 1259 ** 3 < 2 * (1000 ** 3) < 1260 ** 3
    tail_coeff = (
        Fraction(1, 72)
        + Fraction(8, 15) * (Fraction(1260, 1000) ** 2)
        + Fraction(9, 4) * Fraction(1000, 1259)
    )
    assert tail_coeff == Fraction(750038983, 283275000) < Fraction(27, 10)

    # 3. Exact recomputation of all 19 census rows
    census_rows = [
        (7, 29, 21, 3, 119),
        (7, 71, 28, 2, 91),
        (11, 23, 22, 6, 671),
        (11, 199, 55, 3, 275),
        (13, 53, 52, 6, 689),
        (13, 313, 78, 4, 429),
        (17, 103, 102, 6, 1105),
        (17, 307, 136, 4, 697),
        (19, 191, 133, 6, 1311),
        (19, 419, 171, 4, 855),
        (23, 47, 46, 12, 6095),
        (23, 599, 184, 4, 1679),
        (29, 59, 58, 15, 12209),
        (29, 929, 377, 4, 2001),
        (31, 311, 248, 6, 4371),
        (31, 1117, 434, 4, 2263),
        (47, 104059, 1128, 2, 4371),
        (101, 10303, 4040, 8, 31209),
        (257, 66821, 26985, 6, 191465),
    ]
    for p, q, exp_sumset, exp_max_ni, exp_e2 in census_rows:
        assert is_prime(p) and is_prime(q) and (q - 1) % p == 0
        g = next(pow(a, (q - 1) // p, q) for a in range(2, q) if pow(a, (q - 1) // p, q) != 1)
        counts: dict[int, int] = {}
        cur = 1
        for _ in range(p):
            key = pow((1 + cur) % q, p, q)
            counts[key] = counts.get(key, 0) + 1
            cur = (cur * g) % q
        assert (p * len(counts), max(counts.values()), p * sum(v * v for v in counts.values())) == (
            exp_sumset,
            exp_max_ni,
            exp_e2,
        )
        if q * q >= p ** 3:
            assert (exp_e2 ** 2) <= 36 * (p ** 5)

    print(
        f"[PASS] Theorem 1.4: all 110 odd N in [37, 255] certified (worst sqrt(E^2/N^5) = "
        f"{math.sqrt(float(max_ratio_sq)):.4f} < 6 at N={max_N}); N >= 256 coeff = {float(tail_coeff):.5f} < 2.7; "
        "all 19 census rows exact."
    )


def check_theorem_2_1_witnesses_and_mrs() -> None:
    """Verify all four 3-partition witnesses (both theta congruences) and MRS capacity thresholds."""
    witnesses = [
        ("p=11,q=23,D=4", 11, 23, 4, 4, [18, 16, 0, 9, 3], [22, 15, 12, 7, 19], [6, 15, 11, 7, 1], [16, 11]),
        ("p=13,q=53,D=5", 13, 53, 16, 5, [52, 47, 30, 7, 7, 16], [7, 30, 8, 18, 0, 36], [47, 29, 15, 28, 46, 1], [11, 36, 46]),
        ("p=17,q=307,D=7", 17, 307, 273, 7, [301, 161, 96, 38, 2, 83, 10, 230], [305, 270, 157, 145, 280, 303, 222, 76], [8, 183, 54, 124, 25, 228, 75, 1], [211, 139, 86, 47, 288]),
        ("p=19,q=419,D=8", 19, 419, 114, 8, [337, 60, 34, 247, 0, 23, 302, 171, 83], [312, 211, 93, 298, 249, 392, 55, 338, 335], [189, 148, 292, 293, 170, 4, 62, 329, 1], [116, 87, 358, 27, 100, 151]),
    ]
    for label, p, q, g, D, F0, F1, F2, Q in witnesses:
        assert is_prime(p) and is_prime(q) and (q - 1) % p == 0 and D < q
        assert g != 1 and pow(g, p, q) == 1
        assert len(F0) - 1 == D and len(F1) - 1 == D and len(F2) - 1 == D
        assert poly_add(poly_add(F0, F1, q), F2, q) == [0]
        assert poly_gcd(F0, F1, q) == [1]
        assert poly_gcd(F1, F2, q) == [1]
        assert poly_gcd(F2, F0, q) == [1]
        xp_m1 = [q - 1] + [0] * (p - 1) + [1]
        assert poly_mul(poly_mul(F0, F1, q), F2, q) == poly_mul(xp_m1, Q, q)
        W = poly_sub(poly_mul(F0, poly_deriv(F1, q), q), poly_mul(poly_deriv(F0, q), F1, q), q)
        assert W != [0]
        Wt = [0] + W
        S = poly_add(poly_add(poly_mul(F0, F0, q), poly_mul(F0, F1, q), q), poly_mul(F1, F1, q), q)
        lhs1 = poly_mul([(p * p) % q], poly_mul(Q, Q, q), q)
        rhs1 = poly_mul(poly_mul(Wt, Wt, q), S, q)
        assert poly_divmod(poly_sub(lhs1, rhs1, q), xp_m1, q)[1] == [0]
        delta = poly_mul(poly_mul(poly_sub(F0, F1, q), poly_sub(F1, F2, q), q), poly_sub(F2, F0, q), q)
        lhs2 = poly_mul([(2 * p * p * p) % q], poly_mul(poly_mul(Q, Q, q), Q, q), q)
        rhs2 = poly_mul(poly_mul(poly_mul(Wt, Wt, q), Wt, q), delta, q)
        assert poly_divmod(poly_sub(lhs2, rhs2, q), xp_m1, q)[1] == [0]

    # MRS capacity thresholds: mu = 3 ties trivial 3, mu >= 4 strictly beats 3, mu >= 10 strictly beats 1/sqrt(2)
    assert Fraction(2 * 3, 3 - 1) == Fraction(3, 1)
    assert Fraction(2 * 4, 4 - 1) < Fraction(3, 1)
    for mu in range(2, 10):
        assert 2 * (2 * mu - 1) ** 2 > (3 * (mu - 1)) ** 2
    for mu in range(10, 40):
        assert 2 * (2 * mu - 1) ** 2 < (3 * (mu - 1)) ** 2
    assert Fraction(15, 32) > Fraction(65, 172) and Fraction(31, 45) < Fraction(719, 1000)
    # Sharpness of q > k via Frobenius X -> X^23 lift of (p=11, q=23, D=4)
    assert 22 * 22 == 484 > 426 == 22 * 11 + 2 * 92
    print("[PASS] Theorem 2.1: all 4 split-prime witnesses (both theta congruences) and MRS thresholds verified.")


def check_theorem_1_5_barriers() -> None:
    """Verify H_{3D} barriers, PGL_2-inverted subfield dichotomy (odd & char 2), and (p=47, q=104059)."""
    # 1. Composite prime-field subgroup H_{3D} witnesses
    for D, q, g, exp_e2 in ((5, 241, 24, 555), (7, 463, 450, 1197)):
        N = 3 * D
        assert is_prime(D) and is_prime(q) and (q - 1) % N == 0 and q > N * N
        H = [pow(g, i, q) for i in range(N)]
        assert len(set(H)) == N and pow(g, N, q) == 1
        w = pow(g, D, q)
        assert w != 1 and (1 + w + w * w) % q == 0
        counts: dict[int, int] = {}
        for x in H:
            for y in H:
                s = (x + y) % q
                counts[s] = counts.get(s, 0) + 1
        e2 = sum(v * v for v in counts.values())
        assert e2 == exp_e2 and (e2 ** 2) <= 36 * (N ** 5)
        A = 2 * D
        assert A * A > (D + 1) * N

    # 2. PGL_2-inverted subfields in odd characteristic (primes & odd prime power t = 9)
    for t in (3, 5, 7, 11, 13, 17):
        assert is_prime(t)
        d = next(a for a in range(2, t) if pow(a, (t - 1) // 2, t) == t - 1)
        pts = []
        for x in range(t):
            den = (x * x - d) % t
            assert den != 0
            inv = pow(den, t - 2, t)
            pts.append(((x * inv) % t, inv))
        sums: dict[tuple[int, int], int] = {}
        for p1 in pts:
            for p2 in pts:
                s = ((p1[0] + p2[0]) % t, (p1[1] + p2[1]) % t)
                sums[s] = sums.get(s, 0) + 1
        e2 = sum(v * v for v in sums.values())
        assert e2 == 3 * t * t - 5 * t + 3 <= 3 * t * t
        # Check projective Bombieri-Weil additive Fourier bound |1 + sum| <= 2*sqrt(t) on F_{t^2}^*
        max_proj = 0.0
        for u in range(t):
            for v in range(t):
                if u == 0 and v == 0:
                    continue
                total = sum(
                    cmath.exp(2j * math.pi * ((u * a + v * b) % t) / t) for a, b in pts
                )
                max_proj = max(max_proj, abs(1.0 + total))
        assert max_proj <= 2.0 * math.sqrt(t) + 1e-9

    # 3. PGL_2-inverted subfields in prime powers t = 2, 4, 8, 16 (char 2) and t = 9 (odd char 3)
    irreds = {
        (2, 1): [1, 1],
        (2, 2): [1, 1, 1],
        (2, 3): [1, 1, 0, 1],
        (2, 4): [1, 1, 0, 0, 1],
        (3, 2): [1, 0, 1],
    }
    for (p, r), modp in irreds.items():
        t = p ** r

        def ft_add(a: list[int], b: list[int]) -> list[int]:
            return [(a[i] + b[i]) % p for i in range(r)]

        def ft_mul(a: list[int], b: list[int]) -> list[int]:
            res = [0] * (2 * r - 1)
            for i in range(r):
                for j in range(r):
                    res[i + j] = (res[i + j] + a[i] * b[j]) % p
            for i in range(len(res) - 1, r - 1, -1):
                c = res[i]
                if c:
                    for j in range(r + 1):
                        res[i - r + j] = (res[i - r + j] - c * modp[j]) % p
            return res[:r]

        Ft = [list(v) for v in product(range(p), repeat=r)]
        zero = [0] * r
        one = [1] + [0] * (r - 1)
        inv_tbl: dict[tuple[int, ...], list[int]] = {}
        for a in Ft:
            if a == zero:
                continue
            for b in Ft:
                if ft_mul(a, b) == one:
                    inv_tbl[tuple(a)] = b
                    break
        # Find irreducible quadratic v^2 + c1*v + c0 over F_t
        c1, c0 = one, zero
        found = False
        for cand_c1 in Ft:
            if p == 2 and cand_c1 == zero:
                continue
            for cand_c0 in Ft:
                if all(ft_add(ft_add(ft_mul(x, x), ft_mul(cand_c1, x)), cand_c0) != zero for x in Ft):
                    c1, c0 = cand_c1, cand_c0
                    found = True
                    break
            if found:
                break
        assert found
        # Compute S' = {(x - v)^(-1) : x in F_t} in F_t[v]/(v^2 + c1*v + c0).
        # Since (x - v)(x + c1 + v) = x^2 + c1*x - v^2 - c1*v = x^2 + c1*x + c0 != 0,
        # (x - v)^(-1) = (x + c1)/den + (1/den)*v.
        pts_ext = []
        for x in Ft:
            den = ft_add(ft_add(ft_mul(x, x), ft_mul(c1, x)), c0)
            inv = inv_tbl[tuple(den)]
            pts_ext.append((tuple(ft_mul(ft_add(x, c1), inv)), tuple(inv)))
        sums_ext: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
        for p1 in pts_ext:
            for p2 in pts_ext:
                s = (tuple(ft_add(list(p1[0]), list(p2[0]))), tuple(ft_add(list(p1[1]), list(p2[1]))))
                sums_ext[s] = sums_ext.get(s, 0) + 1
        e2 = sum(v * v for v in sums_ext.values())
        expected = (3 * t * t - 2 * t) if p == 2 else (3 * t * t - 5 * t + 3)
        assert e2 == expected <= 3 * t * t
        # Check projective Bombieri-Weil Fourier bound |1 + sum| <= 2*sqrt(t) on F_{t^2}^*
        max_proj = 0.0
        for u in Ft:
            for v in Ft:
                if u == zero and v == zero:
                    continue
                total = 0j
                for a, b in pts_ext:
                    dot = sum(u[i] * a[i] + v[i] * b[i] for i in range(r)) % p
                    total += cmath.exp(2j * math.pi * dot / p)
                max_proj = max(max_proj, abs(1.0 + total))
        assert max_proj <= 2.0 * math.sqrt(t) + 1e-9

    # 4. Exact Sidon-floor and codimension-4 diagnosis at (p = 47, q = 104059)
    p47, q47, g47 = 47, 104059, 80772
    assert is_prime(p47) and is_prime(q47) and (q47 - 1) % p47 == 0 and q47 > p47 ** 3
    assert g47 != 1 and pow(g47, p47, q47) == 1
    H47 = [pow(g47, i, q47) for i in range(p47)]
    assert len(set(H47)) == 47
    counts47: dict[int, int] = {}
    for x in H47:
        for y in H47:
            s = (x + y) % q47
            counts47[s] = counts47.get(s, 0) + 1
    e47 = sum(v * v for v in counts47.values())
    assert e47 == 4371 == 2 * p47 * p47 - p47
    assert len(counts47) == 1128 == p47 * (p47 + 1) // 2
    assert 33 * 33 > 23 * 47 and 33 * 33 < 24 * 47 and 3 * 33 > 47 + 2 * 23
    assert (3 ** 47) > (q47 ** 4)
    print(
        "[PASS] Theorem 1.5: H_{3D} barriers, PGL_2 subfield dichotomy (odd 3t^2-5t+3 & char-2 3t^2-2t, "
        "Bombieri-Weil |1 + sum| <= 2*sqrt(t)), and (p=47, q=104059) exact Sidon floor E_+=4371 verified."
    )


def main() -> None:
    check_section_1_1_minimality_example()
    check_theorem_1_2_exact()
    check_theorem_1_3_simplex()
    check_theorem_1_4_hbk_and_census()
    check_theorem_2_1_witnesses_and_mrs()
    check_theorem_1_5_barriers()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
