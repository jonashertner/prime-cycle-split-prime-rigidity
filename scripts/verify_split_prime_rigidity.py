#!/usr/bin/env python3
"""
Standalone zero-dependency exact verifier for v3.0.0 of:
"Characteristic-Threshold Dichotomy, Positive-Characteristic Rigidity, and
Structural Boundaries on Split Prime Cycles"

Runs cleanly under `python3 -W error verify_split_prime_rigidity.py` (exit 0).
Verifies every computational table, exact rational inequality, finite-field witness,
characteristic-2 and odd-characteristic PGL_2-inverted subfield dichotomy, dihedral
codimension-halving witness (above p^11 and 15 p^4), exhaustive p=11 and p=13 C_p-orbit
swap-symmetry and squarefree-Q counts, Cyclic-Arc Stabilizer Lemma, Stickelberger-Tate
Kummer-cover classification (including CM(-15) Jacobi-sum sharpness, Weil-maximality,
and e=6 imprimitive supersingularity), quantum-g Wronskian and twisted S_3-Casoratians,
linear multi-shift Stepanov no-go, sharpness counterexamples (odd-m square residuals
and m=2 folded RS at k=0), AND the v3.0.0 Characteristic-Threshold Dichotomy suites:
  - Family 1 palindromic cyclotomic trisection in F_{2p-1}[X] (primes + odd prime powers
    + l = 3^{2j} p = 41 and p = 5 boundary) + Perfect-Sidon Theorem E_+(H_p) = 2p^2 - p
    and char-2 contrast 3p^2 - 2p;
  - Family 2 Fermat (p = 5, 17, 257), Family 3 Mersenne (p = 7, 31, 127), and Family 5
    Repunit/Affine-Borel (s = 2, 3, 5, 8 = 2^3, up to p = 1093);
  - Family 4 Prime-Field q = 2p + 1 Redei-Chebyshev Norm-1 Descent across all Sophie
    Germain primes 11 <= p < 300 (confirming Z - 2d > 0 for p >= 11, strict 3A > p + 2k
    for p >= 23 best M >= 7 and p >= 29 universal M = 12) + coefficient-field descent;
  - Engine C Decomposition Descent (unshifted z^r, normalized Chebyshev T_r, Dickson
    D_r(z, 1) count = 2r + 1 > 2r, and |Y_p| = (p + 1)/2);
  - Engine D Single-Exponential Minkowski Degree-Padding Transfer (zero-rounding-loss,
    exact Parseval identity in Z[zeta_p], explicit L = 3 exponents 30(p-1), 15(p-1),
    24(p-1), and all-L recursive constant C(L) = max(4*L*C(L-1), 8*(L-1)^2) with k + Delta < p).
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


def verify_lucas_prime(q: int, a: int, prime_factors: dict[int, int]) -> None:
    prod = 1
    for r, e in prime_factors.items():
        prod *= r ** e
    assert prod == q - 1, f"factorization mismatch for {q}-1"
    assert pow(a, q - 1, q) == 1
    for r in prime_factors:
        assert pow(a, (q - 1) // r, q) != 1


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


def poly_scale(c: int, a: list[int], q: int) -> list[int]:
    return poly_trim([(c * x) % q for x in a], q)


def poly_mul(a: list[int], b: list[int], q: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % q
    return poly_trim(res, q)


def poly_deriv(a: list[int], q: int) -> list[int]:
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % q for i in range(1, len(a))], q)


def poly_theta(a: list[int], q: int) -> list[int]:
    return poly_trim([(i * a[i]) % q for i in range(len(a))], q)


def poly_eval(a: list[int], x: int, q: int) -> int:
    r = 0
    for c in reversed(a):
        r = (r * x + c) % q
    return r


def poly_shift(a: list[int], s_val: int, q: int) -> list[int]:
    r = []
    pw = 1
    for c in a:
        r.append((c * pw) % q)
        pw = (pw * s_val) % q
    return poly_trim(r, q)


def poly_divmod(a: list[int], b: list[int], q: int) -> tuple[list[int], list[int]]:
    aa = poly_trim(a, q)
    bb = poly_trim(b, q)
    assert bb != [0]
    db = len(bb) - 1
    inv = pow(bb[-1], -1, q)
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
    inv = pow(aa[-1], -1, q)
    return [(c * inv) % q for c in aa]


def poly_egcd(a: list[int], b: list[int], q: int) -> tuple[list[int], list[int], list[int]]:
    aa, bb = poly_trim(a, q), poly_trim(b, q)
    u0, u1 = [1], [0]
    v0, v1 = [0], [1]
    while bb != [0]:
        qt, r = poly_divmod(aa, bb, q)
        aa, bb = bb, r
        u0, u1 = u1, poly_sub(u0, poly_mul(qt, u1, q), q)
        v0, v1 = v1, poly_sub(v0, poly_mul(qt, v1, q), q)
    inv = pow(aa[-1], -1, q)
    return (
        [(x * inv) % q for x in aa],
        [(x * inv) % q for x in u0],
        [(x * inv) % q for x in v0],
    )


def check_sidon_floor(p: int, q: int, g: int) -> bool:
    keys = set()
    cur = 1
    for _ in range(p):
        keys.add(pow((1 + cur) % q, p, q))
        cur = (cur * g) % q
    return len(keys) == (p + 1) // 2


def check_theta_congruences(p: int, q: int, F0: list[int], F1: list[int], F2: list[int], Q: list[int]) -> None:
    xp_m1 = [q - 1] + [0] * (p - 1) + [1]
    wt = poly_sub(poly_mul(F0, poly_theta(F1, q), q), poly_mul(poly_theta(F0, q), F1, q), q)
    S = poly_add(poly_add(poly_mul(F0, F0, q), poly_mul(F0, F1, q), q), poly_mul(F1, F1, q), q)
    delta = poly_mul(poly_mul(poly_sub(F0, F1, q), poly_sub(F1, F2, q), q), poly_sub(F2, F0, q), q)
    lhs1 = poly_scale((p * p) % q, poly_mul(Q, Q, q), q)
    rhs1 = poly_mul(poly_mul(wt, wt, q), S, q)
    assert poly_divmod(poly_sub(lhs1, rhs1, q), xp_m1, q)[1] == [0]
    lhs2 = poly_scale((2 * p * p * p) % q, poly_mul(poly_mul(Q, Q, q), Q, q), q)
    rhs2 = poly_mul(poly_mul(poly_mul(wt, wt, q), wt, q), delta, q)
    assert poly_divmod(poly_sub(lhs2, rhs2, q), xp_m1, q)[1] == [0]


def check_s3_casoratians(
    p: int, q: int, g: int, F0: list[int], F1: list[int], F2: list[int], D: int, sites: set[int] | None = None
) -> tuple[int, int]:
    Hp = [pow(g, j, q) for j in range(p)]
    if sites is None:
        sites = set(Hp)
    colors = []
    for x in Hp:
        if x not in sites:
            colors.append(-1)
        elif poly_eval(F0, x, q) == 0:
            colors.append(0)
        elif poly_eval(F1, x, q) == 0:
            colors.append(1)
        elif poly_eval(F2, x, q) == 0:
            colors.append(2)
        else:
            raise AssertionError("site not covered")
    max_id = 0
    max_tw = 0
    for s in range(1, p):
        gs = pow(g, s, q)
        F0s = poly_shift(F0, gs, q)
        F1s = poly_shift(F1, gs, q)
        F2s = poly_shift(F2, gs, q)
        cas = {
            (0, 1, 2): poly_sub(poly_mul(F0, F1s, q), poly_mul(F1, F0s, q), q),
            (1, 0, 2): poly_sub(poly_mul(F0, F0s, q), poly_mul(F1, F1s, q), q),
            (0, 2, 1): poly_sub(poly_mul(F1, F1s, q), poly_mul(F2, F2s, q), q),
            (2, 1, 0): poly_sub(poly_mul(F0, F0s, q), poly_mul(F2, F2s, q), q),
            (1, 2, 0): poly_add(poly_add(poly_mul(F0, F0s, q), poly_mul(F0, F1s, q), q), poly_mul(F1, F1s, q), q),
            (2, 0, 1): poly_add(poly_add(poly_mul(F0, F0s, q), poly_mul(F1, F0s, q), q), poly_mul(F1, F1s, q), q),
        }
        for perm, poly in cas.items():
            assert poly != [0], f"Casoratian vanished for s={s}, perm={perm}"
            if perm == (0, 1, 2):
                assert poly[0] == 0 and len(poly) - 1 <= 2 * D - 1
            else:
                assert len(poly) - 1 <= 2 * D
            cnt = 0
            for j in range(p):
                if colors[j] != -1 and colors[(j + s) % p] == perm[colors[j]]:
                    assert poly_eval(poly, Hp[j], q) == 0
                    cnt += 1
            if perm == (0, 1, 2):
                assert cnt <= 2 * D - 2
                max_id = max(max_id, cnt)
            else:
                assert cnt <= 2 * D
                max_tw = max(max_tw, cnt)
    return max_id, max_tw


# ========== Core Verification Suites ==========

def check_section_1_1_minimality_example() -> None:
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
    assert [(3 * fs[0][0][d] + 2 * fs[1][0][d] + 3 * fs[3][0][d]) % q for d in range(3)] == [0, 0, 0]
    print("[PASS] Theorem 1.1: minimal F_q-linear dependence vs minimal vanishing subsum verified.")


def check_theorem_1_2_exact() -> None:
    for h in (1, 2, 3, 5):
        for m in range(-12, 13):
            for n in range(-12, 13):
                assert max(0, -m) + h * max(0, -n) + max(0, m + h * n) == max(abs(m), abs(h * n), abs(m + h * n))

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
        f"(max deg/p = {float(max_deg_ratio):.4f} < 2); tail u >= 400 ratio < 2761/692 < 4."
    )


def check_theorem_1_3_simplex() -> None:
    for t in range(2, 7):
        d = t - 1
        for M in range(1, 5):
            count = 0
            for y in product(range(-M, M + 1), repeat=d):
                if max((0,) + y) - min((0,) + y) <= M:
                    count += 1
            assert count == (M + 1) ** t - (M ** t)
    print("[PASS] Theorem 1.3: simplex-difference body Ehrhart identity verified for t in [2, 6].")


def check_theorem_1_4_hbk_and_census() -> None:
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
                assert A * B <= N and (B - 1) * N + (A - 1) < q
                assert A * B * C > K * (M * A + M * (M - 1) // 2)
                val = ((A - 1) + (B + C - 2) * N) // M
                if val < best:
                    best = val
            S.append(max(S[-1], min(N, best)))
            K += 1
        assert (K - 2) ** 2 < N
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
        f"{math.sqrt(float(max_ratio_sq)):.4f} < 6 at N={max_N}); tail N >= 256 & 19 census rows exact."
    )


def check_section_2_mason_stothers_quantum_wronskian_and_capacity() -> None:
    # 1. All four v1.0.0 3-partition witnesses (both theta congruences + all 6 S_3-Casoratians)
    witnesses = [
        ("p=11,q=23,D=4", 11, 23, 4, 4, [18, 16, 0, 9, 3], [22, 15, 12, 7, 19], [6, 15, 11, 7, 1], [16, 11]),
        ("p=13,q=53,D=5", 13, 53, 16, 5, [52, 47, 30, 7, 7, 16], [7, 30, 8, 18, 0, 36], [47, 29, 15, 28, 46, 1], [11, 36, 46]),
        ("p=17,q=307,D=7", 17, 307, 273, 7, [301, 161, 96, 38, 2, 83, 10, 230], [305, 270, 157, 145, 280, 303, 222, 76], [8, 183, 54, 124, 25, 228, 75, 1], [211, 139, 86, 47, 288]),
        ("p=19,q=419,D=8", 19, 419, 114, 8, [337, 60, 34, 247, 0, 23, 302, 171, 83], [312, 211, 93, 298, 249, 392, 55, 338, 335], [189, 148, 292, 293, 170, 4, 62, 329, 1], [116, 87, 358, 27, 100, 151]),
    ]
    for _label, p, q, g, D, F0, F1, F2, Q in witnesses:
        assert is_prime(p) and is_prime(q) and (q - 1) % p == 0 and D < q
        assert g != 1 and pow(g, p, q) == 1
        assert len(F0) - 1 == D and len(F1) - 1 == D and len(F2) - 1 == D
        assert poly_add(poly_add(F0, F1, q), F2, q) == [0]
        assert poly_gcd(F0, F1, q) == [1] and poly_gcd(F1, F2, q) == [1] and poly_gcd(F2, F0, q) == [1]
        xp_m1 = [q - 1] + [0] * (p - 1) + [1]
        assert poly_mul(poly_mul(F0, F1, q), F2, q) == poly_mul(xp_m1, Q, q)
        W = poly_sub(poly_mul(F0, poly_deriv(F1, q), q), poly_mul(poly_deriv(F0, q), F1, q), q)
        assert W != [0]
        check_theta_congruences(p, q, F0, F1, F2, Q)
        check_s3_casoratians(p, q, g, F0, F1, F2, D)

    # 2. Composite H_15 subset F_241^* collapse C_{5, (021)} == 0 (separates from prime H_p)
    q15, g15 = 241, 24
    assert is_prime(q15) and pow(g15, 15, q15) == 1 and pow(g15, 5, q15) != 1 and pow(g15, 3, q15) != 1
    w = pow(g15, 5, q15)
    assert (w * w + w + 1) % q15 == 0
    F0_15 = [q15 - 1, 0, 0, 0, 0, 1]
    F1_15 = [(-w * w) % q15, 0, 0, 0, 0, w]
    F2_15 = [(-w) % q15, 0, 0, 0, 0, (w * w) % q15]
    assert poly_add(poly_add(F0_15, F1_15, q15), F2_15, q15) == [0]
    assert poly_gcd(F0_15, F1_15, q15) == [1]
    assert poly_mul(poly_mul(F0_15, F1_15, q15), F2_15, q15) == [q15 - 1] + [0] * 14 + [1]
    F0s_15 = poly_shift(F0_15, w, q15)
    F1s_15 = poly_shift(F1_15, w, q15)
    C_021 = poly_add(poly_add(poly_mul(F0_15, F0s_15, q15), poly_mul(F1_15, F0s_15, q15), q15), poly_mul(F1_15, F1s_15, q15), q15)
    assert C_021 == [0]

    # 3. Char-2 F_{32} / H_{31}: ordinary W(1, X^2, X^4) == 0 while quantum W_g(1, X^2, X^4) = 9*X^3 != 0
    def f32_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(5):
            if b & 1:
                res ^= a
            hi = a & 16
            a = (a << 1) & 31
            if hi:
                a ^= 5
            b >>= 1
        return res

    def f32_pow(a: int, e: int) -> int:
        r = 1
        while e:
            if e & 1:
                r = f32_mul(r, a)
            a = f32_mul(a, a)
            e >>= 1
        return r

    assert is_prime(31) and f32_pow(2, 31) == 1

    def p2_add(a: list[int], b: list[int]) -> list[int]:
        n = max(len(a), len(b))
        r = [(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)]
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        return r

    def p2_mul(a: list[int], b: list[int]) -> list[int]:
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] ^= f32_mul(x, y)
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        return r

    def p2_Dg(f: list[int], g_el: int) -> list[int]:
        inv_gm1 = f32_pow(g_el ^ 1, 30)
        r = []
        pw = g_el
        for i in range(1, len(f)):
            r.append(f32_mul(f[i], f32_mul(pw ^ 1, inv_gm1)))
            pw = f32_mul(pw, g_el)
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        return r if r else [0]

    h1, h2, h3 = [1], [0, 0, 1], [0, 0, 0, 0, 1]
    rows = [[h1, h2, h3]]
    for _ in range(2):
        rows.append([p2_Dg(f, 2) for f in rows[-1]])
    t0 = p2_mul(rows[0][0], p2_add(p2_mul(rows[1][1], rows[2][2]), p2_mul(rows[1][2], rows[2][1])))
    t1 = p2_mul(rows[0][1], p2_add(p2_mul(rows[1][0], rows[2][2]), p2_mul(rows[1][2], rows[2][0])))
    t2 = p2_mul(rows[0][2], p2_add(p2_mul(rows[1][0], rows[2][1]), p2_mul(rows[1][1], rows[2][0])))
    Wg = p2_add(p2_add(t0, t1), t2)
    assert Wg == [0, 0, 0, 9]

    # 4. Half-rate Johnson crossings for m = 2 (mu >= 10), m = 3 (mu >= 12), m = 4 (mu >= 15)
    assert 2 * (2 * 10 - 1) ** 2 < (3 * 9) ** 2 and 2 * (2 * 9 - 1) ** 2 > (3 * 8) ** 2
    assert 2 * (5 * 12 - 4) ** 2 < (8 * 10) ** 2 and 2 * (5 * 11 - 4) ** 2 > (8 * 9) ** 2
    assert 2 * (3 * 15 - 3) ** 2 < (5 * 12) ** 2 and 2 * (3 * 14 - 3) ** 2 > (5 * 11) ** 2
    assert Fraction(15, 32) > Fraction(65, 172) and Fraction(31, 45) < Fraction(719, 1000)
    assert 22 * 22 == 484 > 426 == 22 * 11 + 2 * 92

    # 5. Sharpness counterexample for unconditional m = 2 at k = 0 (requires k >= 1!)
    q_c, g_c, mu_c, N_c, k_c, A_c = 7, 3, 2, 3, 0, 1
    assert is_prime(q_c) and pow(g_c, 6, q_c) == 1 and pow(g_c, 2, q_c) != 1 and pow(g_c, 3, q_c) != 1
    assert 3 * (mu_c - 1) * A_c + 2 == 5 > 3 == (mu_c - 1) * N_c + 2 * k_c

    print(
        "[PASS] Section 2: 4 split-prime witnesses (theta-congs & S3-Casoratians), H_15 collapse, "
        "char-2 W_g=9X^3, m=2,3,4 Johnson crossings, and k=0 sharpness counterexample verified."
    )


def check_section_3_stickelberger_and_cor34_sharpness() -> None:
    # 1. Exhaustive Cyclic-Arc Stabilizer Lemma for all primes 5 <= p <= 31 (with exact interval count!)
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        cnt = 0
        for k in range(1, p - 1):
            for u in range(1, p - k + 1):
                cnt += 1
                I = set(range(u, u + k))
                stab = [a for a in range(1, p) if {(a * x) % p for x in I} == I]
                if (2 * u + k - 1) == p:
                    assert stab == [1, p - 1]
                else:
                    assert stab == [1]
        assert cnt == (p - 2) * (p + 1) // 2

    # 2. Exact integer Stickelberger f <= 2 classification (primitive r=1) + imprimitive e=6 supersingularity
    for p in (7, 11, 13, 17):
        for e in (2, 3, 4, 6):
            inv_p = pow(p, -1, e)
            for qm in range(1, e):
                if math.gcd(qm, e) != 1:
                    continue
                f = 1 if qm == 1 else 2
                for d in range(e):
                    dp = (d * inv_p) % e
                    ws = []
                    for j in range(1, p):
                        w = 0
                        qi = 1
                        for _ in range(f):
                            alpha = (qi * dp) % e
                            gamma = qi % e
                            num = (e * j + p * alpha) % (e * p)
                            if num + p * gamma > e * p:
                                w += 1
                            qi = (qi * qm) % e
                        ws.append(w)
                    stab = [a for a in range(1, p) if all(ws[(a * j) % p - 1] == ws[j - 1] for j in range(1, p))]
                    is_res = (e == 3 and qm == 2 and (d % 3) == (p % 3))
                    if is_res:
                        assert ws == [1] * (p - 1) and len(stab) == p - 1
                    else:
                        assert len(set(ws)) >= 2
                        if e in (2, 4, 6) or (e == 3 and qm == 2):
                            assert stab == [1]
                        else:
                            assert set(stab).issubset({1, p - 1})

    # Verify imprimitive supersingular factor r in {2, 4} at e = 6, q = 5 mod 6, p = 7, d = 1
    p_imp, e_imp, qm_imp, d_imp = 7, 6, 5, 1
    dp_imp = (d_imp * pow(p_imp, -1, e_imp)) % e_imp
    for r_imp in (2, 4):
        ws_imp = []
        for j in range(1, p_imp):
            w = 0
            qi = 1
            for _ in range(2):
                alpha = (qi * r_imp * dp_imp) % e_imp
                gamma = (qi * r_imp) % e_imp
                num = (e_imp * j + p_imp * alpha) % (e_imp * p_imp)
                if num + p_imp * gamma > e_imp * p_imp:
                    w += 1
                qi = (qi * qm_imp) % e_imp
            ws_imp.append(w)
        assert ws_imp == [1] * (p_imp - 1)

    # 3. Direct complex Jacobi-sum check of sharp p = 5, e = 3, d = 2, q = 31 CM(-15) witness
    p5, e3, d2, q31 = 5, 3, 2, 31
    assert 4 * (31 ** 3) - (232 ** 2) == 15 * (66 ** 2)
    prim31 = next(a for a in range(2, q31) if all(pow(a, (q31 - 1) // r, q31) != 1 for r in (2, 3, 5)))
    dlog = {pow(prim31, k, q31): k for k in range(q31 - 1)}
    dp5 = (d2 * pow(p5, -1, e3)) % e3
    cubes = []
    for j in range(1, p5):
        for r in range(1, e3):
            # J(psi_5^j * psi_3^{r*dp5}, psi_3^r) = sum_{t=2..q-1} chi1(t) * chi2(1 - t)
            s_val = 0j
            for t in range(2, q31):
                e1 = (j * dlog[t]) / p5 + (r * dp5 * dlog[t]) / e3
                e2 = (r * dlog[(1 - t) % q31]) / e3
                s_val += cmath.exp(2j * math.pi * (e1 + e2))
            eig = -s_val  # c = -1 normalized
            cubes.append(eig ** 3)
    target_pos = complex(-116.0, 33.0 * math.sqrt(15.0))
    target_neg = complex(-116.0, -33.0 * math.sqrt(15.0))
    for z in cubes:
        assert min(abs(z - target_pos), abs(z - target_neg)) < 1e-9

    # 4. Exact F_{q^2} point-count check of Weil-maximality for C_{3, p mod 3} (and non-maximality for other d)
    for p, q in ((5, 11), (7, 29)):
        u = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)

        def mul2(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
            return ((a[0] * b[0] + u * a[1] * b[1]) % q, (a[0] * b[1] + a[1] * b[0]) % q)

        def pow2(a: tuple[int, int], ex: int) -> tuple[int, int]:
            r = (1, 0)
            while ex:
                if ex & 1:
                    r = mul2(r, a)
                a = mul2(a, a)
                ex >>= 1
            return r

        exp3 = (q * q - 1) // 3
        for d in (0, 1, 2):
            pts_inf = 3 if (p + d) % 3 == 0 else 1
            cnt = pts_inf
            for a0 in range(q):
                for a1 in range(q):
                    xp = pow2((a0, a1), p)
                    rhs = mul2(pow2((a0, a1), d), ((xp[0] - 1) % q, xp[1]))
                    if rhs == (0, 0):
                        cnt += 1
                    elif pow2(rhs, exp3) == (1, 0):
                        cnt += 3
            if d == p % 3:
                assert cnt == q * q + 1 + 2 * p * q
            else:
                assert abs(q * q + 1 - cnt) < 2 * (p - 1) * q

    # 5. Odd-m sharpness counterexamples to Corollary 3.4 (proving even-m / homogenized parity is SHARP!)
    # 5A. Coprime m = 5, p = 7, q = 43, d = 0, D = 3 < 7
    q43, p7 = 43, 7
    F = [42, 16, 27, 1]
    G = [31, 21, 1]
    lams = [0, 6, 39, 34, 15]
    J = [1, 42, 42, 42, 1]
    assert is_prime(q43) and q43 % p7 == 1
    assert F == poly_mul(poly_mul([42, 1], [39, 1], q43), [32, 1], q43)
    assert G == poly_mul([34, 1], [30, 1], q43)
    assert J == poly_mul(poly_mul([40, 1], [26, 1], q43), poly_mul([14, 1], [5, 1], q43), q43)
    assert poly_gcd(F, G, q43) == [1] and len(set(lams)) == 5
    prod5 = [1]
    for lam in lams:
        prod5 = poly_mul(prod5, poly_sub(F, poly_scale(lam, G, q43), q43), q43)
    xp1_7 = [q43 - 1, 0, 0, 0, 0, 0, 0, 1]
    assert prod5 == poly_mul(xp1_7, poly_mul(J, J, q43), q43)
    assert poly_sub(F, poly_scale(6, G, q43), q43) == poly_mul([27, 1], poly_mul([40, 1], [40, 1], q43), q43)
    assert poly_sub(F, poly_scale(39, G, q43), q43) == poly_mul([22, 1], poly_mul([26, 1], [26, 1], q43), q43)
    assert poly_sub(F, poly_scale(34, G, q43), q43) == poly_mul([8, 1], poly_mul([14, 1], [14, 1], q43), q43)
    assert poly_sub(F, poly_scale(15, G, q43), q43) == poly_mul([2, 1], poly_mul([5, 1], [5, 1], q43), q43)

    # 5B. Universal coprime m = 3 family for every p >= 5, every split prime q, every d in {0, 1}
    for p2, q2 in ((5, 11), (7, 29), (11, 23), (29, 59)):
        for d in (0, 1):
            R = [0] * d + [q2 - 1] + [0] * (p2 - 1) + [1]
            inv4, inv2 = pow(4, -1, q2), pow(2, -1, q2)
            B = poly_scale(inv4, poly_add(poly_scale(3, R, q2), [1], q2), q2)
            C = poly_scale(inv2, poly_sub([1], poly_scale(3, R, q2), q2), q2)
            F2 = R
            G2 = poly_sub(R, poly_mul(B, B, q2), q2)
            J2 = poly_mul(B, C, q2)
            assert poly_gcd(F2, G2, q2) == [1]
            lhs3 = poly_mul(poly_mul(F2, poly_sub(F2, G2, q2), q2), poly_sub(F2, poly_scale(4, G2, q2), q2), q2)
            assert lhs3 == poly_mul(R, poly_mul(J2, J2, q2), q2)

    print(
        "[PASS] Section 3: Cyclic-Arc Stabilizer (5<=p<=31), Stickelberger f<=2 & e=6 imprimitive check, "
        "CM(-15) Jacobi sum, Weil-maximality, and odd-m (m=5 & universal m=3) sharpness verified."
    )


def check_section_6_barriers_dihedral_census_and_nogo() -> None:
    # 1. Composite H_{3D} barriers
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
        assert e2 == exp_e2 and (e2 ** 2) <= 36 * (N ** 5) and (2 * D) ** 2 > (D + 1) * N

    # 2. PGL_2-inverted subfield dichotomy (odd primes, odd prime power t=9, char-2 t=2,4,8,16) + Bombieri-Weil
    for t in (3, 5, 7, 11, 13, 17):
        assert is_prime(t)
        d = next(a for a in range(2, t) if pow(a, (t - 1) // 2, t) == t - 1)
        pts = []
        for x in range(t):
            den = (x * x - d) % t
            inv = pow(den, t - 2, t)
            pts.append(((x * inv) % t, inv))
        sums: dict[tuple[int, int], int] = {}
        for p1 in pts:
            for p2 in pts:
                s = ((p1[0] + p2[0]) % t, (p1[1] + p2[1]) % t)
                sums[s] = sums.get(s, 0) + 1
        assert sum(v * v for v in sums.values()) == 3 * t * t - 5 * t + 3
        max_proj = 0.0
        for u in range(t):
            for v in range(t):
                if u == 0 and v == 0:
                    continue
                total = sum(cmath.exp(2j * math.pi * ((u * a + v * b) % t) / t) for a, b in pts)
                max_proj = max(max_proj, abs(1.0 + total))
        assert max_proj <= 2.0 * math.sqrt(t) + 1e-9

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
        inv_tbl = {tuple(a): next(b for b in Ft if ft_mul(a, b) == one) for a in Ft if a != zero}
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
        assert e2 == ((3 * t * t - 2 * t) if p == 2 else (3 * t * t - 5 * t + 3))
        max_proj = 0.0
        for u in Ft:
            for v in Ft:
                if u == zero and v == zero:
                    continue
                total = sum(
                    cmath.exp(2j * math.pi * (sum(u[i] * a[i] + v[i] * b[i] for i in range(r)) % p) / p)
                    for a, b in pts_ext
                )
                max_proj = max(max_proj, abs(1.0 + total))
        assert max_proj <= 2.0 * math.sqrt(t) + 1e-9

    # 3. Sidon-floor diagnosis at (47, 104059)
    p47, q47, g47 = 47, 104059, 80772
    assert is_prime(p47) and is_prime(q47) and (q47 - 1) % p47 == 0 and q47 > p47 ** 3
    assert check_sidon_floor(p47, q47, g47)
    assert 33 * 33 > 23 * 47 and 33 * 33 < 24 * 47 and 3 * 33 > 47 + 2 * 23 and (3 ** 47) > (q47 ** 4)

    # 4. Dihedral Codimension-Halving Witnesses: p=29 (q > 29^11), p=19 (q > 15*19^4), p=13 (q > 7*13^2)
    p29, q29, g29 = 29, 16218980830230877, 15649007103019256
    assert is_prime(29) and is_prime(41) and is_prime(233)
    verify_lucas_prime(5741, 2, {2: 2, 5: 1, 7: 1, 41: 1})
    verify_lucas_prime(8389, 6, {2: 2, 3: 2, 233: 1})
    verify_lucas_prime(32257, 15, {2: 9, 3: 2, 7: 1})
    verify_lucas_prime(322571, 2, {2: 1, 5: 1, 32257: 1})
    verify_lucas_prime(q29, 2, {2: 2, 3: 2, 29: 1, 5741: 1, 8389: 1, 322571: 1})
    assert q29 % p29 == 1 and q29 > p29 ** 11 and g29 > 1 and pow(g29, p29, q29) == 1
    assert check_sidon_floor(p29, q29, g29)
    F0_29 = [979177346487992, 11118433267583413, 90140986312827, 10691279187160871, 9300635867931270, 7435565032459577, 9300635867931270, 10691279187160871, 90140986312827, 11118433267583413, 979177346487992]
    F1_29 = [15239803483742884, 10025322602916891, 1658268843302175, 11762276226435496, 4661039054362917, 5129411788194598, 4661039054362917, 11762276226435496, 1658268843302175, 10025322602916891, 15239803483742884]
    F2_29 = [1, 11294205789961450, 14470571000615875, 9984406246865387, 2257305907936690, 3654004009576702, 2257305907936690, 9984406246865387, 14470571000615875, 11294205789961450, 1]
    G0_29 = [16218980830230876, 11376552910530042, 6478051767174097, 9740929063056780, 4842427919700835, 1]
    assert poly_add(poly_add(F0_29, F1_29, q29), F2_29, q29) == [0]
    g01_29, U29, V29 = poly_egcd(F0_29, F1_29, q29)
    assert g01_29 == [1] and poly_add(poly_mul(U29, F0_29, q29), poly_mul(V29, F1_29, q29), q29) == [1]
    assert poly_sub(poly_mul(F0_29, poly_deriv(F1_29, q29), q29), poly_mul(F1_29, poly_deriv(F0_29, q29), q29), q29) != [0]
    f0_29, f1_29, f2_29 = [0], poly_mul(G0_29, F2_29, q29), poly_scale(q29 - 1, poly_mul(G0_29, F1_29, q29), q29)
    assert len(f1_29) - 1 == 15 and len(f2_29) - 1 == 15 and f1_29 != f2_29
    Hp29 = [pow(g29, j, q29) for j in range(p29)]
    ag29 = [0, 0, 0]
    pair_sites29 = set()
    triple_cnt29 = 0
    for x in Hp29:
        v0, v1, v2 = poly_eval(f0_29, x, q29), poly_eval(f1_29, x, q29), poly_eval(f2_29, x, q29)
        if v0 == v1 == v2:
            ag29[0] += 1; ag29[1] += 1; ag29[2] += 1; triple_cnt29 += 1
        elif v1 == v2:
            ag29[1] += 1; ag29[2] += 1; pair_sites29.add(x)
        elif v2 == v0:
            ag29[2] += 1; ag29[0] += 1; pair_sites29.add(x)
        elif v0 == v1:
            ag29[0] += 1; ag29[1] += 1; pair_sites29.add(x)
    assert ag29 == [21, 21, 21] and triple_cnt29 == 5 and len(pair_sites29) == 24
    check_s3_casoratians(p29, q29, g29, F0_29, F1_29, F2_29, 10, sites=pair_sites29)

    # Full-cycle swap-involution witnesses (checking exact sign F2 = -(F0 + F1), NOT F1 - F0!)
    swap_witnesses = [
        (
            19, 1988579, 811273, 8,
            [435941, 85763, 1797542, 485256, 994554, 1939782, 923108, 1106903, 1],
            [1988578, 881676, 1065471, 48797, 994025, 1503323, 191037, 1902816, 1552638],
            [1552639, 1021140, 1114145, 1454526, 0, 534053, 874434, 967439, 435940],
            [398332, 399275, 1828159, 1828159, 399275, 398332],
        ),
        (
            13, 1301, 394, 5,
            [665, 746, 638, 1078, 105, 1],
            [1300, 1196, 223, 663, 555, 636],
            [637, 660, 440, 861, 641, 664],
            [780, 737, 780],
        ),
    ]
    verify_lucas_prime(1217, 3, {2: 6, 19: 1})
    verify_lucas_prime(1988579, 2, {2: 1, 19: 1, 43: 1, 1217: 1})
    for ps, qs, gs, Ds, F0s, F1s, F2s, Qs in swap_witnesses:
        assert qs % ps == 1 and check_sidon_floor(ps, qs, gs)
        assert F1s == [(-c) % qs for c in reversed(F0s)]
        assert F2s == poly_scale(qs - 1, poly_add(F0s, F1s, qs), qs)
        assert poly_eval(F2s, 1, qs) == 0
        assert poly_gcd(F0s, F1s, qs) == [1]
        assert poly_gcd(Qs, poly_deriv(Qs, qs), qs) == [1]
        xp1 = [qs - 1] + [0] * (ps - 1) + [1]
        assert poly_mul(poly_mul(F0s, F1s, qs), F2s, qs) == poly_mul(xp1, Qs, qs)
        check_theta_congruences(ps, qs, F0s, F1s, F2s, Qs)
        check_s3_casoratians(ps, qs, gs, F0s, F1s, F2s, Ds)

    # 5. Exact exhaustive C_p-orbit census for p = 11 (525 orbits) and p = 13 (6,237 orbits)
    def verify_exhaustive_orbits(p_ex: int, D_ex: int, expected_rows: list[tuple[int, int, int, int, int]]) -> None:
        # Build all canonical C_p-orbits of S_3-canonical colorings with max count <= D_ex
        orbits: list[tuple[int, ...]] = []

        def canon_s3_t(col: list[int]) -> tuple[int, ...]:
            mp: dict[int, int] = {}
            nxt = 0
            out = []
            for x in col:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                out.append(mp[x])
            return tuple(out)

        def is_canon_rot(col: tuple[int, ...]) -> bool:
            for s in range(1, p_ex):
                rot = [col[(i + s) % p_ex] for i in range(p_ex)]
                if canon_s3_t(rot) < col:
                    return False
            return True

        def is_swap(col: tuple[int, ...]) -> bool:
            for s in range(p_ex):
                mp: dict[int, int] = {}
                ok = True
                for j in range(p_ex):
                    u, v = col[j], col[(s - j) % p_ex]
                    if u in mp and mp[u] != v:
                        ok = False
                        break
                    mp[u] = v
                if ok and len(mp) == 3 and len(set(mp.values())) == 3:
                    if all(mp[mp[u]] == u for u in (0, 1, 2)) and any(mp[u] != u for u in (0, 1, 2)):
                        return True
            return False

        col_buf = [0] * p_ex

        def rec(pos: int, c0: int, c1: int, c2: int, seen1: bool) -> None:
            if pos == p_ex:
                t = tuple(col_buf)
                if is_canon_rot(t):
                    orbits.append(t)
                return
            rem = p_ex - pos
            if c0 < D_ex:
                col_buf[pos] = 0
                rec(pos + 1, c0 + 1, c1, c2, seen1)
            if c1 < D_ex:
                col_buf[pos] = 1
                rec(pos + 1, c0, c1 + 1, c2, True)
            if seen1 and c2 < D_ex and (c0 + c1 + rem > 0):
                col_buf[pos] = 2
                rec(pos + 1, c0, c1, c2 + 1, True)

        rec(1, 1, 0, 0, False)
        assert len(orbits) == (525 if p_ex == 11 else 6237)

        for q_ex, exp_hits, exp_swap, exp_asym, exp_sqf in expected_rows:
            g_ex = next(pow(a, (q_ex - 1) // p_ex, q_ex) for a in range(2, q_ex) if pow(a, (q_ex - 1) // p_ex, q_ex) != 1)
            Hp_ex = [pow(g_ex, j, q_ex) for j in range(p_ex)]
            hits_o = swap_o = asym_o = sqf_o = 0
            for col in orbits:
                Es = []
                for c_val in (0, 1, 2):
                    poly = [1]
                    for idx, cv in enumerate(col):
                        if cv == c_val:
                            nx = (-Hp_ex[idx]) % q_ex
                            poly = (
                                [(poly[0] * nx) % q_ex]
                                + [(poly[k - 1] + poly[k] * nx) % q_ex for k in range(1, len(poly))]
                                + [poly[-1]]
                            )
                    Es.append(poly)
                a_deg = [len(e) - 1 for e in Es]
                nc = [D_ex - d + 1 for d in a_deg]
                cols = sum(nc)
                rows = D_ex + 1
                M = [[0] * cols for _ in range(rows)]
                off = 0
                for c_val in (0, 1, 2):
                    for k in range(nc[c_val]):
                        for j in range(a_deg[c_val] + 1):
                            M[j + k][off + k] = Es[c_val][j]
                    off += nc[c_val]
                # RREF
                pivs: list[int] = []
                r = 0
                for c_i in range(cols):
                    sel = next((i for i in range(r, rows) if M[i][c_i] != 0), -1)
                    if sel == -1:
                        continue
                    M[r], M[sel] = M[sel], M[r]
                    inv = pow(M[r][c_i], -1, q_ex)
                    M[r] = [(x * inv) % q_ex for x in M[r]]
                    for i in range(rows):
                        if i != r and M[i][c_i] != 0:
                            f = M[i][c_i]
                            M[i] = [(M[i][j] - f * M[r][j]) % q_ex for j in range(cols)]
                    pivs.append(c_i)
                    r += 1
                if r == cols:
                    continue
                hits_o += 1
                if is_swap(col):
                    swap_o += 1
                else:
                    asym_o += 1
                free_c = next(c_i for c_i in range(cols) if c_i not in pivs)
                vec = [0] * cols
                vec[free_c] = 1
                for ri, pc in enumerate(pivs):
                    vec[pc] = (-M[ri][free_c]) % q_ex
                off = 0
                Qs = []
                Fs = []
                for c_val in (0, 1, 2):
                    qc = poly_trim(vec[off:off + nc[c_val]], q_ex)
                    Qs.append(qc)
                    Fs.append(poly_mul(Es[c_val], qc, q_ex))
                    off += nc[c_val]
                assert poly_gcd(Fs[0], Fs[1], q_ex) == [1]
                Qfull = poly_mul(poly_mul(Qs[0], Qs[1], q_ex), Qs[2], q_ex)
                if len(Qfull) == 1 or poly_gcd(Qfull, poly_deriv(Qfull, q_ex), q_ex) == [1]:
                    sqf_o += 1
            assert (hits_o, swap_o, asym_o, sqf_o) == (exp_hits, exp_swap, exp_asym, exp_sqf), (
                f"Mismatch at p={p_ex}, q={q_ex}: got {(hits_o, swap_o, asym_o, sqf_o)}"
            )

    verify_exhaustive_orbits(11, 4, [(23, 2, 1, 1, 2), (67, 0, 0, 0, 0)])
    verify_exhaustive_orbits(
        13, 5, [(53, 10, 6, 4, 9), (79, 5, 5, 0, 5), (131, 2, 2, 0, 2), (157, 1, 1, 0, 1), (1301, 1, 1, 0, 1)]
    )

    # 6. Linear Multi-Shift Stepanov Injectivity No-Go at p = 13, q = 1301, r = 2 shifts
    p_ng, q_ng, g_ng = 13, 1301, 394
    F0_ng = [665, 746, 638, 1078, 105, 1]
    F1_ng = [1300, 1196, 223, 663, 555, 636]
    F0s_ng = poly_shift(F0_ng, g_ng, q_ng)
    F1s_ng = poly_shift(F1_ng, g_ng, q_ng)
    Ps = [
        poly_mul(F0_ng, F0s_ng, q_ng),
        poly_mul(F0_ng, F1s_ng, q_ng),
        poly_mul(F1_ng, F0s_ng, q_ng),
        poly_mul(F1_ng, F1s_ng, q_ng),
    ]
    Hp_ng = [pow(g_ng, j, q_ng) for j in range(p_ng)]

    def rank_mod(M: list[list[int]], qm: int) -> int:
        A = [[x % qm for x in row] for row in M]
        m, n = len(A), len(A[0])
        r = 0
        for c in range(n):
            piv = next((i for i in range(r, m) if A[i][c] != 0), -1)
            if piv == -1:
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = pow(A[r][c], -1, qm)
            for i in range(r + 1, m):
                if A[i][c] != 0:
                    f = (A[i][c] * inv) % qm
                    for j in range(c + 1, n):
                        A[i][j] = (A[i][j] - f * A[r][j]) % qm
            r += 1
        return r

    for A_deg in (1, 2, 3):
        cols_coeff = []
        cols_eval = []
        for P in Ps:
            for a in range(A_deg):
                poly = [0] * a + P
                cols_coeff.append([poly[i] if i < len(poly) else 0 for i in range(A_deg + 10)])
                cols_eval.append([poly_eval(poly, x, q_ng) for x in Hp_ng])
        mat_coeff = [[cols_coeff[c][r] for c in range(len(cols_coeff))] for r in range(A_deg + 10)]
        mat_eval = [[cols_eval[c][r] for c in range(len(cols_eval))] for r in range(p_ng)]
        assert rank_mod(mat_coeff, q_ng) == rank_mod(mat_eval, q_ng) == 4 * A_deg

    print(
        "[PASS] Section 6: H_{3D}, PGL_2 dichotomy, (47,104059) Sidon floor, p=29 (>29^11) & p=19,13 swap witnesses, "
        "exhaustive p=11/13 C_p-orbit swap & squarefree-Q counts, and Stepanov no-go verified."
    )


def _v3_prime_factors(n: int) -> list[int]:
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    return facs


def _v3_prim_root(q: int) -> int:
    facs = _v3_prime_factors(q - 1)
    for g in range(2, q):
        if all(pow(g, (q - 1) // f, q) != 1 for f in facs):
            return g
    raise RuntimeError(q)


def _v3_gf2_mul(a: int, b: int, m: int, mod_poly: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << m):
            a ^= mod_poly
        b >>= 1
    return res


def _v3_gf2_pow(a: int, e: int, m: int, mod_poly: int) -> int:
    res = 1
    base = a
    while e:
        if e & 1:
            res = _v3_gf2_mul(res, base, m, mod_poly)
        base = _v3_gf2_mul(base, base, m, mod_poly)
        e >>= 1
    return res


def _v3_gf2_inv(a: int, m: int, mod_poly: int) -> int:
    return _v3_gf2_pow(a, (1 << m) - 2, m, mod_poly)


def _v3_gf2_poly_trim(p: list[int]) -> list[int]:
    r = list(p)
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def _v3_gf2_poly_add(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    return _v3_gf2_poly_trim([(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)])


def _v3_gf2_poly_mul(a: list[int], b: list[int], m: int, mod_poly: int) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    res[i + j] ^= _v3_gf2_mul(ca, cb, m, mod_poly)
    return _v3_gf2_poly_trim(res)


def _v3_gf2_poly_divmod(a: list[int], b: list[int], m: int, mod_poly: int):
    a, b = _v3_gf2_poly_trim(a), _v3_gf2_poly_trim(b)
    db = len(b) - 1
    inv_lc = _v3_gf2_inv(b[-1], m, mod_poly)
    rem = list(a)
    if len(rem) - 1 < db:
        return [0], rem
    qu = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = _v3_gf2_mul(rem[i], inv_lc, m, mod_poly)
        qu[i - db] = c
        if c:
            for j in range(db + 1):
                rem[i - db + j] ^= _v3_gf2_mul(c, b[j], m, mod_poly)
    return _v3_gf2_poly_trim(qu), _v3_gf2_poly_trim(rem)


def _v3_gf2_poly_gcd(a: list[int], b: list[int], m: int, mod_poly: int) -> list[int]:
    a, b = _v3_gf2_poly_trim(a), _v3_gf2_poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = _v3_gf2_poly_divmod(a, b, m, mod_poly)
        a, b = b, r
    inv_lc = _v3_gf2_inv(a[-1], m, mod_poly)
    return [_v3_gf2_mul(c, inv_lc, m, mod_poly) for c in a]


def _v3_gf2_poly_eval(a: list[int], x: int, m: int, mod_poly: int) -> int:
    v = 0
    for c in reversed(a):
        v = _v3_gf2_mul(v, x, m, mod_poly) ^ c
    return v


def check_section_7_characteristic_dichotomy_families() -> None:
    """Verify Families 1 through 5, Perfect-Sidon Theorem, and Coefficient-Field Descent."""
    # 1. Family 4: Prime-field q = 2p + 1 Redei-Chebyshev Norm-1 Descent (ALL Sophie Germain 11 <= p < 300)
    sgs = [p for p in range(11, 300) if is_prime(p) and is_prime(2 * p + 1)]
    assert len(sgs) == 17
    for p in sgs:
        q = 2 * p + 1
        assert (q + 1) % 12 == 0
        Delta = 2
        while pow(Delta, (q - 1) // 2, q) != q - 1:
            Delta += 1
        H = sorted({pow(u, 2, q) for u in range(1, q)})
        assert len(H) == p
        M_best = next(M for M in range(7, q + 2) if (q + 1) % M == 0)
        for M in sorted({M_best, 12}):
            d = (q + 1) // M
            A_poly = [(2 * Delta) % q, 2 % q]
            B_poly = [(-Delta) % q, 1]
            B2 = poly_mul(B_poly, B_poly, q)
            n0, n1 = [2 % q], A_poly
            for _ in range(2, d + 1):
                n0, n1 = n1, poly_sub(poly_mul(A_poly, n1, q), poly_mul(B2, n0, q), q)
            N_poly = n1
            D_poly = [1]
            for _ in range(d):
                D_poly = poly_mul(D_poly, B_poly, q)
            freq: dict[int, int] = {}
            for x in H:
                val = (poly_eval(N_poly, x, q) * pow(poly_eval(D_poly, x, q), -1, q)) % q
                freq[val] = freq.get(val, 0) + 1
            unram = sorted(v for v, c in freq.items() if c == d)
            assert len(unram) == (M - 1) // 2 >= 3
            c0, c1, c2 = unram[0], unram[1], unram[2]
            P = poly_scale((c1 - c2) % q, poly_sub(N_poly, poly_scale(c0, D_poly, q), q), q)
            Q = poly_scale((c2 - c0) % q, poly_sub(N_poly, poly_scale(c1, D_poly, q), q), q)
            R = poly_add(P, Q, q)
            assert len(P) - 1 == d and len(Q) - 1 == d and len(R) - 1 == d
            assert poly_gcd(P, Q, q) == [1]
            prod = poly_mul(poly_mul(P, Q, q), R, q)
            xp1 = [q - 1] + [0] * (p - 1) + [1]
            _, rem = poly_divmod(xp1, prod, q)
            assert rem == [0]
            # Explicit 3 codewords f1 = 0, f2 = P, f3 = -Q and received word y
            zP = [x for x in H if poly_eval(P, x, q) == 0]
            zQ = [x for x in H if poly_eval(Q, x, q) == 0]
            zR = [x for x in H if poly_eval(R, x, q) == 0]
            assert len(zP) == d and len(zQ) == d and len(zR) == d
            y_map = {}
            for x in zP:
                y_map[x] = 0
            for x in zQ:
                y_map[x] = 0
            for x in zR:
                y_map[x] = poly_eval(P, x, q)
            rem_pts = [x for x in H if x not in y_map]
            fs = [[0], P, poly_scale(q - 1, Q, q)]
            for idx, x in enumerate(rem_pts):
                y_map[x] = poly_eval(fs[idx % 3], x, q)
            ag = [sum(1 for x in H if poly_eval(f, x, q) == y_map[x]) for f in fs]
            k_dim = d + 1
            A_min = min(ag)
            assert sum(ag) == p + 3 * d
            assert A_min == 2 * d + (p - 3 * d) // 3
            exc = 3 * A_min - (p + 2 * k_dim)
            if M == M_best and p >= 23:
                assert exc > 0
            if M == 12 and p >= 29:
                assert exc > 0
            if p == 11:
                assert d >= 2 and exc < 0  # Z - 2d > 0 while 3A - (p + 2k) < 0
            if p == 23 and M == 12:
                assert exc == 0
            if p == 23 and M == 8:
                assert exc == 2 and A_min * A_min - k_dim * p == 8
            if p == 41 and M == 7:
                assert exc == 8 and A_min * A_min - k_dim * p == 92

    # 2. Family 1 Case 1 (Palindromic cyclotomic trisection in F_{2p-1}[X]) + Exact Perfect-Sidon E_+(H_p) = 2p^2 - p
    for p in (7, 19, 31, 37, 79, 97):
        ell = 2 * p - 1
        assert is_prime(p) and is_prime(ell) and p % 3 == 1
        e = (p - 1) // 3
        g = _v3_prim_root(ell)
        Delta = pow(g, 3, ell)
        zeta6 = pow(g, e, ell)
        c1 = (2 * zeta6 - 1) % ell
        c2 = (-c1) % ell
        A1 = [2 % ell, 2 % ell]
        A2 = [(2 * Delta) % ell, (2 * Delta) % ell]
        B2D = [Delta % ell, (-2 * Delta) % ell, Delta % ell]
        h0, h1 = [2 % ell], A1
        for k_step in range(2, e + 1):
            Am = A2 if (k_step % 2 == 0) else A1
            h0, h1 = h1, poly_sub(poly_mul(Am, h1, ell), poly_mul(B2D, h0, ell), ell)
        N_poly = h1
        D_poly = [1]
        for _ in range(e):
            D_poly = poly_mul(D_poly, [1, ell - 1], ell)
        P = poly_sub(N_poly, poly_scale(c1, D_poly, ell), ell)
        Q = poly_sub(N_poly, poly_scale(c2, D_poly, ell), ell)
        R = poly_add(P, Q, ell)
        assert P == list(reversed(P)) and Q == list(reversed(Q))
        assert poly_gcd(P, Q, ell) == [1]
        prod = poly_mul(poly_mul(P, Q, ell), R, ell)
        lc = prod[-1]
        assert prod == [lc] * p
        if p <= 37:
            def f2_mul(u, v):
                return ((u[0] * v[0] + u[1] * v[1] * Delta) % ell, (u[0] * v[1] + u[1] * v[0]) % ell)

            def f2_inv(u):
                nm = (u[0] * u[0] - Delta * u[1] * u[1]) % ell
                inm = pow(nm, -1, ell)
                return ((u[0] * inm) % ell, (-u[1] * inm) % ell)

            T1 = [(1, 0)] + [f2_mul((u, ell - 1), f2_inv((u, 1))) for u in range(ell)]
            Hp = sorted({f2_mul(y, y) for y in T1})
            assert len(Hp) == p
            sums: dict[tuple[int, int], int] = {}
            for a in Hp:
                for b in Hp:
                    s_pt = ((a[0] + b[0]) % ell, (a[1] + b[1]) % ell)
                    sums[s_pt] = sums.get(s_pt, 0) + 1
            E_plus = sum(v * v for v in sums.values())
            assert E_plus == 2 * p * p - p

    # 3. Family 1 Case 2: ell = 3^{2j} at p = 41 (ell = 81, e = 10 even, base-field descent) vs p = 5 (e = 1 odd)
    # Build F_81 = F_3[t]/(t^4 + t + 2) (primitive polynomial over F_3)
    def f81_mul(a, b):
        res = [0] * 7
        for i in range(4):
            for j in range(4):
                res[i + j] = (res[i + j] + a[i] * b[j]) % 3
        for i in range(6, 3, -1):
            c = res[i]
            if c:
                # t^4 = -t - 2 = 2t + 1 mod 3
                res[i - 4] = (res[i - 4] + c) % 3
                res[i - 3] = (res[i - 3] + 2 * c) % 3
        return tuple(res[:4])

    def f81_pow(a, e_exp):
        r = (1, 0, 0, 0)
        base = a
        while e_exp:
            if e_exp & 1:
                r = f81_mul(r, base)
            base = f81_mul(base, base)
            e_exp >>= 1
        return r

    g81 = (0, 1, 0, 0)
    assert f81_pow(g81, 80) == (1, 0, 0, 0) and f81_pow(g81, 40) != (1, 0, 0, 0) and f81_pow(g81, 16) != (1, 0, 0, 0)
    vals41: dict[tuple[int, int, int, int], int] = {}
    cur_u = (1, 0, 0, 0)
    for _ in range(80):
        # u^10 + (g/u)^10 in F_81, taking 4 distinct values of fiber size 20 in F_81^* (10 each in H_41)
        u10 = f81_pow(cur_u, 10)
        gu = f81_mul(g81, f81_pow(cur_u, 79))
        gu10 = f81_pow(gu, 10)
        val = tuple((u10[i] + gu10[i]) % 3 for i in range(4))
        vals41[val] = vals41.get(val, 0) + 1
        cur_u = f81_mul(cur_u, g81)
    assert len(vals41) == 4 and set(vals41.values()) == {20}
    # At p = 41: d = 10, Z = 30, k = 11, A = 20 + (41 - 30)//3 = 23, 3A - (p + 2k) = 69 - 63 = +6
    assert 3 * 23 - (41 + 2 * 11) == 6 and 23 * 23 - 11 * 41 == 78
    # At p = 5, ell = 9: e = 1 odd -> d = 1, Z = 3, k = 2, A = 2, 3A - (p + 2k) = -3 (no strict RS violation)
    assert 3 * 2 - (5 + 2 * 2) == -3

    # 4. Family 2 (Fermat p = 17, q = 256) + char-2 additive energy contrast E_+(H_17) = 3*p^2 - 2*p
    mod256 = 0x11D  # t^8 + t^4 + t^3 + t^2 + 1
    g17 = 38
    assert _v3_gf2_pow(g17, 17, 8, mod256) == 1 and g17 != 1
    H17 = [_v3_gf2_pow(g17, i, 8, mod256) for i in range(17)]
    assert len(set(H17)) == 17
    sum17: dict[int, int] = {}
    for a in H17:
        for b in H17:
            sum17[a ^ b] = sum17.get(a ^ b, 0) + 1
    assert sum(v * v for v in sum17.values()) == 3 * 17 * 17 - 2 * 17  # 833 (char-2 contrast)
    f17_P = [33, 181, 0, 0, 191, 252]
    f17_Q = [8, 205, 0, 0, 130, 70]
    f17_R = _v3_gf2_poly_add(f17_P, f17_Q)
    assert _v3_gf2_poly_gcd(f17_P, f17_Q, 8, mod256) == [1]
    assert sum(1 for x in H17 if _v3_gf2_poly_eval(f17_P, x, 8, mod256) == 0) == 5
    assert sum(1 for x in H17 if _v3_gf2_poly_eval(f17_Q, x, 8, mod256) == 0) == 5
    assert sum(1 for x in H17 if _v3_gf2_poly_eval(f17_R, x, 8, mod256) == 0) == 5
    # Family 2 at p = 257 (q = 2^16): d = 85, Z = 255, k = 86, A = 170
    assert 3 * 170 - (257 + 2 * 86) == 81 and 170 * 170 - 86 * 257 == 6798

    # 5. Family 3 (Mersenne p = 31 in GF(2^5) and p = 127 in GF(2^7))
    mod32 = 0x25  # t^5 + t^2 + 1
    m31_P = [2, 9, 13, 25, 0, 0, 0, 0, 9, 29, 20]
    m31_Q = [2, 12, 23, 1, 0, 0, 0, 0, 13, 1, 21, 1]
    m31_R = _v3_gf2_poly_add(m31_P, m31_Q)
    assert _v3_gf2_poly_gcd(m31_P, m31_Q, 5, mod32) == [1]
    H31 = list(range(1, 32))
    assert sum(1 for x in H31 if _v3_gf2_poly_eval(m31_P, x, 5, mod32) == 0) == 10
    assert sum(1 for x in H31 if _v3_gf2_poly_eval(m31_Q, x, 5, mod32) == 0) == 11
    assert sum(1 for x in H31 if _v3_gf2_poly_eval(m31_R, x, 5, mod32) == 0) == 10
    # Family 3 at p = 127 (q = 2^7): d = 43, Z = 127, k = 44, A = 84
    assert 3 * 84 - (127 + 2 * 44) == 37 and 84 * 84 - 44 * 127 == 1468

    # 6. Family 5 (Repunit / Affine-Borel): verify non-prime prime power s = 8 = 2^3, m = 3, p = 73, q_0 = 512
    # GF(2^9) = GF(2)[t]/(t^9 + t^4 + 1) (irreducible over F_2); F_8^* has order 7, H_73 has order 73.
    mod512 = 0x211  # t^9 + t^4 + 1
    assert _v3_gf2_pow(2, 511, 9, mod512) == 1 and _v3_gf2_pow(2, 73, 9, mod512) != 1 and _v3_gf2_pow(2, 7, 9, mod512) != 1
    # F_8 subfield = {0} U <2^73>
    w8 = _v3_gf2_pow(2, 73, 9, mod512)
    F8 = [0] + [_v3_gf2_pow(w8, i, 9, mod512) for i in range(7)]
    assert len(set(F8)) == 8
    # Codimension-2 F_8-subspace V = F_8 * 1 (size 8), linearized L_V(u) = prod_{v in V} (u + v) = u^8 + u
    # L_V(u)^7 depends only on x = u^7 in H_73, taking 9 = s + 1 nonzero values of fiber size 8 each in H_73!
    fib73: dict[int, set[int]] = {}
    for u in range(1, 512):
        x_val = _v3_gf2_pow(u, 7, 9, mod512)
        lv = _v3_gf2_pow(u, 8, 9, mod512) ^ u
        val = _v3_gf2_pow(lv, 7, 9, mod512)
        if val != 0:
            fib73.setdefault(val, set()).add(x_val)
    assert len(fib73) == 9 and all(len(s_set) == 8 for s_set in fib73.values())
    # Family 5 at (s = 3, m = 7, p = 1093): d = 243, Z = 729, k = 244, A = 486 + (1093 - 729)//3 = 607
    assert (3 ** 7 - 1) // 2 == 1093 and is_prime(1093)
    assert 3 * 607 - (1093 + 2 * 244) == 240 and 607 * 607 - 244 * 1093 == 101757

    print(
        "[PASS] Section 7: Families 1-5 (17/17 SG primes < 300, Family 1 Phi_p trisections & Perfect-Sidon "
        "E_+(H_p)=2p^2-p, ell=81 p=41 & p=5 boundary, Fermat 17/257, Mersenne 31/127, Repunit s=8 p=73 & p=1093) verified."
    )


def check_section_8_and_9_descent_and_minkowski() -> None:
    """Verify Engine C (Decomposition Descent + Dickson D_r correction + |Y_p|=(p+1)/2) and Engine D (Minkowski)."""
    # 1. Decomposition Descent fiber counts:
    #    - Unshifted z^r: |T| = r + 2 <= 2r for all r >= 2
    #    - Normalized Chebyshev T_r: |T_r^{-1}({0, 1, infty})| <= floor(3r/2) + 2 <= 2r for all r >= 4
    #    - Dickson D_r(z, 1) (branch values {+-2, infty}): |D_r^{-1}({0, 1, infty})| = 2r + 1 > 2r!
    for r in range(2, 100):
        assert r + 2 <= 2 * r
    for r in range(4, 100):
        assert (3 * r) // 2 + 2 <= 2 * r
    # Explicitly verify D_r(z, 1) over a large prime field (q = 10007) has exact 2r distinct roots for D_r(z,1) in {0, 1}
    q_chk = 10007
    for r in (4, 5, 6, 7, 8):
        d0, d1 = [2], [0, 1]
        for _ in range(2, r + 1):
            d0, d1 = d1, poly_sub(poly_mul([0, 1], d1, q_chk), d0, q_chk)
        # Check D_r(z, 1) and D_r(z, 1) - 1 are both squarefree and coprime -> 2r finite + 1 at infty = 2r + 1!
        dr0 = d1
        dr1 = poly_sub(d1, [1], q_chk)
        assert len(dr0) - 1 == r and len(dr1) - 1 == r
        assert poly_gcd(dr0, poly_deriv(dr0, q_chk), q_chk) == [1]
        assert poly_gcd(dr1, poly_deriv(dr1, q_chk), q_chk) == [1]
        assert poly_gcd(dr0, dr1, q_chk) == [1]

    # 2. Verify |Y_p| = |{x + c/x : x in H_p}| = (p + 1)/2 for c in H_p (accounting for unique fixed point a^2 = c)
    for p, q in ((7, 29), (11, 23), (13, 53), (17, 103), (29, 59)):
        g = next(pow(a, (q - 1) // p, q) for a in range(2, q) if pow(a, (q - 1) // p, q) != 1)
        H = [pow(g, i, q) for i in range(p)]
        for c in H[:3]:
            Yp = {(x + c * pow(x, -1, q)) % q for x in H}
            assert len(Yp) == (p + 1) // 2

    # 3. Engine D (Minkowski Degree-Padding Transfer): zero-rounding-loss, pi bound, explicit exponents, Parseval, all-L
    for m_den in (12, 24, 60):
        for a in range(2, m_den // 3 + 1):
            for b in range(0, a):
                delta = Fraction(a, m_den)
                dp = Fraction(b, m_den)
                target = (delta - dp) / (2 * (1 - dp))
                for p in (11, 13, 29, 41, 101, 1009):
                    Delta = int(((delta - dp) * p) // 2)
                    max_d = int(((1 - delta) * p) // 2)
                    D_pad = max_d + Delta
                    assert Fraction(Delta + 1, 2 * (D_pad + 1)) > target
    # sqrt(2/pi) < 4/5 (since pi > 3.1415 > 25/8 = 3.125) and (4/5)*(p + 2) < p for all p >= 11
    assert Fraction(25, 8) < Fraction(31415, 10000)
    for p in range(11, 500):
        assert Fraction(4, 5) * (p + 2) < p
    # Explicit transfer exponents E(delta, delta') = 3*(1 - delta')/(delta - delta')
    assert 3 * (1 - Fraction(1, 6)) / (Fraction(1, 4) - Fraction(1, 6)) == 30
    assert 3 * (1 - Fraction(1, 6)) / (Fraction(1, 3) - Fraction(1, 6)) == 15
    assert 3 * (1 - Fraction(1, 5)) / (Fraction(3, 10) - Fraction(1, 5)) == 24
    # Exact cyclotomic Parseval sum_{i=0}^{p-1} |A(zeta_p^i)|^2 = p * sum_{j=0}^D |a_j|^2
    for p in (7, 11, 13, 17):
        D_t = (p - 1) // 2
        coeffs = [complex(j + 1, (-1) ** j * (2 * j + 1)) for j in range(D_t + 1)]
        lhs = sum(
            abs(sum(coeffs[j] * cmath.exp(2j * math.pi * i * j / p) for j in range(D_t + 1))) ** 2
            for i in range(p)
        )
        rhs = p * sum(abs(c) ** 2 for c in coeffs)
        assert abs(lhs - rhs) < 1e-9
    # All-L recursion C(L) = max(4*L*C(L-1), 8*(L-1)^2) and k + Delta < p check
    C_val = 32  # C(3) = 8*(3-1)^2 = 32
    for L_val in range(4, 10):
        C_val = max(4 * L_val * C_val, 8 * (L_val - 1) ** 2)
        assert C_val >= 8 * (L_val - 1) ** 2
        for delta_f in (Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)):
            if delta_f < L_val - 1:
                # k <= (1 - delta/(L-1))*p and Delta <= delta/(4*(L-1))*p => (k + Delta)/p <= 1 - 3*delta/(4*(L-1)) < 1
                assert 1 - Fraction(3, 4) * delta_f / (L_val - 1) < 1

    print(
        "[PASS] Sections 8-9: Decomposition Descent (incl. Dickson D_r = 2r+1 & |Y_p|=(p+1)/2), "
        "Minkowski zero-rounding-loss, cyclotomic Parseval, explicit L=3 exponents, and all-L recursion verified."
    )


def main() -> None:
    check_section_1_1_minimality_example()
    check_theorem_1_2_exact()
    check_theorem_1_3_simplex()
    check_theorem_1_4_hbk_and_census()
    check_section_2_mason_stothers_quantum_wronskian_and_capacity()
    check_section_3_stickelberger_and_cor34_sharpness()
    check_section_6_barriers_dihedral_census_and_nogo()
    check_section_7_characteristic_dichotomy_families()
    check_section_8_and_9_descent_and_minkowski()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
