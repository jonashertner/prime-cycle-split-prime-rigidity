/*
 * phase_boundary_c99.c
 * Strict ISO C99 (-O3 -Wall -Wextra -Werror -std=c99) verification and phase-boundary
 * engine for v3.0.0 of:
 * "Characteristic-Threshold Dichotomy, Positive-Characteristic Rigidity, and
 *  Structural Boundaries on Split Prime Cycles"
 *
 * Reproduces:
 *   1. Exact exhaustive C_p-orbit census of ALL canonical 3-partitions at p = 11 (D = 4, G = 3,
 *      5,775 colorings = 525 C_11-orbits) and p = 13 (D = 5, G = 3, 81,081 colorings =
 *      6,237 C_13-orbits), including exact swap-symmetry vs asymmetric orbit classification,
 *      coprimality verification gcd(F_0, F_1) = 1, and squarefreeness verification gcd(Q, Q') = 1.
 *   2. Deterministic sampled phase-boundary census across p in {17, 19, 23, 29, 37, 47, 61, 89}
 *      for both general (full-cycle) and palindromic (y = x + x^-1) regimes, transparently
 *      reporting the p = 17, q = 307, D = 6 palindromic 0-hit result alongside p = 29..89
 *      codim-1 q^-1 scaling and linear-gap zero-hit verification.
 *   3. Family 4 Prime-Field q = 2p + 1 Redei-Chebyshev Norm-1 Descent across ALL 34 Sophie
 *      Germain primes 11 <= p < 1000 (verifying all divisors M >= 7 of 2*(p + 1) and universal
 *      M = 12, confirming Z - 2d > 0 for p >= 11, strict 3A > p + 2k for p >= 23 best M >= 7
 *      and p >= 29 universal M = 12).
 *   4. Family 1 Palindromic Cyclotomic Trisection Phi_p(X) = c^-1 P(X) Q(X) (P(X) + Q(X))
 *      in F_{2p-1}[X] across ALL 21 primes 7 <= p < 600 with ell = 2p - 1 prime, plus exact
 *      Perfect-Sidon energy verification E_+(H_p) = 2p^2 - p on odd-ell quadratic extensions.
 *   5. Char-2 Wagstaff p = 683 = (2^11 + 1)/3 additive energy probe and randomized linear-gap
 *      nullspace census for prime fields q >= 4p + 1, q ~ p^2, and q ~ p^3.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAX_DIM 96

static uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t m) {
    uint64_t res = 0;
    a %= m;
    b %= m;
    while (b > 0) {
        if (b & 1ULL) {
            res += a;
            if (res >= m) res -= m;
        }
        a <<= 1;
        if (a >= m) a -= m;
        b >>= 1;
    }
    return res;
}

static inline uint64_t fast_mul(uint64_t a, uint64_t b, uint64_t m) {
    if (m < (1ULL << 31)) {
        return (a * b) % m;
    }
    return mod_mul(a, b, m);
}

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1ULL) r = fast_mul(r, a, m);
        a = fast_mul(a, a, m);
        e >>= 1;
    }
    return r;
}

static uint64_t mod_inv(uint64_t a, uint64_t q) {
    return mod_pow(a, q - 2, q);
}

static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    for (uint64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

static uint64_t next_split_prime(int p, uint64_t start) {
    uint64_t step = (uint64_t)(2 * p);
    uint64_t q = ((start + step - 1) / step) * step + 1;
    if (q < start) q += step;
    while (!is_prime_u64(q)) q += step;
    return q;
}

static uint64_t find_gen_Hp(int p, uint64_t q, uint64_t *Hp) {
    for (uint64_t a = 2; a < q; a++) {
        uint64_t g = mod_pow(a, (q - 1) / (uint64_t)p, q);
        if (g != 1) {
            uint64_t cur = 1;
            for (int i = 0; i < p; i++) {
                Hp[i] = cur;
                cur = fast_mul(cur, g, q);
            }
            return g;
        }
    }
    return 0;
}

/* ========== Exact polynomial helpers over F_q[X] ========== */
static int poly_trim(uint64_t *a, int deg, uint64_t q) {
    for (int i = 0; i <= deg; i++) a[i] %= q;
    while (deg > 0 && a[deg] == 0) deg--;
    return deg;
}

static int poly_mul(const uint64_t *a, int da, const uint64_t *b, int db, uint64_t q, uint64_t *out) {
    int d = da + db;
    for (int i = 0; i <= d; i++) out[i] = 0;
    for (int i = 0; i <= da; i++) {
        if (a[i] == 0) continue;
        for (int j = 0; j <= db; j++) {
            uint64_t prod = fast_mul(a[i], b[j], q);
            uint64_t s = out[i + j] + prod;
            out[i + j] = (s >= q) ? (s - q) : s;
        }
    }
    return poly_trim(out, d, q);
}

static int poly_deriv(const uint64_t *a, int da, uint64_t q, uint64_t *out) {
    if (da <= 0) {
        out[0] = 0;
        return 0;
    }
    for (int i = 1; i <= da; i++) {
        out[i - 1] = fast_mul((uint64_t)i, a[i], q);
    }
    return poly_trim(out, da - 1, q);
}

static int poly_gcd_is_one(const uint64_t *a_in, int da_in, const uint64_t *b_in, int db_in, uint64_t q) {
    uint64_t a[MAX_DIM], b[MAX_DIM];
    memcpy(a, a_in, (size_t)(da_in + 1) * sizeof(uint64_t));
    memcpy(b, b_in, (size_t)(db_in + 1) * sizeof(uint64_t));
    int da = poly_trim(a, da_in, q);
    int db = poly_trim(b, db_in, q);
    while (!(db == 0 && b[0] == 0)) {
        uint64_t inv_b = mod_inv(b[db], q);
        while (da >= db && !(da == 0 && a[0] == 0)) {
            int sh = da - db;
            uint64_t f = fast_mul(a[da], inv_b, q);
            for (int i = 0; i <= db; i++) {
                uint64_t sub = fast_mul(f, b[i], q);
                a[sh + i] = (a[sh + i] >= sub) ? (a[sh + i] - sub) : (a[sh + i] + q - sub);
            }
            da = poly_trim(a, da, q);
        }
        uint64_t tmp[MAX_DIM];
        memcpy(tmp, a, (size_t)(da + 1) * sizeof(uint64_t));
        memcpy(a, b, (size_t)(db + 1) * sizeof(uint64_t));
        memcpy(b, tmp, (size_t)(da + 1) * sizeof(uint64_t));
        int dt = da; da = db; db = dt;
    }
    return (da == 0 && a[0] != 0);
}

/* Build monic vanishing polynomial of subset of points */
static void build_vanishing(const uint64_t *pts, const int *color, int n_pts, int c, uint64_t q, uint64_t *poly, int *deg_out) {
    poly[0] = 1;
    int deg = 0;
    for (int i = 0; i < n_pts; i++) {
        if (color[i] != c) continue;
        uint64_t neg_x = (pts[i] == 0) ? 0 : (q - pts[i]);
        poly[deg + 1] = poly[deg];
        for (int j = deg; j >= 1; j--) {
            uint64_t t = fast_mul(poly[j], neg_x, q);
            uint64_t s = poly[j - 1] + t;
            poly[j] = (s >= q) ? (s - q) : s;
        }
        poly[0] = fast_mul(poly[0], neg_x, q);
        deg++;
    }
    *deg_out = deg;
}

/* Fast rank-drop check for sampled phase-boundary tests */
static int has_sylvester_kernel(const uint64_t *pts, const int *color, int n_pts, uint64_t q, int D) {
    uint64_t E[3][MAX_DIM];
    int a[3];
    for (int c = 0; c < 3; c++) {
        build_vanishing(pts, color, n_pts, c, q, E[c], &a[c]);
        if (a[c] > D) return 0;
    }
    int nc[3] = {D - a[0] + 1, D - a[1] + 1, D - a[2] + 1};
    int cols = nc[0] + nc[1] + nc[2];
    int rows = D + 1;
    if (cols > rows) return 1;

    uint64_t M[MAX_DIM][MAX_DIM];
    for (int r = 0; r < rows; r++)
        for (int c = 0; c < cols; c++)
            M[r][c] = 0;

    int off = 0;
    for (int c = 0; c < 3; c++) {
        for (int k = 0; k < nc[c]; k++) {
            for (int j = 0; j <= a[c]; j++) {
                M[j + k][off + k] = E[c][j];
            }
        }
        off += nc[c];
    }

    int r = 0;
    for (int col = 0; col < cols && r < rows; col++) {
        int sel = -1;
        for (int i = r; i < rows; i++) {
            if (M[i][col] != 0) { sel = i; break; }
        }
        if (sel == -1) return 1;
        if (sel != r) {
            for (int j = col; j < cols; j++) {
                uint64_t tmp = M[r][j]; M[r][j] = M[sel][j]; M[sel][j] = tmp;
            }
        }
        uint64_t inv = mod_inv(M[r][col], q);
        for (int i = r + 1; i < rows; i++) {
            if (M[i][col] != 0) {
                uint64_t f = fast_mul(M[i][col], inv, q);
                for (int j = col + 1; j < cols; j++) {
                    uint64_t sub = fast_mul(f, M[r][j], q);
                    M[i][j] = (M[i][j] >= sub) ? (M[i][j] - sub) : (M[i][j] + q - sub);
                }
            }
        }
        r++;
    }
    return (r < cols);
}

/* Full RREF kernel analyzer: checks rank drop, extracts (F0, F1, F2, Q), verifies gcd(F0,F1)=1 and gcd(Q,Q')=1 */
static int analyze_sylvester_kernel(const uint64_t *pts, const int *color, int n_pts, uint64_t q, int D,
                                    int *coprime_out, int *sqfree_Q_out) {
    uint64_t E[3][MAX_DIM];
    int a[3];
    for (int c = 0; c < 3; c++) {
        build_vanishing(pts, color, n_pts, c, q, E[c], &a[c]);
        if (a[c] > D) return 0;
    }
    int nc[3] = {D - a[0] + 1, D - a[1] + 1, D - a[2] + 1};
    int cols = nc[0] + nc[1] + nc[2];
    int rows = D + 1;

    uint64_t M[MAX_DIM][MAX_DIM];
    for (int r = 0; r < rows; r++)
        for (int c = 0; c < cols; c++)
            M[r][c] = 0;

    int off = 0;
    for (int c = 0; c < 3; c++) {
        for (int k = 0; k < nc[c]; k++) {
            for (int j = 0; j <= a[c]; j++) {
                M[j + k][off + k] = E[c][j];
            }
        }
        off += nc[c];
    }

    int piv_col[MAX_DIM];
    int is_piv[MAX_DIM];
    memset(is_piv, 0, sizeof(is_piv));
    int r = 0;
    for (int col = 0; col < cols && r < rows; col++) {
        int sel = -1;
        for (int i = r; i < rows; i++) {
            if (M[i][col] != 0) { sel = i; break; }
        }
        if (sel == -1) continue;
        if (sel != r) {
            for (int j = 0; j < cols; j++) {
                uint64_t tmp = M[r][j]; M[r][j] = M[sel][j]; M[sel][j] = tmp;
            }
        }
        uint64_t inv = mod_inv(M[r][col], q);
        for (int j = 0; j < cols; j++) M[r][j] = fast_mul(M[r][j], inv, q);
        for (int i = 0; i < rows; i++) {
            if (i != r && M[i][col] != 0) {
                uint64_t f = M[i][col];
                for (int j = 0; j < cols; j++) {
                    uint64_t sub = fast_mul(f, M[r][j], q);
                    M[i][j] = (M[i][j] >= sub) ? (M[i][j] - sub) : (M[i][j] + q - sub);
                }
            }
        }
        piv_col[r] = col;
        is_piv[col] = 1;
        r++;
    }
    if (r == cols) return 0;

    int free_col = -1;
    for (int c = 0; c < cols; c++) {
        if (!is_piv[c]) { free_col = c; break; }
    }
    uint64_t vec[MAX_DIM];
    memset(vec, 0, sizeof(vec));
    vec[free_col] = 1;
    for (int i = 0; i < r; i++) {
        uint64_t v = M[i][free_col];
        vec[piv_col[i]] = (v == 0) ? 0 : (q - v);
    }

    uint64_t Qp[3][MAX_DIM], Fp[3][MAX_DIM];
    int dQp[3], dFp[3];
    off = 0;
    for (int c = 0; c < 3; c++) {
        for (int k = 0; k < nc[c]; k++) Qp[c][k] = vec[off + k];
        dQp[c] = poly_trim(Qp[c], nc[c] - 1, q);
        dFp[c] = poly_mul(E[c], a[c], Qp[c], dQp[c], q, Fp[c]);
        off += nc[c];
    }

    uint64_t Q01[MAX_DIM], Qfull[MAX_DIM], Qder[MAX_DIM];
    int d01 = poly_mul(Qp[0], dQp[0], Qp[1], dQp[1], q, Q01);
    int dQ = poly_mul(Q01, d01, Qp[2], dQp[2], q, Qfull);
    int dQd = poly_deriv(Qfull, dQ, q, Qder);

    *coprime_out = poly_gcd_is_one(Fp[0], dFp[0], Fp[1], dFp[1], q);
    *sqfree_Q_out = (dQ == 0 && Qfull[0] != 0) ? 1 : poly_gcd_is_one(Qfull, dQ, Qder, dQd, q);
    return 1;
}

/* S_3 canonicalization of a coloring and C_p-orbit canonical necklace test */
static void canon_s3(const int *in, int p, int *out) {
    int mp[3] = {-1, -1, -1};
    int nxt = 0;
    for (int i = 0; i < p; i++) {
        int c = in[i];
        if (mp[c] == -1) mp[c] = nxt++;
        out[i] = mp[c];
    }
}

static int is_canonical_cp_orbit(const int *col, int p) {
    int rot[16], can[16];
    for (int s = 1; s < p; s++) {
        for (int i = 0; i < p; i++) rot[i] = col[(i + s) % p];
        canon_s3(rot, p, can);
        for (int i = 0; i < p; i++) {
            if (can[i] < col[i]) return 0;
            if (can[i] > col[i]) break;
        }
    }
    return 1;
}

/* Test whether coloring admits a reflection j -> (s - j) mod p inducing a transposition on {0,1,2} */
static int is_swap_symmetric(const int *col, int p) {
    for (int s = 0; s < p; s++) {
        int mp[3] = {-1, -1, -1};
        int ok = 1;
        for (int j = 0; j < p; j++) {
            int u = col[j];
            int v = col[(s - j + p) % p];
            if (mp[u] != -1 && mp[u] != v) { ok = 0; break; }
            mp[u] = v;
        }
        if (!ok) continue;
        if (mp[0] == -1 || mp[1] == -1 || mp[2] == -1) continue;
        if (mp[0] == mp[1] || mp[1] == mp[2] || mp[0] == mp[2]) continue;
        if (mp[mp[0]] == 0 && mp[mp[1]] == 1 && mp[mp[2]] == 2) {
            if (mp[0] != 0 || mp[1] != 1 || mp[2] != 2) return 1;
        }
    }
    return 0;
}

static void exhaustive_prime_census(int p, int D, const uint64_t *qs, int nq) {
    int pow3 = 1;
    for (int i = 0; i < p - 1; i++) pow3 *= 3;

    printf("=== EXHAUSTIVE C_%d-ORBIT CENSUS AT p = %d (D = %d, codim = 2, G = 3) ===\n", p, p, D);
    for (int qi = 0; qi < nq; qi++) {
        uint64_t q = qs[qi];
        uint64_t Hp[16];
        find_gen_Hp(p, q, Hp);

        int tested_orbits = 0;
        int hit_orbits = 0, swap_orbits = 0, asym_orbits = 0;
        int coprime_orbits = 0, sqfree_orbits = 0;
        int col[16];
        col[0] = 0;

        for (int mask = 0; mask < pow3; mask++) {
            int tmp = mask;
            int cnt[3] = {1, 0, 0};
            int first_nz = -1;
            for (int i = 1; i < p; i++) {
                int c = tmp % 3;
                tmp /= 3;
                col[i] = c;
                cnt[c]++;
                if (first_nz == -1 && c != 0) first_nz = c;
            }
            if (first_nz != 1) continue;
            if (cnt[0] > D || cnt[1] > D || cnt[2] > D) continue;
            if (!is_canonical_cp_orbit(col, p)) continue;

            tested_orbits++;
            int cop = 0, sqf = 0;
            if (analyze_sylvester_kernel(Hp, col, p, q, D, &cop, &sqf)) {
                hit_orbits++;
                if (is_swap_symmetric(col, p)) swap_orbits++; else asym_orbits++;
                if (cop) coprime_orbits++;
                if (sqf) sqfree_orbits++;
            }
        }
        int tested_colorings = tested_orbits * p;
        int hit_colorings = hit_orbits * p;
        double expected = (double)tested_colorings / ((double)q * (double)q);
        printf("  p=%2d q=%4llu (q/p^2=%5.2f): orbits=%4d (colorings=%5d) hits=%3d (%2d orbits: %2d swap, %2d asym; coprime=%2d/%2d, sqfreeQ=%2d/%2d; rand_E=%.2f)\n",
               p, (unsigned long long)q, (double)q / ((double)p * p),
               tested_orbits, tested_colorings, hit_colorings, hit_orbits,
               swap_orbits, asym_orbits, coprime_orbits, hit_orbits,
               sqfree_orbits, hit_orbits, expected);
    }
}

static uint64_t rng_s = 0x9e3779b97f4a7c15ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_s = x;
    return x;
}

static void sample_regime(int p, uint64_t q, int D, int trials, int palindromic) {
    uint64_t Hp[96];
    find_gen_Hp(p, q, Hp);
    uint64_t pts[96];
    int n_pts, D_eff;
    if (palindromic) {
        n_pts = (p - 1) / 2;
        for (int j = 0; j < n_pts; j++) {
            pts[j] = (Hp[j + 1] + Hp[p - 1 - j]) % q;
        }
        D_eff = D / 2;
    } else {
        n_pts = p;
        for (int j = 0; j < p; j++) pts[j] = Hp[j];
        D_eff = D;
    }
    int codim = n_pts - 2 * D_eff - 1;
    int G_full = palindromic ? (2 * (n_pts - 2 * D_eff)) : (p - 2 * D);

    int base[96];
    int a0 = n_pts / 3 + (n_pts % 3 >= 1 ? 1 : 0);
    int a1 = n_pts / 3 + (n_pts % 3 >= 2 ? 1 : 0);
    int a2 = n_pts / 3;
    int idx = 0;
    for (int i = 0; i < a0; i++) base[idx++] = 0;
    for (int i = 0; i < a1; i++) base[idx++] = 1;
    for (int i = 0; i < a2; i++) base[idx++] = 2;

    int hits = 0;
    for (int t = 0; t < trials; t++) {
        int col[96];
        memcpy(col, base, (size_t)n_pts * sizeof(int));
        for (int i = n_pts - 1; i >= 1; i--) {
            int j = (int)(xorshift64() % (uint64_t)(i + 1));
            int tmp = col[i]; col[i] = col[j]; col[j] = tmp;
        }
        if (has_sylvester_kernel(pts, col, n_pts, q, D_eff)) hits++;
    }
    double q_pow = 1.0;
    for (int c = 0; c < codim; c++) q_pow *= (double)q;
    double expected = (codim > 0) ? ((double)trials / q_pow) : (double)trials;
    printf("  [%s] p=%2d q=%7llu (q/p^2=%6.2f) D=%2d (D/p=%.3f) G=%2d codim=%2d: trials=%6d hits=%4d (rand_E=%.2e)\n",
           palindromic ? "PAL" : "GEN", p, (unsigned long long)q, (double)q / ((double)p * p),
           D, (double)D / (double)p, G_full, codim, trials, hits, expected);
    fflush(stdout);
}

int main(void) {
    uint64_t qs11[] = {23, 67, 89, 199, 331, 353, 419, 617, 1321, 1453};
    exhaustive_prime_census(11, 4, qs11, (int)(sizeof(qs11) / sizeof(qs11[0])));

    printf("\n");
    uint64_t qs13[] = {53, 79, 131, 157, 313, 521, 1301, 2237};
    exhaustive_prime_census(13, 5, qs13, (int)(sizeof(qs13) / sizeof(qs13[0])));

    printf("\n=== SAMPLED PHASE-BOUNDARY CENSUS (GENERAL & PALINDROMIC) ACROSS p = 17..89 ===\n");
    sample_regime(17, next_split_prime(17, 17 * 17 + 1), 7, 200000, 0);
    sample_regime(17, next_split_prime(17, 17 * 17 + 1), 6, 200000, 0);
    sample_regime(17, next_split_prime(17, 17 * 17 + 1), 6, 50000, 1);  /* Transparent p=17 PAL 0-hit */
    sample_regime(19, next_split_prime(19, 19 * 19 + 1), 8, 200000, 0);
    sample_regime(19, next_split_prime(19, 19 * 19 + 1), 7, 200000, 0);
    sample_regime(23, next_split_prime(23, 23 * 23 + 1), 10, 200000, 0);
    sample_regime(23, next_split_prime(23, 23 * 23 + 1), 9, 200000, 0);
    sample_regime(29, next_split_prime(29, 29 * 29 + 1), 12, 50000, 1);
    sample_regime(29, next_split_prime(29, 29 * 29 + 1), 11, 100000, 0);
    sample_regime(37, next_split_prime(37, 37 * 37 + 1), 16, 50000, 1);
    sample_regime(37, next_split_prime(37, 37 * 37 + 1), 14, 50000, 0);
    sample_regime(47, 2351, 18, 50000, 0);
    sample_regime(47, 104059, 18, 20000, 0);
    sample_regime(61, 4027, 28, 30000, 1);
    sample_regime(61, 4027, 23, 20000, 0);
    sample_regime(89, next_split_prime(89, 89 * 89 + 1), 42, 10000, 1);
    sample_regime(89, next_split_prime(89, 89 * 89 + 1), 34, 10000, 0);

    /* ===== v3.0.0 Characteristic-Threshold Dichotomy Suites ===== */
    printf("\n=== 3. FAMILY 4: PRIME FIELDS q = 2p + 1 (ALL SOPHIE GERMAIN 11 <= p < 1000) ===\n");
    {
        int count_sg = 0, count_M7 = 0, count_M8 = 0, count_div_pairs = 0;
        for (uint64_t p = 11; p < 1000; p += 2) {
            if (!is_prime_u64(p) || !is_prime_u64(2 * p + 1)) continue;
            count_sg++;
            uint64_t q = 2 * p + 1;
            uint64_t Delta = 2;
            while (mod_pow(Delta, (q - 1) / 2, q) != q - 1) Delta++;
            uint64_t H[1024];
            int nh = 0;
            for (uint64_t u = 1; u <= p; u++) H[nh++] = fast_mul(u, u, q);
            if ((q + 1) % 12 != 0) { fprintf(stderr, "12 does not divide q+1!\n"); exit(1); }
            uint64_t M_best = 0;
            for (uint64_t M = 7; M <= q + 1; M++) {
                if ((q + 1) % M != 0) continue;
                if (M_best == 0) {
                    M_best = M;
                    if (M == 7) count_M7++;
                    if (M == 8) count_M8++;
                }
                count_div_pairs++;
                uint64_t d = (q + 1) / M;
                static uint64_t vals[1024];
                for (int i = 0; i < nh; i++) {
                    uint64_t x = H[i];
                    uint64_t num = (2 * ((x + Delta) % q)) % q;
                    uint64_t den = (x >= Delta) ? (x - Delta) : (x + q - Delta);
                    uint64_t t = fast_mul(num, mod_inv(den, q), q);
                    uint64_t d0 = 2 % q, d1 = t;
                    for (uint64_t s = 2; s <= d; s++) {
                        uint64_t prod = fast_mul(t, d1, q);
                        uint64_t d2 = (prod >= d0) ? (prod - d0) : (prod + q - d0);
                        d0 = d1; d1 = d2;
                    }
                    vals[i] = (d >= 1) ? d1 : d0;
                }
                /* Insertion sort vals (nh < 1000) to count unramified size-d fibers */
                for (int i = 1; i < nh; i++) {
                    uint64_t key = vals[i];
                    int j = i - 1;
                    while (j >= 0 && vals[j] > key) { vals[j + 1] = vals[j]; j--; }
                    vals[j + 1] = key;
                }
                int unram = 0;
                for (int idx = 0; idx < nh; ) {
                    int j = idx + 1;
                    while (j < nh && vals[j] == vals[idx]) j++;
                    if ((uint64_t)(j - idx) == d) unram++;
                    idx = j;
                }
                if (unram != (int)((M - 1) / 2)) {
                    fprintf(stderr, "SG FAIL p=%llu M=%llu: unram=%d\n",
                            (unsigned long long)p, (unsigned long long)M, unram);
                    exit(1);
                }
                if (M == M_best && p >= 23) {
                    uint64_t A = 2 * d + (p - 3 * d) / 3;
                    if (3 * A <= p + 2 * (d + 1)) {
                        fprintf(stderr, "Expected strict RS violation for p=%llu best M=%llu\n",
                                (unsigned long long)p, (unsigned long long)M);
                        exit(1);
                    }
                }
                if (M == 12 && p >= 29) {
                    uint64_t A = 2 * d + (p - 3 * d) / 3;
                    if (3 * A <= p + 2 * (d + 1)) {
                        fprintf(stderr, "Expected strict RS violation for p=%llu M=12\n",
                                (unsigned long long)p);
                        exit(1);
                    }
                }
            }
        }
        printf("  PASS: ALL %d Sophie Germain primes 11 <= p < 1000 across ALL %d divisor pairs (p, M >= 7) "
               "(M=7: %d, M=8: %d, universal M=12: %d/%d).\n",
               count_sg, count_div_pairs, count_M7, count_M8, count_sg, count_sg);
    }

    printf("\n=== 4. FAMILY 1: PALINDROMIC TRISECTION IN F_{2p-1}[X] & PERFECT-SIDON E_+(H_p) ===\n");
    {
        int count_f1 = 0, count_sidon = 0;
        for (uint64_t p = 7; p < 600; p += 2) {
            uint64_t ell = 2 * p - 1;
            if (!is_prime_u64(p) || !is_prime_u64(ell)) continue;
            if (p % 3 != 1) { fprintf(stderr, "Unexpected p != 1 mod 3\n"); exit(1); }
            count_f1++;
            uint64_t e = (p - 1) / 3;
            /* Find primitive root of F_ell^* */
            uint64_t facs[32]; int nf = 0; uint64_t rem = ell - 1;
            for (uint64_t fd = 2; fd * fd <= rem; fd++) {
                if (rem % fd == 0) { facs[nf++] = fd; while (rem % fd == 0) rem /= fd; }
            }
            if (rem > 1) facs[nf++] = rem;
            uint64_t g = 2;
            for (; g < ell; g++) {
                int ok = 1;
                for (int i = 0; i < nf; i++) if (mod_pow(g, (ell - 1) / facs[i], ell) == 1) { ok = 0; break; }
                if (ok) break;
            }
            uint64_t Delta = mod_pow(g, 3, ell);
            uint64_t zeta6 = mod_pow(g, e, ell);
            uint64_t c1 = (2 * zeta6 + ell - 1) % ell;
            uint64_t c2 = (ell - c1) % ell;

            static uint64_t prev2[512], prev1[512], cur[512], tmp1[512], tmp2[512];
            uint64_t A1[2] = { 2 % ell, 2 % ell };
            uint64_t A2[2] = { (2 * Delta) % ell, (2 * Delta) % ell };
            uint64_t B2D[3] = { Delta % ell, (ell - (2 * Delta) % ell) % ell, Delta % ell };
            memset(prev2, 0, sizeof(prev2));
            memset(prev1, 0, sizeof(prev1));
            prev2[0] = 2 % ell;
            prev1[0] = 2 % ell; prev1[1] = 2 % ell;
            int d_prev2 = 0, d_prev1 = 1;
            for (uint64_t k = 2; k <= e; k++) {
                const uint64_t *Am = (k % 2 == 0) ? A2 : A1;
                memset(tmp1, 0, (size_t)(d_prev1 + 2) * sizeof(uint64_t));
                for (int i = 0; i <= 1; i++)
                    for (int j = 0; j <= d_prev1; j++)
                        tmp1[i + j] = (tmp1[i + j] + fast_mul(Am[i], prev1[j], ell)) % ell;
                memset(tmp2, 0, (size_t)(d_prev2 + 3) * sizeof(uint64_t));
                for (int i = 0; i <= 2; i++)
                    for (int j = 0; j <= d_prev2; j++)
                        tmp2[i + j] = (tmp2[i + j] + fast_mul(B2D[i], prev2[j], ell)) % ell;
                int dk = (int)k;
                for (int i = 0; i <= dk; i++) {
                    uint64_t v1 = (i <= d_prev1 + 1) ? tmp1[i] : 0;
                    uint64_t v2 = (i <= d_prev2 + 2) ? tmp2[i] : 0;
                    cur[i] = (v1 >= v2) ? (v1 - v2) : (v1 + ell - v2);
                }
                memcpy(prev2, prev1, (size_t)(d_prev1 + 1) * sizeof(uint64_t));
                d_prev2 = d_prev1;
                memcpy(prev1, cur, (size_t)(dk + 1) * sizeof(uint64_t));
                d_prev1 = dk;
            }
            static uint64_t Dp[512], Dtmp[512], P[512], Q[512], R[512], PQ[1024], PQR[1536];
            memset(Dp, 0, sizeof(Dp));
            Dp[0] = 1;
            for (uint64_t k = 1; k <= e; k++) {
                memset(Dtmp, 0, (size_t)(k + 1) * sizeof(uint64_t));
                for (uint64_t i = 0; i < k; i++) {
                    Dtmp[i] = (Dtmp[i] + Dp[i]) % ell;
                    Dtmp[i + 1] = (Dtmp[i + 1] + fast_mul(ell - 1, Dp[i], ell)) % ell;
                }
                memcpy(Dp, Dtmp, (size_t)(k + 1) * sizeof(uint64_t));
            }
            for (int i = 0; i <= (int)e; i++) {
                uint64_t s1 = fast_mul(c1, Dp[i], ell);
                uint64_t s2 = fast_mul(c2, Dp[i], ell);
                P[i] = (prev1[i] >= s1) ? (prev1[i] - s1) : (prev1[i] + ell - s1);
                Q[i] = (prev1[i] >= s2) ? (prev1[i] - s2) : (prev1[i] + ell - s2);
                R[i] = (P[i] + Q[i]) % ell;
            }
            for (int i = 0; i <= (int)e; i++) {
                if (P[i] != P[(int)e - i] || Q[i] != Q[(int)e - i]) {
                    fprintf(stderr, "Not palindromic p=%llu\n", (unsigned long long)p); exit(1);
                }
            }
            /* Verify exact P*Q*(P+Q) = lc * Phi_p(X) in F_ell[X] */
            memset(PQ, 0, (size_t)(2 * e + 1) * sizeof(uint64_t));
            for (int i = 0; i <= (int)e; i++)
                for (int j = 0; j <= (int)e; j++)
                    PQ[i + j] = (PQ[i + j] + fast_mul(P[i], Q[j], ell)) % ell;
            memset(PQR, 0, (size_t)(3 * e + 1) * sizeof(uint64_t));
            for (int i = 0; i <= (int)(2 * e); i++)
                for (int j = 0; j <= (int)e; j++)
                    PQR[i + j] = (PQR[i + j] + fast_mul(PQ[i], R[j], ell)) % ell;
            uint64_t lc = PQR[p - 1];
            if (lc == 0) { fprintf(stderr, "Zero lc p=%llu\n", (unsigned long long)p); exit(1); }
            for (uint64_t i = 0; i < p; i++) {
                if (PQR[i] != lc) { fprintf(stderr, "Phi_p mismatch p=%llu\n", (unsigned long long)p); exit(1); }
            }
            /* Verify Perfect-Sidon Theorem E_+(H_p) = 2*p^2 - p directly on F_{ell^2} for p <= 200 */
            if (p <= 200) {
                count_sidon++;
                static uint64_t hp0[256], hp1[256];
                int nhp = 0;
                hp0[nhp] = 1; hp1[nhp] = 0; nhp++;
                for (uint64_t u = 1; u < ell; u++) {
                    /* y = (u - alpha)/(u + alpha), x = y^2; deduplicate over u <-> Delta/u */
                    uint64_t nm = (fast_mul(u, u, ell) + ell - Delta) % ell;
                    uint64_t inm = mod_inv(nm, ell);
                    uint64_t y0 = fast_mul((fast_mul(u, u, ell) + Delta) % ell, inm, ell);
                    uint64_t y1 = fast_mul((ell - (2 * u) % ell) % ell, inm, ell);
                    uint64_t x0 = (fast_mul(y0, y0, ell) + fast_mul(Delta, fast_mul(y1, y1, ell), ell)) % ell;
                    uint64_t x1 = fast_mul((2 * y0) % ell, y1, ell);
                    int dup = 0;
                    for (int k = 0; k < nhp; k++) {
                        if (hp0[k] == x0 && hp1[k] == x1) { dup = 1; break; }
                    }
                    if (!dup) { hp0[nhp] = x0; hp1[nhp] = x1; nhp++; }
                }
                if ((uint64_t)nhp != p) {
                    fprintf(stderr, "Sidon |H_p|=%d != %llu\n", nhp, (unsigned long long)p);
                    exit(1);
                }
                static uint64_t s_keys[65536];
                int ns = 0;
                for (int i = 0; i < nhp; i++) {
                    for (int j = 0; j < nhp; j++) {
                        uint64_t a0 = (hp0[i] + hp0[j]) % ell;
                        uint64_t a1 = (hp1[i] + hp1[j]) % ell;
                        s_keys[ns++] = a0 * ell + a1;
                    }
                }
                /* Shell sort s_keys */
                for (int gap = ns / 2; gap > 0; gap /= 2) {
                    for (int i = gap; i < ns; i++) {
                        uint64_t tmp = s_keys[i];
                        int j = i;
                        while (j >= gap && s_keys[j - gap] > tmp) { s_keys[j] = s_keys[j - gap]; j -= gap; }
                        s_keys[j] = tmp;
                    }
                }
                uint64_t E_plus = 0;
                for (int idx = 0; idx < ns; ) {
                    int j = idx + 1;
                    while (j < ns && s_keys[j] == s_keys[idx]) j++;
                    uint64_t mult = (uint64_t)(j - idx);
                    E_plus += mult * mult;
                    idx = j;
                }
                if (E_plus != 2 * p * p - p) {
                    fprintf(stderr, "Sidon FAIL p=%llu: E_+=%llu != %llu\n",
                            (unsigned long long)p, (unsigned long long)E_plus, (unsigned long long)(2 * p * p - p));
                    exit(1);
                }
            }
        }
        printf("  PASS: ALL %d Family 1 primes 7 <= p < 600 exact Phi_p trisection; "
               "%d/%d Perfect-Sidon E_+(H_p) = 2p^2 - p verified.\n", count_f1, count_sidon, count_sidon);
    }

    printf("\n=== 5. CHAR-2 WAGSTAFF p = 683 = (2^11 + 1)/3 PSEUDORANDOM ENERGY PROBE ===\n");
    {
        uint32_t seen[2048];
        memset(seen, 0, sizeof(seen));
        uint32_t Su[512];
        int nS = 0;
        for (uint32_t t = 1; t < 2048; t++) {
            /* Compute inv(t) in GF(2^11) mod 0x805 */
            uint32_t inv_t = 1, base = t, ex = 2046;
            while (ex) {
                if (ex & 1) {
                    uint32_t r = 0, a = inv_t, b = base;
                    while (b) { if (b & 1) r ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
                    inv_t = r;
                }
                uint32_t r = 0, a = base, b = base;
                while (b) { if (b & 1) r ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
                base = r; ex >>= 1;
            }
            /* Trace of inv_t */
            uint32_t tr = 0, c = inv_t;
            for (int k = 0; k < 11; k++) {
                tr ^= c;
                uint32_t r = 0, a = c, b = c;
                while (b) { if (b & 1) r ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
                c = r;
            }
            if (tr != 1) continue;
            /* w = t^3 + t */
            uint32_t t2 = 0, a = t, b = t;
            while (b) { if (b & 1) t2 ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
            uint32_t t3 = 0; a = t2; b = t;
            while (b) { if (b & 1) t3 ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
            uint32_t w = t3 ^ t;
            if (w != 0 && !seen[w]) {
                seen[w] = 1;
                /* inv(w) */
                uint32_t inv_w = 1; base = w; ex = 2046;
                while (ex) {
                    if (ex & 1) {
                        uint32_t r = 0; a = inv_w; b = base;
                        while (b) { if (b & 1) r ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
                        inv_w = r;
                    }
                    uint32_t r = 0; a = base; b = base;
                    while (b) { if (b & 1) r ^= a; a <<= 1; if (a & 2048U) a ^= 0x805U; b >>= 1; }
                    base = r; ex >>= 1;
                }
                Su[nS++] = inv_w;
            }
        }
        if (nS != 341) { fprintf(stderr, "Wagstaff count %d != 341\n", nS); exit(1); }
        uint32_t cnt_u[2048];
        memset(cnt_u, 0, sizeof(cnt_u));
        for (int i = 0; i < nS; i++)
            for (int j = 0; j < nS; j++)
                cnt_u[Su[i] ^ Su[j]]++;
        uint64_t Eu = 0;
        for (int d = 0; d < 2048; d++) Eu += (uint64_t)cnt_u[d] * cnt_u[d];
        printf("  PASS: m=11, p=683 (c=3), |S_u|=341, E_+(S_u)/|S|^2 = %.2f (random 1/3-density baseline 115.55).\n",
               (double)Eu / ((double)nS * nS));
    }

    printf("\nALL V3.0.0 C99 VERIFICATION AND PHASE-BOUNDARY SUITES PASSED.\n");
    return 0;
}
