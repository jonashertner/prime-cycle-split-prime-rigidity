/*
 * phase_boundary_c99.c
 * Strict C99 (-O3 -Wall -Wextra -Werror -std=c99) exhaustive and sampled phase-boundary
 * engine for 3-partitions of split prime cycles H_p subset F_q^* (q prime, q = 1 mod p).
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
    return 0;
}
