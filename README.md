# Characteristic-Threshold Dichotomy, Positive-Characteristic Rigidity, and Structural Boundaries on Split Prime Cycles (v3.0.0)

Standalone manuscript, zero-axiom Lean 4.37.1 formalization (50 theorems), zero-dependency exact Python verifier, and strict C99 verification and phase-boundary engine for prime-order multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ ($p \mid q - 1$).

**Author:** Jonas Hertner (independent researcher, Zurich, Switzerland; https://jhertner.com)

## Main Results (v3.0.0)

1. **Characteristic-Threshold Dichotomy for Plain Linear-Gap Capacity (Sections 7 to 9):** Proves that the true governing phase parameter for plain $L = 3$ Reed-Solomon linear-gap list-decoding capacity $3A \le p + 2k + \varepsilon p$ on $H_p \subset \mathbb{F}_q^*$ is $\mathrm{char}(\mathbb{F}_q)$ versus $p$, not ambient field size $|\mathbb{F}_q|$ versus $p$:
   - **Extension-Field Refutations and Exact Perfect-Sidon Barrier (Theorems 7.2 and 7.3):** Four explicit families refute linear-gap capacity across every polynomial field size $q = \Theta(p^C)$ ($C \ge 1$) at $\mathrm{char}(\mathbb{F}_q) < 2p$: (i) palindromic cyclotomic trisection $P(X) Q(X)(P(X) + Q(X)) = c \Phi_p(X)$ in $\mathbb{F}_{2p - 1}[X]$ at $q = (2p - 1)^{2r}$ ($\varepsilon \to 1/3$; plus Case 2 at $\ell = 3^{2j}, p > 5$ with even $e$, $\varepsilon \to 1/4$) paired with the **3-line Perfect-Sidon Theorem** $E_+(H_p) = 2p^2 - p$ proving that Sidon-floor additive energy and Fourier decay alone cannot force capacity; (ii) Fermat norm-1 torus $q = (p - 1)^{2r}$ ($\varepsilon \to 1/3$; trace-1 hyperplane $d_0 = 2^{m - 3}$ for $m \ge 3$, $m \ge 4$ for Fermat primes); (iii) Mersenne norm-1 torus $q = (p + 1)^r$ covering 100% of $H_p$ ($\varepsilon \to 1/3$); and (iv) Repunit / Affine-Borel subspace towers $p = (s^m - 1)/(s - 1), q = s^{mr}$ ($\varepsilon = (s - 1)/s^2$).
   - **Prime-Field $q = 2p + 1$ Refutation (Theorem 7.5):** Redei-Chebyshev Norm-1 Descent constructs explicit coprime $P, Q \in \mathbb{F}_q[X]$ with $P Q (P + Q) \mid (X^p - 1)$ for every Sophie Germain prime $p \ge 11$ and every divisor $M \ge 7$ (even or odd) of $2(p + 1)$, yielding $Z - 2d = 2(p + 1)/M > 0$ for all $p \ge 11$ and strict plain RS capacity violations $3A > p + 2k$ for all Sophie Germain primes $p \ge 23$ (best $M \ge 7$, $\varepsilon$ up to $2/7$) and $p \ge 29$ (universal $M = 12$, $\varepsilon = 1/6$), verified across all 34/34 Sophie Germain primes $11 \le p < 1000$ and all 470 divisor pairs.
   - **Decomposition Descent and Tame Monodromy Classification at $\mathrm{char}(\mathbb{F}_q) \ge p^2$ (Theorem 8.1, Corollary 8.2):** Rules out every decomposable rational function (kill branch for unshifted $z^r$ and normalized Chebyshev $T_r$; pigeonhole descent for Dickson $D_r(z, 1)$ with $|D_r^{-1}(\{0, 1, \infty\})| = 2r + 1$ and Mobius-shifted maps) and, importing companion correspondence rigidity, eliminates every non-alternating primitive genus-0 monodromy group (via Aschbacher, Guralnick-Thompson, Neubauer, Frohardt-Magaard, and Guralnick-Shareshian), isolating generic $A_{d_0}/S_{d_0}$ monodromy (or dihedral $g(X + c/X)$ onto $|Y_p| = (p + 1)/2$ with indecomposable $g_0$ having $G_{g_0} \in \{A_{d_0/2}, S_{d_0/2}\}$).
   - **Universal All-$L$ Single-Exponential Minkowski Degree-Padding Transfer (Theorems 9.1 and 9.4, Proposition 9.3):** Slashes characteristic-zero transfer thresholds from Hadamard $q > p^{p^2/2}$ to single-exponential $q \ge p^{\frac{3(1 - \delta')}{\delta - \delta'}(p - 1)}$ (giving explicit cutoffs $q \ge p^{30(p - 1)}$, $q \ge p^{15(p - 1)}$, and $q \ge p^{24(p - 1)}$ from companion characteristic-zero bounds; refined via cyclotomic Parseval and Markov to $(C_\delta p)^{\frac{2 + o(1)}{\delta} p}$) and $q \ge p^{\frac{C(L)}{\delta}(p - 1)}$ for all fixed $L \ge 3$ with $C(L) = \max(4 L C(L - 1), 8(L - 1)^2)$.
2. **Intrinsic Positive-Characteristic Rigidity and Structural Boundaries (Sections 1 to 6, retained in full from v2.0.0):** Prime-field differential toolkit (Theorem 1.1); two-character curve bound $|Z| \le 4\lceil(p h^2)^{1/3}\rceil$ (Theorem 1.2); Minkowski simplex-difference sparse RS capacity (Theorem 1.3); explicit non-asymptotic subgroup energy $E_+(H_N) \le 6 N^{5/2}$ ($q \ge N^{3/2}$, Theorem 1.4); Mason-Stothers $\theta$-congruences (Theorem 2.1); quantum-$g$ Wronskian nonvanishing ($\deg W_g \le mk - m(m - 1)$ in any characteristic), all six twisted $S_3$-Casoratians, and sharp all-dimension folded and multiplicity RS capacity crossing half-rate Johnson at $m = 2, 3, 4$ (Theorem 2.2); four-line Cyclic-Arc Stabilizer Lemma and Stickelberger-Tate Kummer rigidity yielding unconditional even-$m$ square-residual rigidity with odd-$m$ sharpness counterexamples (Lemma 3.1, Theorem 3.2, Corollary 3.4); composite-$H_{3D}$ and $\mathrm{PGL}_2$-inverted subfield barriers (Theorem 1.5); Dihedral Codimension-Halving with $\mathrm{Stab}_{\mathrm{PGL}_2(\overline{\mathbb{F}_q})}(H_p) = D_{2p}$ sharpness yielding perfect-Sidon witnesses past $q > p^{11}$ ($p = 29, A^2 - kp = +6$) and $15 p^4$ ($p = 19$) (Theorem 6.1); and the linear multi-shift Stepanov injectivity no-go (Theorem 6.2).

## Repository Layout

- `paper/main.tex`: Standalone pure-black-ink LaTeX source (compatible with both `tectonic` and `pdflatex`).
- `paper/prime-cycle-split-prime-rigidity.pdf`: Compiled pure-black-ink, blank-metadata, linearized PDF.
- `lean/PrimeCycleSplitPrimeRigidity.lean`: Standalone zero-import, zero-`set_option`, zero-`sorry`, zero-`native_decide`, zero-axiom (`[]`) Lean 4.37.1 module (50 exported theorems).
- `scripts/verify_split_prime_rigidity.py`: Zero-dependency exact Python 3 verifier covering all computational tables, witnesses, orbits, Jacobi sums, Families 1 to 5, Decomposition Descent, and Minkowski/Parseval suites.
- `scripts/phase_boundary_c99.c`: Strict ISO C99 (`-O3 -Wall -Wextra -Werror -std=c99`) engine reproducing exhaustive $p = 11, 13$ orbits, $p = 17$ to $89$ sampling, all 34 Sophie Germain primes $11 \le p < 1000$ (470 divisor pairs), all 21 Family 1 primes $7 \le p < 600$ with Perfect-Sidon energy checks, and the Wagstaff $p = 683$ probe. (Hosted in this repository because HexagonMath's `anc/` allowlist excludes `.c` files.)
- `CITATION.cff`: Machine-readable citation metadata (v3.0.0).
- `LICENSE`: MIT License.

## Verification

### 1. Lean 4.37.1 and External `leanchecker`

```bash
cd lean
lean -o PrimeCycleSplitPrimeRigidity.olean PrimeCycleSplitPrimeRigidity.lean
LEAN_PATH=. leanchecker PrimeCycleSplitPrimeRigidity
```

All 50 exported theorems print `does not depend on any axioms` (`[]`) and pass `leanchecker` with exit status 0.

### 2. Standalone Exact Python Verifier

```bash
python3 -W error scripts/verify_split_prime_rigidity.py
```

Exits with status 0 across all Sections 1 through 9 verification suites.

### 3. Strict C99 Engine

```bash
clang -O3 -Wall -Wextra -Werror -std=c99 scripts/phase_boundary_c99.c -o phase_boundary_c99
./phase_boundary_c99
```

Compiles cleanly with zero warnings and exits with status 0.

### 4. Manuscript Build

```bash
cd paper
tectonic main.tex
# or: pdflatex main.tex && pdflatex main.tex
```

## License

MIT License (see `LICENSE`).
