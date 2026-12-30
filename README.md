# Intrinsic Positive-Characteristic Rigidity and Structural Boundaries on Split Prime Cycles (v2.0.0)

Standalone manuscript, zero-axiom Lean 4.37.1 formalization (36 theorems), zero-dependency exact Python verifier, and strict C99 phase-boundary engine for intrinsic positive-characteristic rigidity on prime-order multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ ($q$ prime, $p \mid q - 1$).

**Author:** Jonas Hertner (independent researcher, Zurich, Switzerland; https://jhertner.com)

## Main Results (v2.0.0)

1. **Theorem 1.1 (Prime-Field Differential Toolkit):** Sparse root multiplicity $\mathrm{ord}_\beta(F) \le K - 1$ for $K$-nomials of degree below $q$, nonvanishing of the ordinary Wronskian below degree $q$, and a sharp polynomial-coefficient $S$-unit height bound for $\mathbb{F}_q$-linearly minimal dependencies.
2. **Theorem 1.2 (Two-Character Curve and Trinomial Rigidity):** For every odd prime $p$, every split prime $q \equiv 1 \pmod p$, every nonconstant $P \in \mathbb{F}_q[X]$ of degree $h \ge 1$ with $P(0) \neq 0$, and every $a, b \in (\mathbb{Z}/p\mathbb{Z})^*$, the curve $x^b = P(x^a)$ has at most $4 \lceil (p h^2)^{1/3} \rceil$ solutions in $H_p$ (nontrivial for $h < p/8$; at $h = 1$, every trinomial has at most $4 \lceil p^{1/3} \rceil$ roots in $H_p$).
3. **Theorem 1.3 (Minkowski Simplex-Difference Bound and Sparse RS Capacity):** Every $t$-nomial ($t \ge 3$) has at most $\lfloor 2 t^{-1/(t-1)} p^{1 - 1/(t-1)} \rfloor$ roots in $H_p$, yielding unconditional beyond-Johnson list-decoding capacity for sparse Reed-Solomon codewords over every split prime field.
4. **Theorem 1.4 (Non-Asymptotic Subgroup Additive Energy):** For every odd integer $N \ge 3$ and every prime $q \ge N^{3/2}$ with $N \mid q - 1$, $E_+(H_N) \le 6 N^{5/2}$, $|H_N + H_N| \ge N^{3/2}/6$, and $\max_{a \in \mathbb{F}_q^*} |\sum_{x \in H_N} e^{2\pi i a x / q}| \le 6^{1/4} q^{1/4} N^{3/8}$.
5. **Theorems 2.1 and 2.2 (Mason-Stothers, Quantum-$g$ Wronskians, Twisted $S_3$-Casoratians, and Sharp All-Dimension Folded/Multiplicity RS Capacity):** Exact $\theta$-Wronskian congruences modulo $X^p - 1$; nonvanishing and $\deg W_g \le mk - m(m - 1)$ for the quantum $g$-Wronskian in every characteristic (certified in char-2 $\mathbb{F}_{32}/H_{31}$); nonvanishing of all six twisted $S_3$-Casoratians for $1 \le D < p$ ($m_{\mathrm{id}}(s) \le 2D - 2$, $m_\pi(s) \le 2D$), directly separating prime $H_p$ from composite $H_{15} \subset \mathbb{F}_{241}^*$; and sharp all-dimension list-decoding capacity $(m + 1)(\mu - m + 1)A + m(m - 1) \le (\mu - m + 1)N + mk$ for both $\mu$-folded RS ($\mu \le \mathrm{ord}(g)$, any characteristic) and multiplicity-$\mu$ RS (prime $q > k$), holding unconditionally at $m = 2$ for every $k \ge 1$ (sharp at $k = 0$) and crossing the half-rate Johnson bound $1/\sqrt{2}$ at $m = 2$ ($\mu \ge 10$), $m = 3$ ($\mu \ge 12$), and $m = 4$ ($\mu \ge 15$).
6. **Lemma 3.1, Theorem 3.2, and Corollary 3.4 (Cyclic-Arc Stabilizers, Stickelberger-Tate Kummer Rigidity, and Even-$m$ Square-Residual Rigidity):** A four-line Cyclic-Arc Stabilizer Lemma proves that for $C_{e, d} : y^e = c X^d (X^p - 1)$ ($2 \le e < p$), every simple $\overline{\mathbb{F}_q}$-isogeny factor $B$ of $A_{e, d} = \ker(\mathrm{Jac}(C_{e, d}) \to \mathrm{Jac}(C_{e, d}/\mu_p))$ satisfies $\dim B \ge \lceil(p - 1)/4\rceil$ (and $\ge (p - 1)/2$ when $2 r d' + r \not\equiv 0 \pmod e$) whenever $ep \mid q - 1$ (sharp at $p = 5, e = 3, d = 2, q = 31$ via CM by $\mathbb{Q}(\sqrt{-15})$). When $q \equiv -1 \pmod e$ ($f = 2$), $C_{e, d}$ is supersingular iff $e$ is odd and $2d \equiv -p \pmod e$ (making $C_{3, p \bmod 3}$ Weil-maximal over $\mathbb{F}_{q^2}$), while every simple $\overline{\mathbb{F}_q}$-factor of the primitive part of $A_{e, d}$ satisfies $\dim B \ge (p - 1)/2$ in all non-resonant cases (including every even $e$, noting the imprimitive supersingular factor $A_{3, d} \subset A_{6, d}$ at $e = 6, q \equiv 5 \pmod 6, d \equiv p \pmod 3$). Consequently, $\prod_{i=1}^m (F - \lambda_i G) = c X^d (X^p - 1) J^2$ has no nonconstant solution $F/G \in \overline{\mathbb{F}_q}(X)$ of any degree $D \ge 1$ for any even $4 \le m \le p - 1$ (or homogenized odd form $G \prod_{i=1}^m (F - \lambda_i G)$, including the 4-word equation $FG(F - G)(F - \lambda G)$) over every split prime field; explicit coprime odd-$m$ counterexamples ($m = 5$ at $p = 7, q = 43, D = 3$ and a universal coprime $m = 3$ family) prove that the even-$m$ parity condition is sharp.
7. **Theorems 1.5, 6.1, and 6.2 (Structural Barriers, Dihedral Codimension-Halving, and Linear Multi-Shift Stepanov No-Go):** Composite subgroups $H_{3D}$; exact $\mathrm{PGL}_2(\mathbb{F}_{t^2})$-inverted subfield energy dichotomy ($3t^2 - 5t + 3$ odd, $3t^2 - 2t$ char 2, projective Bombieri-Weil $\le 2\sqrt{t}$); Dihedral Codimension-Halving via $F_1(X) = -X^D F_0(X^{-1})$, $F_2(X) = -(F_0(X) + F_1(X))$ and palindromic folding with $\mathrm{Stab}_{\mathrm{PGL}_2(\overline{\mathbb{F}_q})}(H_p) = D_{2p}$ sharpness, yielding perfect-Sidon witnesses past $q > p^{11}$ ($p = 29, q = 16,218,980,830,230,877, k = 15, A = 21, A^2 - kp = +6$) and full-cycle swap witnesses past $15 p^4$ ($p = 19, q = 1,988,579$) and $(13, 1,301)$; exact $p = 11, 13$ exhaustive orbit/swap/squarefree-$Q$ census and $p = 17$ to $89$ sampled phase boundary (including the $p = 17, q = 307, D = 6$ palindromic 0-hit count); and the linear multi-shift Stepanov injectivity obstruction $\ker(\mathrm{ev}_{H_p} \circ \Phi) = \ker(\Phi)$ for $A + \Delta_0 \le p$.

## Repository Layout

- `paper/main.tex`: Standalone pure-black-ink LaTeX source (compatible with both `pdflatex` and `tectonic`).
- `paper/prime-cycle-split-prime-rigidity.pdf`: Compiled 24-page pure-black-ink, blank-metadata, linearized PDF.
- `lean/PrimeCycleSplitPrimeRigidity.lean`: Standalone zero-import, zero-`set_option`, zero-`sorry`, zero-`native_decide`, zero-axiom (`[]`) Lean 4.37.1 module (36 exported theorems).
- `scripts/verify_split_prime_rigidity.py`: Zero-dependency exact Python 3 verifier covering all computational tables, witnesses, orbits, Jacobi sums, and sharpness counterexamples.
- `scripts/phase_boundary_c99.c`: Strict C99 (`-O3 -Wall -Wextra -Werror -std=c99`) exhaustive $p = 11, 13$ orbit/swap/squarefree-$Q$ engine and $p = 17$ to $89$ sampled phase-boundary engine.
- `CITATION.cff`: Machine-readable citation metadata (v2.0.0).
- `LICENSE`: MIT License.

## Verification

### 1. Lean 4.37.1 and External `leanchecker`

```bash
cd lean
lean -o PrimeCycleSplitPrimeRigidity.olean PrimeCycleSplitPrimeRigidity.lean
LEAN_PATH=. leanchecker PrimeCycleSplitPrimeRigidity
```

All 36 exported theorems print `does not depend on any axioms` (`[]`) and pass `leanchecker` with exit status 0.

### 2. Standalone Exact Python Verifier

```bash
python3 -W error scripts/verify_split_prime_rigidity.py
```

Exits with status 0 after checking all rational parameter tables, Ehrhart counts, 19 subgroup energy census rows, all seven split-prime witnesses (including both $\theta$-Wronskian congruences and all six $S_3$-Casoratians), the odd- and even-characteristic $\mathrm{PGL}_2$-inverted subfield dichotomy with Bombieri-Weil bounds, the $(47, 104059)$ Sidon-floor certificate, exhaustive $p = 11, 13$ $C_p$-orbit swap-symmetry and squarefree-$Q$ counts, exhaustive Cyclic-Arc Stabilizer checks ($5 \le p \le 31$), Stickelberger $f \le 2$ weights plus $e = 6$ imprimitive supersingularity, the $p = 5$ CM($-15$) Jacobi sum, $\mathbb{F}_{q^2}$ Weil-maximality, char-2 $\mathbb{F}_{32}$ quantum Wronskian, linear Stepanov ranks, and all sharpness counterexamples (odd-$m$ square residuals and $m = 2$ at $k = 0$).

### 3. Strict C99 Phase-Boundary Engine

```bash
clang -O3 -Wall -Wextra -Werror -std=c99 scripts/phase_boundary_c99.c -o phase_boundary_c99
./phase_boundary_c99
```

Compiles cleanly with zero warnings and reproduces all exhaustive $p = 11, 13$ $C_p$-orbit, swap-symmetry, coprimality, and squarefree-$Q$ counts plus the $p = 17$ to $89$ sampled phase boundary.

### 4. Manuscript Build

```bash
cd paper
tectonic main.tex
# or: pdflatex main.tex && pdflatex main.tex
```

## Formalization Scope

Analytic, geometric, algebraic-geometry, and polynomial-ring proofs (Minkowski's theorems, Pick's Theorem, ordinary and quantum-$g$ Wronskian nonvanishing, Mason-Stothers in $\mathbb{F}_q[X]$, Stickelberger's theorem and Honda-Tate theory, Albanese even-$m$ rigidity, Karamata-Cauchy-Schwarz majorization, Bombieri-Weil, and Dickson's $\mathrm{PGL}_2$ stabilizer classification) are proved in full in `paper/main.tex`. The Lean 4.37.1 module kernel-checks 15 universal symbolic `Nat`/`Bool` arithmetic skeletons (`thm1` to `thm9` and `thm16` to `thm21`) and 21 self-certifying finite parameter tables and finite-field certificates (`cert10a` to `cert15` and `cert22` to `cert30`, including exhaustive Cyclic-Arc Stabilizer interval counts 9 to 252 for $5 \le p \le 23$ and sharpness counterexamples for odd-$m$ square residuals and $k = 0$ folded RS). See Section 7 (Table 5) of the manuscript for the complete declaration-by-declaration map.

## License

MIT License (see `LICENSE`).
