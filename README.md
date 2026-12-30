# Intrinsic Positive-Characteristic Rigidity and Structural Boundaries on Split Prime Cycles

Standalone manuscript, zero-axiom Lean 4.37.1 formalization, and zero-dependency exact Python verifier for intrinsic positive-characteristic rigidity on prime-order multiplicative subgroups $H_p \subset \mathbb{F}_q^*$ ($q$ prime, $p \mid q - 1$).

**Author:** Jonas Hertner (independent researcher, Zurich, Switzerland; https://jhertner.com)

## Main Results

1. **Theorem 1.1 (Prime-Field Differential Toolkit):** Sparse root multiplicity $\mathrm{ord}_\beta(F) \le K - 1$ for $K$-nomials of degree below $q$, nonvanishing of the ordinary Wronskian below degree $q$, and a sharp polynomial-coefficient $S$-unit height bound for $\mathbb{F}_q$-linearly minimal dependencies.
2. **Theorem 1.2 (Two-Character Curve and Trinomial Rigidity):** For every odd prime $p$, every split prime $q \equiv 1 \pmod p$, every nonconstant $P \in \mathbb{F}_q[X]$ of degree $h \ge 1$ with $P(0) \neq 0$, and every $a, b \in (\mathbb{Z}/p\mathbb{Z})^*$, the curve $x^b = P(x^a)$ has at most $4 \lceil (p h^2)^{1/3} \rceil$ solutions in $H_p$ (nontrivial for $h < p/8$; at $h = 1$, every trinomial has at most $4 \lceil p^{1/3} \rceil$ roots in $H_p$).
3. **Theorem 1.3 (Minkowski Simplex-Difference Bound and Sparse RS Capacity):** Every $t$-nomial ($t \ge 3$) has at most $\lfloor 2 t^{-1/(t-1)} p^{1 - 1/(t-1)} \rfloor$ roots in $H_p$, yielding unconditional beyond-Johnson list-decoding capacity for sparse Reed-Solomon codewords over every split prime field.
4. **Theorem 1.4 (Non-Asymptotic Subgroup Additive Energy):** For every odd integer $N \ge 3$ and every prime $q \ge N^{3/2}$ with $N \mid q - 1$, $E_+(H_N) \le 6 N^{5/2}$, $|H_N + H_N| \ge N^{3/2}/6$, and $\max_{a \in \mathbb{F}_q^*} |\sum_{x \in H_N} e^{2\pi i a x / q}| \le 6^{1/4} q^{1/4} N^{3/8}$.
5. **Theorem 2.1 (Prime-Field Mason-Stothers and Multiplicity-$\mu$ MRS Capacity):** Exact $\theta$-Wronskian congruences modulo $X^p - 1$ for coprime 3-partitions, and $3(\mu - 1)A \le (\mu - 1)N + 2k$ for univariate multiplicity-$\mu$ Reed-Solomon codes at linear prime field size $q > k$ (strictly beating pairwise degree counting for $\mu \ge 4$, beating the half-rate Johnson bound $1/\sqrt{2}$ for every $\mu \ge 10$, and separating prime fields from characteristic-2 Frobenius lifts).
6. **Theorem 1.5 (Structural Barriers for Dense Plain Words):** Prime-field composite subgroups $H_{3D}$, the exact additive energy dichotomy for $\mathrm{PGL}_2(\mathbb{F}_{t^2})$-inverted subfields ($E_+(S') = 3t^2 - 5t + 3$ for odd prime powers $t$ and $E_+(S') = 3t^2 - 2t$ for $t = 2^m$, both at most $3|S'|^2$ with projective Bombieri-Weil Fourier decay at most $2\sqrt{t}$), explicit split-prime 3-partition rank drops above $p^2$ ($p = 17, q = 307, D = 7$ and $p = 19, q = 419, D = 8$), and the exact Sidon-floor ($E_+(H_{47}) = 4,371$) and codimension-4 diagnosis at $p = 47, q = 104,059 > 47^3$.

## Repository Layout

- `paper/main.tex`: Standalone pure-black-ink LaTeX source (compatible with both `pdflatex` and `tectonic`).
- `paper/prime-cycle-split-prime-rigidity.pdf`: Compiled 21-page pure-black-ink, blank-metadata, linearized PDF.
- `lean/PrimeCycleSplitPrimeRigidity.lean`: Standalone zero-import, zero-`set_option`, zero-`sorry`, zero-`native_decide`, zero-axiom (`[]`) Lean 4.37.1 module (21 exported theorems).
- `scripts/verify_split_prime_rigidity.py`: Zero-dependency exact Python 3 verifier.
- `CITATION.cff`: Machine-readable citation metadata.
- `LICENSE`: MIT License.

## Verification

### 1. Lean 4.37.1 and External `leanchecker`

```bash
cd lean
lean -o PrimeCycleSplitPrimeRigidity.olean PrimeCycleSplitPrimeRigidity.lean
LEAN_PATH=. leanchecker PrimeCycleSplitPrimeRigidity
```

All 21 exported theorems print `does not depend on any axioms` (`[]`) and pass `leanchecker` with exit status 0.

### 2. Standalone Exact Python Verifier

```bash
python3 -W error scripts/verify_split_prime_rigidity.py
```

Exits with status 0 after checking all rational parameter tables, Ehrhart counts, 19 subgroup energy census rows, all four split-prime 3-partition witnesses (both $\theta$-Wronskian congruences), the odd- and even-characteristic $\mathrm{PGL}_2$-inverted subfield dichotomy with projective Bombieri-Weil bounds, and the $(47, 104059)$ Sidon-floor certificate.

### 3. Manuscript Build

```bash
cd paper
pdflatex main.tex && pdflatex main.tex
# or: tectonic main.tex
```

## Formalization Scope

Analytic, geometric, and polynomial-ring arguments (Minkowski's theorems, Pick's Theorem, Wronskian nonvanishing, Mason-Stothers in $\mathbb{F}_q[X]$, Karamata-Cauchy-Schwarz majorization, and the Bombieri-Weil bound) are proved in full in `paper/main.tex`. The Lean 4.37.1 module kernel-checks all 9 universal arithmetic inequality backbones and all 12 self-certifying finite parameter tables and finite-field witnesses (with deterministic primality, coprimality, exact degrees, both polynomial $\theta$-Wronskian congruences, quadratic non-residue and characteristic-2 irreducibility checks, and termination postconditions). See Section 6 (Table 4) of the manuscript for the complete declaration-by-declaration map.

## License

MIT License (see `LICENSE`).
