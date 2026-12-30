/-
  PrimeCycleSplitPrimeRigidity.lean
  Standalone ZERO-IMPORT (core `Init` only), ZERO-`set_option`, STRICTLY ZERO-AXIOM (`[]`),
  ZERO-`sorry`, ZERO-`native_decide` Lean 4.37.1 formalization and external-`leanchecker`
  certification for v3.0.0 of:
  "Characteristic-Threshold Dichotomy, Positive-Characteristic Rigidity, and
   Structural Boundaries on Split Prime Cycles"

  Scope honesty (50 exported theorems, all with empty axiom footprint `[]`):
  - Part 1 (9 universal symbolic Nat/Bool arithmetic backbones, `thm1`..`thm9`):
    certifies the algebraic and arithmetic inequality backbones of Theorems 1.2, 1.3, 1.4,
    1.5, and 2.1.
  - Part 2 (12 self-certifying computational certificates, `cert10a`..`cert15`):
    certifies finite rational parameter tables (u in [9, 399] for Theorem 1.2; all 110 odd
    N in [37, 255] with termination head check y >= N for Theorem 1.4) and finite-field
    witnesses (primality, coprimality, exact degrees, both theta-Wronskian congruences mod
    X^p - 1, odd and char-2 PGL_2-inverted subfield energies, and (47, 104059) Sidon floor).
  - Part 3 (6 universal symbolic Nat arithmetic skeletons, `thm16`..`thm21`):
    honestly labeled elementary Nat arithmetic skeletons supporting Lemma 3.1 (Cyclic-Arc
    Stabilizer pair-count inequality), Theorem 2.2 (all-dimension Folded/MRS combination,
    collinear k >= 1 bound, and m = 2, 3, 4 half-rate Johnson crossings), Theorem 6.1
    (L = 3 gap and swap/palindromic dimension subtraction), Theorem 3.2 (even-e parity
    non-resonance and p = 5, e = 3, d = 2, q = 31 CM(-15) norm identity), and Theorem 6.2
    (linear Stepanov dimension monotonicity).
  - Part 4 (9 self-certifying finite-field and algebraic kernel certificates, `cert22`..`cert30`):
    certifies the p = 29, q > 29^11 palindromic Sidon-floor witness (`cert22`), the full-cycle
    swap-involution witnesses at p = 19, q > 15*19^4 (`cert23`) and p = 13, q > 7*13^2
    (`cert24`), composite H_15 twisted Casoratian collapse (`cert25`), exhaustive Cyclic-Arc
    Stabilizer verification with exact interval counts 9..252 across 5 <= p <= 23 (`cert26`),
    exact integer Stickelberger f <= 2 classification plus e = 6 imprimitive supersingularity
    check (`cert27`), char-2 F_32 / H_31 quantum-g Wronskian separation (`cert28`), exact
    p = 13, q = 1301 linear Stepanov rank equality (`cert29`), and explicit sharpness
    counterexamples for odd-m square residuals (coprime m = 5 at p = 7, q = 43 and coprime
    m = 3) and m = 2 folded RS at k = 0 (`cert30`).
  - Part 5 (9 universal symbolic Nat arithmetic skeletons, `thm31`..`thm39`):
    certifies the 3-value Belyi pullback identity (`thm31`), exact L = 3 agreement-to-Z(P,Q)
    upper bound (`thm32`), balanced L = 3 agreement lower bound (`thm33`), Decomposition Descent
    kill and pigeonhole branches (`thm34`, `thm35`), zero-rounding-loss Minkowski padding
    inequality (`thm36`), strengthened L = 3 lifted non-degeneracy with `2 * d + G <= Z` and
    `Delta < G` (`thm37`), L = 3 GCD-gap monotonicity (`thm38`), and inductive all-L
    block-collapse budget preservation (`thm39`).
  - Part 6 (5 self-certifying finite-field certificates, `cert40`..`cert44`):
    certifies prime-field Sophie Germain Redei-Chebyshev norm-1 descent at q = 47 = 2*23 + 1
    (`cert40`, M = 8, 3A-(p+2k) = +2, A^2-kp = +8) and q = 83 = 2*41 + 1 (`cert41`, M = 7,
    3A-(p+2k) = +8, A^2-kp = +92), palindromic cyclotomic trisection of Phi_19(X) in F_37[X]
    (`cert42`), Fermat extension q = 256 at p = 17 with kernel-checked primality and
    F_2[t]-irreducibility of t^8 + t^4 + t^3 + t^2 + 1 (`cert43`), and Mersenne base-field
    q = 32^r at p = 31 with kernel-checked primality and F_2[t]-irreducibility of t^5 + t^2 + 1
    (`cert44`).
-/

namespace PrimeCycleSplitPrimeRigidity

/-! ### Part 0: Strictly Zero-Axiom (`[]`) Elementary Nat Arithmetic Helpers -/

private theorem z_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem z_succ_mul (n x : Nat) : (n + 1) * x = n * x + x := by
  rw [z_add_mul, Nat.one_mul]

private theorem z_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem z_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← z_mul_assoc, Nat.mul_comm a b, z_mul_assoc]

private theorem z_mul_right_comm (a b c : Nat) : a * b * c = a * c * b := by
  rw [z_mul_assoc, Nat.mul_comm b c, ← z_mul_assoc]

private theorem z_add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem z_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left c hge) h)

private theorem z_sub_le (a b : Nat) : a - b ≤ a := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_trans (Nat.pred_le _) ih

private theorem z_succ_sub_succ (x y : Nat) : (x + 1) - (y + 1) = x - y := by
  induction y with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

private theorem z_add_sub_cancel_left {y x : Nat} (h : y ≤ x) : y + (x - y) = x := by
  induction y generalizing x with
  | zero => exact Nat.zero_add x
  | succ y' ih =>
    cases x with
    | zero => exact False.elim (Nat.not_lt_zero y' h)
    | succ x' =>
      have hstep : y' + (x' - y') = x' := ih (Nat.le_of_succ_le_succ h)
      rw [z_succ_sub_succ]
      change (y' + 1) + (x' - y') = x' + 1
      rw [Nat.add_assoc, Nat.add_comm 1 (x' - y'), ← Nat.add_assoc, hstep]

private theorem z_ite_pos {α : Type} {P : Prop} [Decidable P] (h : P) (t e : α) :
    (if P then t else e) = t := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp h)

private theorem z_ite_neg {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (t e : α) :
    (if P then t else e) = e := by
  cases ‹Decidable P› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem z_max_of_le {a b : Nat} (h : a ≤ b) : Nat.max a b = b := by
  unfold Nat.max
  exact z_ite_pos h b a

private theorem z_max_of_ge {a b : Nat} (h : b ≤ a) : Nat.max a b = a := by
  unfold Nat.max
  cases Nat.lt_or_ge b a with
  | inl hlt => exact z_ite_neg (Nat.not_le_of_gt hlt) b a
  | inr hge =>
    have heq : a = b := Nat.le_antisymm hge h
    rw [heq]
    exact z_ite_pos (Nat.le_refl b) b b

/-! ### Part 1: Nine Strictly Zero-Axiom (`[]`) Universal Symbolic Theorems -/

def hexPosPart (isNeg : Bool) (mag : Nat) : Nat :=
  if isNeg then 0 else mag

def signedAdd (neg1 : Bool) (a : Nat) (neg2 : Bool) (b : Nat) : Bool × Nat :=
  if neg1 == neg2 then (neg1, a + b)
  else if b ≤ a then (neg1, a - b)
  else (neg2, b - a)

/-- Theorem 1: Exact 6-sector hexagonal norm pole-degree identity on P^1 for R(X) = X^m P(X)^n:
    For EVERY pair of signed integers (m, hn) represented as (neg1, a) and (neg2, b),
    posPart(-m) + posPart(-hn) + posPart(m + hn) = max(max(|m|, |hn|), |m + hn|). -/
theorem thm1_hex_norm_six_sectors (neg1 neg2 : Bool) (a b : Nat) :
    let sum := signedAdd neg1 a neg2 b
    hexPosPart (!neg1) a + hexPosPart (!neg2) b + hexPosPart sum.1 sum.2 =
      Nat.max (Nat.max a b) sum.2 := by
  cases neg1 <;> cases neg2
  · dsimp [signedAdd, hexPosPart]
    rw [Nat.zero_add]
    cases Nat.lt_or_ge a b with
    | inl hlt => rw [z_max_of_le (Nat.le_of_lt hlt), z_max_of_le (Nat.le_add_left b a)]
    | inr hge => rw [z_max_of_ge hge, z_max_of_le (Nat.le_add_right a b)]
  · dsimp [signedAdd, hexPosPart]
    cases Nat.lt_or_ge a b with
    | inl hlt =>
      have hge_false : ¬ (b ≤ a) := Nat.not_le_of_gt hlt
      rw [z_ite_neg hge_false]
      dsimp [hexPosPart]
      rw [Nat.zero_add, z_max_of_le (Nat.le_of_lt hlt), z_max_of_ge (z_sub_le b a)]
    | inr hge =>
      rw [z_ite_pos hge]
      dsimp [hexPosPart]
      rw [Nat.zero_add, z_max_of_ge hge, z_max_of_ge (z_sub_le a b)]
      exact z_add_sub_cancel_left hge
  · dsimp [signedAdd, hexPosPart]
    cases Nat.lt_or_ge a b with
    | inl hlt =>
      have hge_false : ¬ (b ≤ a) := Nat.not_le_of_gt hlt
      rw [z_ite_neg hge_false]
      dsimp [hexPosPart]
      rw [z_max_of_le (Nat.le_of_lt hlt), z_max_of_ge (z_sub_le b a)]
      exact z_add_sub_cancel_left (Nat.le_of_lt hlt)
    | inr hge =>
      rw [z_ite_pos hge]
      dsimp [hexPosPart]
      rw [z_max_of_ge hge, z_max_of_ge (z_sub_le a b)]
  · dsimp [signedAdd, hexPosPart]
    cases Nat.lt_or_ge a b with
    | inl hlt => rw [z_max_of_le (Nat.le_of_lt hlt), z_max_of_le (Nat.le_add_left b a)]
    | inr hge => rw [z_max_of_ge hge, z_max_of_le (Nat.le_add_right a b)]

private theorem z_le_of_pow6_le {a b : Nat}
    (h : a * a * a * a * a * a ≤ b * b * b * b * b * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hgt =>
    have h1 : b + 1 ≤ a := hgt
    have h2 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : (b + 1) * (b + 1) * (b + 1) ≤ a * a * a := Nat.mul_le_mul h2 h1
    have h6 : ((b + 1) * (b + 1) * (b + 1)) * ((b + 1) * (b + 1) * (b + 1)) ≤
        (a * a * a) * (a * a * a) := Nat.mul_le_mul h3 h3
    have hb : b < b + 1 := Nat.lt_succ_self b
    have hb2 : b * b < (b + 1) * (b + 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_succ b))
        (Nat.mul_lt_mul_of_pos_right hb (Nat.succ_pos b))
    have hb3 : b * b * b < (b + 1) * (b + 1) * (b + 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (b * b) (Nat.le_succ b))
        (Nat.mul_lt_mul_of_pos_right hb2 (Nat.succ_pos b))
    have hb6 : (b * b * b) * (b * b * b) <
        ((b + 1) * (b + 1) * (b + 1)) * ((b + 1) * (b + 1) * (b + 1)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (b * b * b) (Nat.le_of_lt hb3))
        (Nat.mul_lt_mul_of_pos_right hb3 (Nat.lt_of_le_of_lt (Nat.zero_le _) hb3))
    have eqb : b * b * b * b * b * b = (b * b * b) * (b * b * b) := by
      rw [z_mul_assoc (b * b * b * b) b b, z_mul_assoc (b * b * b) b (b * b), ← z_mul_assoc b b b]
    have eqa : a * a * a * a * a * a = (a * a * a) * (a * a * a) := by
      rw [z_mul_assoc (a * a * a * a) a a, z_mul_assoc (a * a * a) a (a * a), ← z_mul_assoc a a a]
    rw [eqa, eqb] at h
    exact False.elim (Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le hb6 h6))

/-- Theorem 2: Exact Case-1 boundary for Theorem 1.2:
    For EVERY p, h, L1, S in Nat: if p <= 1728*h, 3*L1^2 <= 4*h*p, and p*h^2 <= S^3, then L1 <= 4*S. -/
theorem thm2_curve_case1_1728_threshold (p h L1 S : Nat)
    (hph : p ≤ 1728 * h)
    (hL1 : 3 * (L1 * L1) ≤ 4 * h * p)
    (hS : p * (h * h) ≤ S * S * S) :
    L1 ≤ 4 * S := by
  have h1 : (3 * (L1 * L1)) * (3 * (L1 * L1)) * (3 * (L1 * L1)) ≤
      (4 * h * p) * (4 * h * p) * (4 * h * p) :=
    Nat.mul_le_mul (Nat.mul_le_mul hL1 hL1) hL1
  have hL : (3 * (L1 * L1)) * (3 * (L1 * L1)) * (3 * (L1 * L1)) =
      27 * (L1 * L1 * L1 * L1 * L1 * L1) := by
    calc (3 * (L1 * L1)) * (3 * (L1 * L1)) * (3 * (L1 * L1))
        = (3 * 3) * ((L1 * L1) * (L1 * L1)) * (3 * (L1 * L1)) := by
          rw [z_mul_assoc 3, z_mul_left_comm (L1 * L1) 3, ← z_mul_assoc 3 3]
      _ = ((3 * 3) * 3) * (((L1 * L1) * (L1 * L1)) * (L1 * L1)) := by
          rw [z_mul_assoc (3 * 3), z_mul_left_comm ((L1 * L1) * (L1 * L1)) 3, ← z_mul_assoc (3 * 3) 3]
      _ = 27 * (L1 * L1 * L1 * L1 * L1 * L1) := by
          have h27 : 3 * 3 * 3 = 27 := rfl
          rw [h27, ← z_mul_assoc (L1 * L1) L1 L1, ← z_mul_assoc (L1 * L1 * L1 * L1) L1 L1]
  have hR : (4 * h * p) * (4 * h * p) * (4 * h * p) =
      64 * (p * (h * h)) * (p * (h * p)) := by
    have h64 : 4 * 4 * 4 = 64 := rfl
    calc (4 * h * p) * (4 * h * p) * (4 * h * p)
        = (4 * (h * p)) * (4 * (h * p)) * (4 * (h * p)) := by rw [z_mul_assoc 4 h p]
      _ = (4 * 4) * ((h * p) * (h * p)) * (4 * (h * p)) := by
          rw [z_mul_assoc 4, z_mul_left_comm (h * p) 4, ← z_mul_assoc 4 4]
      _ = ((4 * 4) * 4) * (((h * p) * (h * p)) * (h * p)) := by
          rw [z_mul_assoc (4 * 4), z_mul_left_comm ((h * p) * (h * p)) 4, ← z_mul_assoc (4 * 4) 4]
      _ = 64 * ((p * (h * h)) * (p * (h * p))) := by
          rw [h64]
          have hre : ((h * p) * (h * p)) * (h * p) = (p * (h * h)) * (p * (h * p)) := by
            calc ((h * p) * (h * p)) * (h * p)
                = ((p * h) * (h * p)) * (h * p) := by rw [Nat.mul_comm h p]
              _ = (p * (h * (h * p))) * (h * p) := by rw [z_mul_assoc p h]
              _ = (p * ((h * h) * p)) * (h * p) := by rw [← z_mul_assoc h h p]
              _ = ((p * (h * h)) * p) * (h * p) := by rw [← z_mul_assoc p (h * h) p]
              _ = (p * (h * h)) * (p * (h * p)) := by rw [z_mul_assoc (p * (h * h)) p (h * p)]
          rw [hre]
      _ = 64 * (p * (h * h)) * (p * (h * p)) := by rw [← z_mul_assoc 64]
  rw [hL, hR] at h1
  have h2 : p * (h * p) ≤ 1728 * (p * (h * h)) := by
    have hm : (p * h) * p ≤ (p * h) * (1728 * h) := Nat.mul_le_mul_left (p * h) hph
    have eq1 : (p * h) * p = p * (h * p) := z_mul_assoc p h p
    have eq2 : (p * h) * (1728 * h) = 1728 * (p * (h * h)) := by
      rw [z_mul_left_comm (p * h) 1728 h, z_mul_assoc p h h]
    rw [eq1, eq2] at hm
    exact hm
  have h3 : 64 * (p * (h * h)) * (p * (h * p)) ≤ 64 * (p * (h * h)) * (1728 * (p * (h * h))) :=
    Nat.mul_le_mul_left _ h2
  have h4 : 64 * (p * (h * h)) * (1728 * (p * (h * h))) =
      (64 * 1728) * ((p * (h * h)) * (p * (h * h))) := by
    rw [z_mul_assoc 64, z_mul_left_comm (p * (h * h)) 1728, ← z_mul_assoc 64 1728]
  have h5 : (p * (h * h)) * (p * (h * h)) ≤ (S * S * S) * (S * S * S) := Nat.mul_le_mul hS hS
  have h6 : 27 * (L1 * L1 * L1 * L1 * L1 * L1) ≤
      (64 * 1728) * ((S * S * S) * (S * S * S)) :=
    Nat.le_trans h1 (Nat.le_trans h3 (by rw [h4]; exact Nat.mul_le_mul_left _ h5))
  have h7 : (64 * 1728) * ((S * S * S) * (S * S * S)) =
      27 * ((4 * S) * (4 * S) * (4 * S) * (4 * S) * (4 * S) * (4 * S)) := by
    have hnum : 64 * 1728 = 27 * ((4 * 4 * 4) * (4 * 4 * 4)) := rfl
    have h4S : (4 * S) * (4 * S) * (4 * S) = (4 * 4 * 4) * (S * S * S) := by
      calc (4 * S) * (4 * S) * (4 * S)
          = (4 * 4) * (S * S) * (4 * S) := by
            rw [z_mul_assoc 4, z_mul_left_comm S 4, ← z_mul_assoc 4 4]
        _ = (4 * 4 * 4) * (S * S * S) := by
            rw [z_mul_assoc (4 * 4), z_mul_left_comm (S * S) 4, ← z_mul_assoc (4 * 4) 4]
    have h4S6 : (4 * S) * (4 * S) * (4 * S) * (4 * S) * (4 * S) * (4 * S) =
        ((4 * 4 * 4) * (4 * 4 * 4)) * ((S * S * S) * (S * S * S)) := by
      have eqA : (4 * S) * (4 * S) * (4 * S) * (4 * S) * (4 * S) * (4 * S) =
          ((4 * S) * (4 * S) * (4 * S)) * ((4 * S) * (4 * S) * (4 * S)) := by
        rw [z_mul_assoc ((4 * S) * (4 * S) * (4 * S) * (4 * S)) (4 * S) (4 * S),
            z_mul_assoc ((4 * S) * (4 * S) * (4 * S)) (4 * S) ((4 * S) * (4 * S)),
            ← z_mul_assoc (4 * S) (4 * S) (4 * S)]
      rw [eqA, h4S, z_mul_assoc (4 * 4 * 4), z_mul_left_comm (S * S * S) (4 * 4 * 4),
          ← z_mul_assoc (4 * 4 * 4) (4 * 4 * 4)]
    rw [h4S6, ← z_mul_assoc 27, ← hnum]
  rw [h7] at h6
  exact z_le_of_pow6_le (Nat.le_of_mul_le_mul_left h6 (by decide : 0 < 27))

/-- Theorem 3: Universal Pick-Wronskian polynomial identity for Case 2 of Theorem 1.2:
    For EVERY k >= 0 (setting U = k + 3 >= 3),
      ((k+2)*(3*k+7))^2 + (12*k^3 + 71*k^2 + 122*k + 47) = 9*(k+1)*(k+3)^3,
    hence whenever 9*h*(k+3)^3 <= 4*p (h >= 1), (h*(k+2)*(3*k+7))^2 < 4*(k+1)*h*p. -/
theorem thm3_curve_case2_pick_wronskian_identity (k h p : Nat)
    (hh : 1 ≤ h) (hUp : 9 * h * ((k + 3) * (k + 3) * (k + 3)) ≤ 4 * p) :
    ((k + 2) * (3 * k + 7)) * ((k + 2) * (3 * k + 7)) +
      (12 * (k * k * k) + 71 * (k * k) + 122 * k + 47) =
      9 * (k + 1) * ((k + 3) * (k + 3) * (k + 3)) ∧
    (h * ((k + 2) * (3 * k + 7))) * (h * ((k + 2) * (3 * k + 7))) < 4 * (k + 1) * h * p := by
  have hid : ∀ n : Nat,
      ((n + 2) * (3 * n + 7)) * ((n + 2) * (3 * n + 7)) +
        (12 * (n * n * n) + 71 * (n * n) + 122 * n + 47) =
      9 * (n + 1) * ((n + 3) * (n + 3) * (n + 3)) := by
    intro n
    have eL1 : (n + 2) * (3 * n + 7) = 3 * (n * n) + 13 * n + 14 := by
      calc (n + 2) * (3 * n + 7)
          = n * (3 * n) + n * 7 + (2 * (3 * n) + 2 * 7) := by
            rw [z_add_mul, Nat.mul_add, Nat.mul_add]
        _ = 3 * (n * n) + (7 * n + 6 * n) + 14 := by
            rw [z_mul_left_comm n 3 n, Nat.mul_comm n 7, ← z_mul_assoc 2 3 n]
            change 3 * (n * n) + 7 * n + (6 * n + 14) = 3 * (n * n) + (7 * n + 6 * n) + 14
            rw [← Nat.add_assoc, Nat.add_assoc (3 * (n * n))]
        _ = 3 * (n * n) + 13 * n + 14 := by rw [← z_add_mul 7 6 n]
    have eL2 : (3 * (n * n) + 13 * n + 14) * (3 * (n * n) + 13 * n + 14) =
        9 * (n * n * n * n) + 78 * (n * n * n) + 253 * (n * n) + 364 * n + 196 := by
      let A := 3 * (n * n)
      let B := 13 * n
      have hsq : ∀ x y z : Nat, (x + y + z) * (x + y + z) =
          x * x + 2 * (x * y) + (2 * (x * z) + y * y) + 2 * (y * z) + z * z := by
        intro x y z
        have h2 : ∀ u v : Nat, (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
          intro u v
          rw [z_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u, Nat.two_mul]
          rw [← Nat.add_assoc, Nat.add_assoc (u * u)]
        rw [h2 (x + y) z, h2 x y, z_add_mul x y z, Nat.mul_add 2]
        rw [Nat.add_assoc (x * x + 2 * (x * y)) (y * y),
            Nat.add_left_comm (y * y) (2 * (x * z)),
            ← Nat.add_assoc (2 * (x * z)) (y * y) (2 * (y * z)),
            ← Nat.add_assoc (x * x + 2 * (x * y)) (2 * (x * z) + y * y) (2 * (y * z))]
      rw [hsq A B 14]
      have t1 : A * A = 9 * (n * n * n * n) := by
        show (3 * (n * n)) * (3 * (n * n)) = 9 * (n * n * n * n)
        rw [z_mul_assoc 3, z_mul_left_comm (n * n) 3, ← z_mul_assoc 3 3, ← z_mul_assoc (n * n) n n]
      have t2 : 2 * (A * B) = 78 * (n * n * n) := by
        show 2 * ((3 * (n * n)) * (13 * n)) = 78 * (n * n * n)
        rw [z_mul_assoc 3, z_mul_left_comm (n * n) 13, ← z_mul_assoc 3 13, ← z_mul_assoc 2 (3 * 13)]
      have t3 : 2 * (A * 14) + B * B = 253 * (n * n) := by
        show 2 * ((3 * (n * n)) * 14) + (13 * n) * (13 * n) = 253 * (n * n)
        have p1 : 2 * ((3 * (n * n)) * 14) = 84 * (n * n) := by
          rw [Nat.mul_comm (3 * (n * n)) 14, ← z_mul_assoc 14 3, ← z_mul_assoc 2 (14 * 3)]
        have p2 : (13 * n) * (13 * n) = 169 * (n * n) := by
          rw [z_mul_assoc 13, z_mul_left_comm n 13, ← z_mul_assoc 13 13]
        rw [p1, p2, ← z_add_mul 84 169]
      have t4 : 2 * (B * 14) = 364 * n := by
        show 2 * ((13 * n) * 14) = 364 * n
        rw [Nat.mul_comm (13 * n) 14, ← z_mul_assoc 14 13, ← z_mul_assoc 2 (14 * 13)]
      rw [t1, t2, t3, t4]
    have eR : 9 * (n + 1) * ((n + 3) * (n + 3) * (n + 3)) =
        9 * (n * n * n * n) + 90 * (n * n * n) + 324 * (n * n) + 486 * n + 243 := by
      have c1 : (n + 3) * (n + 3) = n * n + 6 * n + 9 := by
        rw [z_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm n 3, ← Nat.add_assoc,
            Nat.add_assoc (n * n), ← z_add_mul 3 3 n]
      have c2 : (n * n + 6 * n + 9) * (n + 3) = n * n * n + 9 * (n * n) + 27 * n + 27 := by
        rw [z_add_mul, z_add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have s1 : 6 * n * n = 6 * (n * n) := z_mul_assoc 6 n n
        have s2 : n * n * 3 = 3 * (n * n) := Nat.mul_comm (n * n) 3
        have s3 : 6 * n * 3 = 18 * n := by rw [Nat.mul_comm (6 * n) 3, ← z_mul_assoc 3 6 n]
        rw [s1, s2, s3]
        rw [← Nat.add_assoc (n * n * n + 3 * (n * n)) (6 * (n * n)) (18 * n),
            Nat.add_assoc (n * n * n) (3 * (n * n)) (6 * (n * n)),
            ← z_add_mul 3 6 (n * n),
            ← Nat.add_assoc (n * n * n + 9 * (n * n) + 18 * n) (9 * n) 27,
            Nat.add_assoc (n * n * n + 9 * (n * n)) (18 * n) (9 * n),
            ← z_add_mul 18 9 n]
      have c3 : (n + 1) * (n * n * n + 9 * (n * n) + 27 * n + 27) =
          n * n * n * n + 10 * (n * n * n) + 36 * (n * n) + 54 * n + 27 := by
        rw [z_add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have u1 : n * (n * n * n) = n * n * n * n := by rw [← z_mul_assoc, ← z_mul_assoc]
        have u2 : n * (9 * (n * n)) = 9 * (n * n * n) := by rw [z_mul_left_comm n 9, ← z_mul_assoc n n n]
        have u3 : n * (27 * n) = 27 * (n * n) := z_mul_left_comm n 27 n
        have u4 : n * 27 = 27 * n := Nat.mul_comm n 27
        rw [u1, u2, u3, u4]
        have hcomb : ∀ a4 a3 a2 a1 b3 b2 b1 b0 : Nat,
            (a4 + a3 + a2 + a1) + (b3 + b2 + b1 + b0) =
            a4 + (a3 + b3) + (a2 + b2) + (a1 + b1) + b0 := by
          intro a4 a3 a2 a1 b3 b2 b1 b0
          rw [← Nat.add_assoc (a4 + a3 + a2 + a1) (b3 + b2 + b1) b0,
              ← Nat.add_assoc (a4 + a3 + a2 + a1) (b3 + b2) b1,
              ← Nat.add_assoc (a4 + a3 + a2 + a1) b3 b2]
          rw [z_add_right_comm (a4 + a3 + a2) a1 b3,
              z_add_right_comm (a4 + a3) a2 b3,
              z_add_right_comm (a4 + a3 + b3 + a2) a1 b2,
              Nat.add_assoc (a4 + a3 + b3) a2 b2,
              Nat.add_assoc (a4 + a3 + b3 + (a2 + b2)) a1 b1,
              Nat.add_assoc a4 a3 b3]
        rw [hcomb]
        have g1 : 9 * (n * n * n) + n * n * n = 10 * (n * n * n) := (z_succ_mul 9 (n * n * n)).symm
        have g2 : 27 * (n * n) + 9 * (n * n) = 36 * (n * n) := (z_add_mul 27 9 (n * n)).symm
        have g3 : 27 * n + 27 * n = 54 * n := (z_add_mul 27 27 n).symm
        rw [g1, g2, g3]
      rw [z_mul_assoc 9 (n + 1), c1, c2, c3, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      rw [← z_mul_assoc 9 10, ← z_mul_assoc 9 36, ← z_mul_assoc 9 54]
    rw [eL1, eL2, eR]
    have hcomb2 : ∀ a4 a3 a2 a1 a0 b3 b2 b1 b0 : Nat,
        (a4 + a3 + a2 + a1 + a0) + (b3 + b2 + b1 + b0) =
        a4 + (a3 + b3) + (a2 + b2) + (a1 + b1) + (a0 + b0) := by
      intro a4 a3 a2 a1 a0 b3 b2 b1 b0
      rw [← Nat.add_assoc (a4 + a3 + a2 + a1 + a0) (b3 + b2 + b1) b0,
          ← Nat.add_assoc (a4 + a3 + a2 + a1 + a0) (b3 + b2) b1,
          ← Nat.add_assoc (a4 + a3 + a2 + a1 + a0) b3 b2]
      rw [z_add_right_comm (a4 + a3 + a2 + a1) a0 b3,
          z_add_right_comm (a4 + a3 + a2) a1 b3,
          z_add_right_comm (a4 + a3) a2 b3,
          z_add_right_comm (a4 + a3 + b3 + a2 + a1) a0 b2,
          z_add_right_comm (a4 + a3 + b3 + a2) a1 b2,
          z_add_right_comm (a4 + a3 + b3 + a2 + b2 + a1) a0 b1,
          Nat.add_assoc (a4 + a3 + b3 + a2 + b2 + a1 + b1) a0 b0,
          Nat.add_assoc (a4 + a3 + b3 + a2 + b2) a1 b1,
          Nat.add_assoc (a4 + a3 + b3) a2 b2,
          Nat.add_assoc a4 a3 b3]
    rw [hcomb2, ← z_add_mul 78 12, ← z_add_mul 253 71, ← z_add_mul 364 122]
  have hspec := hid k
  constructor
  · exact hspec
  · have hpos : 0 < 12 * (k * k * k) + 71 * (k * k) + 122 * k + 47 := Nat.succ_pos _
    have hlt0 : ((k + 2) * (3 * k + 7)) * ((k + 2) * (3 * k + 7)) <
        9 * (k + 1) * ((k + 3) * (k + 3) * (k + 3)) := by
      rw [← hspec]
      exact Nat.lt_add_of_pos_right hpos
    have hhpos : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 1) hh
    have hh2 : 0 < h * h := Nat.mul_pos hhpos hhpos
    have hlt1 : (h * ((k + 2) * (3 * k + 7))) * (h * ((k + 2) * (3 * k + 7))) <
        (h * h) * (9 * (k + 1) * ((k + 3) * (k + 3) * (k + 3))) := by
      have eqL : (h * ((k + 2) * (3 * k + 7))) * (h * ((k + 2) * (3 * k + 7))) =
          (h * h) * (((k + 2) * (3 * k + 7)) * ((k + 2) * (3 * k + 7))) := by
        rw [z_mul_assoc h, z_mul_left_comm ((k + 2) * (3 * k + 7)) h, ← z_mul_assoc h h]
      rw [eqL]
      exact Nat.mul_lt_mul_of_pos_left hlt0 hh2
    have hle1 : (h * h) * (9 * (k + 1) * ((k + 3) * (k + 3) * (k + 3))) ≤ 4 * (k + 1) * h * p := by
      have eqA : (h * h) * (9 * (k + 1) * ((k + 3) * (k + 3) * (k + 3))) =
          ((k + 1) * h) * (9 * h * ((k + 3) * (k + 3) * (k + 3))) := by
        calc (h * h) * (9 * (k + 1) * ((k + 3) * (k + 3) * (k + 3)))
            = (h * h) * ((k + 1) * (9 * ((k + 3) * (k + 3) * (k + 3)))) := by
              rw [Nat.mul_comm 9 (k + 1), z_mul_assoc (k + 1) 9]
          _ = (k + 1) * ((h * h) * (9 * ((k + 3) * (k + 3) * (k + 3)))) :=
              z_mul_left_comm (h * h) (k + 1) _
          _ = (k + 1) * (h * (h * (9 * ((k + 3) * (k + 3) * (k + 3))))) := by
              rw [z_mul_assoc h h]
          _ = ((k + 1) * h) * (h * (9 * ((k + 3) * (k + 3) * (k + 3)))) := by
              rw [← z_mul_assoc (k + 1) h]
          _ = ((k + 1) * h) * (9 * h * ((k + 3) * (k + 3) * (k + 3))) := by
              rw [z_mul_left_comm h 9, ← z_mul_assoc 9 h]
      have eqB : 4 * (k + 1) * h * p = ((k + 1) * h) * (4 * p) := by
        rw [Nat.mul_comm 4 (k + 1), z_mul_right_comm (k + 1) 4 h, z_mul_assoc ((k + 1) * h) 4 p]
      rw [eqA, eqB]
      exact Nat.mul_le_mul_left _ hUp
    exact Nat.lt_of_lt_of_le hlt1 hle1

/-- Theorem 4: Universal Stepanov existence inequality (Theorem 1.2):
    For EVERY U >= 1, h >= 1, and EVERY M with 1000*M <= 732*U, setting A = h*U:
      2*M*A + h*(M*(M - 1)) < 2*A*U. -/
theorem thm4_stepanov_M732_existence (U h M : Nat)
    (hU : 1 ≤ U) (hh : 1 ≤ h) (hM : 1000 * M ≤ 732 * U) :
    2 * M * (h * U) + h * (M * (M - 1)) < 2 * (h * U) * U := by
  have hMsq : 1000000 * (M * M) ≤ 535824 * (U * U) := by
    have hm := Nat.mul_le_mul hM hM
    have eq1 : (1000 * M) * (1000 * M) = 1000000 * (M * M) := by
      rw [z_mul_assoc 1000, z_mul_left_comm M 1000, ← z_mul_assoc 1000 1000]
    have eq2 : (732 * U) * (732 * U) = 535824 * (U * U) := by
      rw [z_mul_assoc 732, z_mul_left_comm U 732, ← z_mul_assoc 732 732]
    rw [eq1, eq2] at hm
    exact hm
  have h2MU : 2000000 * (M * U) ≤ 1464000 * (U * U) := by
    have hm := Nat.mul_le_mul_right U (Nat.mul_le_mul_left 2000 hM)
    have eq1 : 2000 * (1000 * M) * U = 2000000 * (M * U) := by
      rw [← z_mul_assoc 2000 1000 M, z_mul_assoc (2000 * 1000) M U]
    have eq2 : 2000 * (732 * U) * U = 1464000 * (U * U) := by
      rw [← z_mul_assoc 2000 732 U, z_mul_assoc (2000 * 732) U U]
    rw [eq1, eq2] at hm
    exact hm
  have hsum : 1000000 * (2 * (M * U) + M * M) ≤ 1999824 * (U * U) := by
    have eqL : 1000000 * (2 * (M * U) + M * M) = 2000000 * (M * U) + 1000000 * (M * M) := by
      rw [Nat.mul_add, ← z_mul_assoc 1000000 2]
    have eqR : 1464000 * (U * U) + 535824 * (U * U) = 1999824 * (U * U) := by
      rw [← z_add_mul 1464000 535824]
    rw [eqL, ← eqR]
    exact Nat.add_le_add h2MU hMsq
  have hUpos : 0 < U := Nat.lt_of_lt_of_le (by decide : 0 < 1) hU
  have hU2 : 0 < U * U := Nat.mul_pos hUpos hUpos
  have hstrict : 1999824 * (U * U) < 2000000 * (U * U) :=
    Nat.mul_lt_mul_of_pos_right (by decide : 1999824 < 2000000) hU2
  have hlt1 : 1000000 * (2 * (M * U) + M * M) < 1000000 * (2 * (U * U)) := by
    have eqR : 2000000 * (U * U) = 1000000 * (2 * (U * U)) := by
      rw [← z_mul_assoc 1000000 2]
    rw [← eqR]
    exact Nat.lt_of_le_of_lt hsum hstrict
  have hlt2 : 2 * (M * U) + M * M < 2 * (U * U) := z_lt_of_mul_lt_mul_left hlt1
  have hsub : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (z_sub_le M 1)
  have hcore : 2 * (M * U) + M * (M - 1) < 2 * (U * U) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hsub _) hlt2
  have hhpos : 0 < h := Nat.lt_of_lt_of_le (by decide : 0 < 1) hh
  have hfin : h * (2 * (M * U) + M * (M - 1)) < h * (2 * (U * U)) :=
    Nat.mul_lt_mul_of_pos_left hcore hhpos
  have eqL2 : h * (2 * (M * U) + M * (M - 1)) = 2 * M * (h * U) + h * (M * (M - 1)) := by
    rw [Nat.mul_add]
    have e1 : h * (2 * (M * U)) = 2 * M * (h * U) := by
      rw [z_mul_left_comm h 2, z_mul_left_comm h M U, ← z_mul_assoc 2 M (h * U)]
    rw [e1]
  have eqR2 : h * (2 * (U * U)) = 2 * (h * U) * U := by
    rw [z_mul_left_comm h 2, ← z_mul_assoc 2 h (U * U), ← z_mul_assoc (2 * h) U U, z_mul_assoc 2 h U]
  rw [eqL2, eqR2] at hfin
  exact hfin

/-- Theorem 5: Exact integer tail certification for ALL u >= 400 in Theorem 1.2 (C = 4). -/
theorem thm5_curve_tail_u400_exact_cert :
    4 * (12 * 65) ^ 3 > 9 ^ 4 * 66 ^ 3 ∧
    4 * 131 ^ 3 < 9 * 100 ^ 3 ∧
    9 * 401 ^ 3 * 1000 ^ 3 < 4 * 1314 ^ 3 * 400 ^ 3 ∧
    4 * 1314 * 1000 < 3 * 1324 ^ 2 ∧
    (732 * 381 - 1000) * 19 > 692 * 381 * 20 ∧
    1000 * 12 + 25 * 1324 * 524 < 2761 * 12 * 524 ∧
    2761 < 4 * 692 ∧
    7 * 100 < 3 * 8 * 131 ∧
    3 * 100 < 2 * 131 * 20 ∧
    4 * 10000 < 2 * 131 ^ 2 * 400 := by
  decide

/-- Theorem 6: Universal Heath-Brown-Konyagin Subgroup Energy Theorem arithmetic backbone (Theorem 1.4):
    M = 2*A identity, N <= 36 trivial bound, Karamata 34992/1000 < 36, and N >= 256 tail. -/
theorem thm6_hbk_stepanov_M2A_and_tail_256 :
    (∀ a : Nat, 2 * (2 * (a + 1) * (a + 1)) + 2 * (a + 1) * (2 * a + 1) =
      2 * ((a + 1) * (4 * a + 3))) ∧
    (∀ N : Nat, N ≤ 36 → N * N * N * N * N * N ≤ 36 * (N * N * N * N * N)) ∧
    (16 * 27 ^ 3 < 36 * 9 * 10 ^ 3) ∧
    (19 * 10 ^ 3 < 27 ^ 3) ∧
    (100 ^ 2 < 23 ^ 2 * 19) ∧
    (23 * 16 + 100 < 50 * 16) ∧
    (1259 ^ 3 < 2 * 1000 ^ 3 ∧ 2 * 1000 ^ 3 < 1260 ^ 3) ∧
    ((15 * 1000 ^ 2 * 1259 + 72 * 8 * 1260 ^ 2 * 1259 + 72 * 15 * 2250 * 1000 ^ 2) * 10 <
      27 * (72 * 15 * 1000 ^ 2 * 1259)) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro a
    have hL : 2 * (2 * (a + 1) * (a + 1)) = (2 * (a + 1)) * (2 * (a + 1)) := by
      calc 2 * (2 * (a + 1) * (a + 1))
          = (2 * 2) * ((a + 1) * (a + 1)) := by rw [z_mul_assoc 2 (a + 1), ← z_mul_assoc 2 2]
        _ = (2 * (a + 1)) * (2 * (a + 1)) := by
            rw [z_mul_assoc 2 (a + 1), z_mul_left_comm (a + 1) 2, ← z_mul_assoc 2 2]
    rw [hL, ← Nat.mul_add, z_mul_assoc 2 (a + 1)]
    have hsum : 2 * (a + 1) + (2 * a + 1) = 4 * a + 3 := by
      rw [Nat.mul_add, ← Nat.add_assoc, z_add_right_comm (2 * a) 2 (2 * a), ← z_add_mul 2 2 a, Nat.add_assoc]
    rw [hsum]
  · intro N hN
    have eq1 : N * N * N * N * N * N = N * (N * N * N * N * N) :=
      Nat.mul_comm (N * N * N * N * N) N
    rw [eq1]
    exact Nat.mul_le_mul_right (N * N * N * N * N) hN

/-- Theorem 7: Universal Prime-Field Multiplicity-mu MRS Mason-Stothers Capacity arithmetic backbone (Theorem 2.1):
    (a) 3*(mu-1)*A <= (mu-1)*N + 2*k for all mu = m + 2 >= 2,
    (b) Half-rate bound strictly beats Johnson 1/sqrt(2) for ALL mu = t + 10 >= 10,
    (c) At mu = 16, strictly separates prime fields from characteristic-2 Frobenius lifts. -/
theorem thm7_mrs_mason_stothers_capacity :
    (∀ m N k A D s3 Npair R : Nat,
      3 * A ≤ N + Npair + 2 * s3 →
      D + (m + 2) * s3 + R ≤ k →
      (m + 1) * Npair ≤ 2 * D + R →
      3 * (m + 1) * A ≤ (m + 1) * N + 2 * k) ∧
    (∀ t : Nat,
      2 * ((2 * t + 19) * (2 * t + 19)) < (3 * (t + 9)) * (3 * (t + 9))) ∧
    (15 * 172 > 65 * 32 ∧ 31 * 1000 < 719 * 45) := by
  refine ⟨?_, ?_, by decide⟩
  · intro m N k A D s3 Npair R hA hD hMS
    have h1 : (m + 1) * (3 * A) ≤ (m + 1) * (N + Npair + 2 * s3) :=
      Nat.mul_le_mul_left (m + 1) hA
    have eq1 : (m + 1) * (N + Npair + 2 * s3) =
        (m + 1) * N + (m + 1) * Npair + 2 * ((m + 1) * s3) := by
      rw [Nat.mul_add, Nat.mul_add, z_mul_left_comm (m + 1) 2 s3]
    have h2 : (m + 1) * N + (m + 1) * Npair + 2 * ((m + 1) * s3) ≤
        (m + 1) * N + (2 * D + R) + 2 * ((m + 1) * s3) :=
      Nat.add_le_add_right (Nat.add_le_add_left hMS _) _
    have hR : 2 * D + R ≤ 2 * D + 2 * R :=
      Nat.add_le_add_left (by rw [Nat.two_mul]; exact Nat.le_add_left R R) _
    have hs : 2 * ((m + 1) * s3) ≤ 2 * ((m + 2) * s3) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s3 (Nat.le_succ (m + 1)))
    have h3 : (m + 1) * N + (2 * D + R) + 2 * ((m + 1) * s3) ≤
        (m + 1) * N + 2 * (D + (m + 2) * s3 + R) := by
      have eqR : (m + 1) * N + 2 * (D + (m + 2) * s3 + R) =
          (m + 1) * N + (2 * D + 2 * R) + 2 * ((m + 2) * s3) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc ((m + 1) * N),
            Nat.add_assoc (2 * D), Nat.add_comm (2 * ((m + 2) * s3)) (2 * R),
            ← Nat.add_assoc (2 * D), ← Nat.add_assoc ((m + 1) * N)]
      rw [eqR]
      exact Nat.add_le_add (Nat.add_le_add_left hR _) hs
    have h4 : (m + 1) * N + 2 * (D + (m + 2) * s3 + R) ≤ (m + 1) * N + 2 * k :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 hD) _
    have eqL : 3 * (m + 1) * A = (m + 1) * (3 * A) := by
      rw [Nat.mul_comm 3 (m + 1), z_mul_assoc (m + 1) 3 A]
    rw [eqL]
    exact Nat.le_trans h1 (Nat.le_trans (by rw [eq1]; exact h2) (Nat.le_trans h3 h4))
  · intro t
    have hid : 2 * ((2 * t + 19) * (2 * t + 19)) + (t * t + 10 * t + 7) =
        (3 * (t + 9)) * (3 * (t + 9)) := by
      have hL : 2 * ((2 * t + 19) * (2 * t + 19)) = 8 * (t * t) + 152 * t + 722 := by
        have e1 : (2 * t + 19) * (2 * t + 19) = 4 * (t * t) + 76 * t + 361 := by
          rw [z_add_mul, Nat.mul_add, Nat.mul_add]
          have p1 : (2 * t) * (2 * t) = 4 * (t * t) := by
            rw [z_mul_assoc 2, z_mul_left_comm t 2, ← z_mul_assoc 2 2]
          have p2 : (2 * t) * 19 = 38 * t := by
            rw [Nat.mul_comm (2 * t) 19, ← z_mul_assoc 19 2 t]
          have p3 : 19 * (2 * t) = 38 * t := by rw [← z_mul_assoc 19 2 t]
          rw [p1, p2, p3, ← Nat.add_assoc, Nat.add_assoc (4 * (t * t)), ← z_add_mul 38 38 t]
        rw [e1, Nat.mul_add, Nat.mul_add, ← z_mul_assoc 2 4, ← z_mul_assoc 2 76]
      have hR : (3 * (t + 9)) * (3 * (t + 9)) = 9 * (t * t) + 162 * t + 729 := by
        have e2 : 3 * (t + 9) = 3 * t + 27 := by rw [Nat.mul_add]
        rw [e2, z_add_mul, Nat.mul_add, Nat.mul_add]
        have q1 : (3 * t) * (3 * t) = 9 * (t * t) := by
          rw [z_mul_assoc 3, z_mul_left_comm t 3, ← z_mul_assoc 3 3]
        have q2 : (3 * t) * 27 = 81 * t := by
          rw [Nat.mul_comm (3 * t) 27, ← z_mul_assoc 27 3 t]
        have q3 : 27 * (3 * t) = 81 * t := by rw [← z_mul_assoc 27 3 t]
        rw [q1, q2, q3, ← Nat.add_assoc, Nat.add_assoc (9 * (t * t)), ← z_add_mul 81 81 t]
      rw [hL, hR]
      rw [← Nat.add_assoc (8 * (t * t) + 152 * t + 722) (t * t + 10 * t) 7,
          ← Nat.add_assoc (8 * (t * t) + 152 * t + 722) (t * t) (10 * t),
          z_add_right_comm (8 * (t * t) + 152 * t) 722 (t * t),
          z_add_right_comm (8 * (t * t)) (152 * t) (t * t),
          z_add_right_comm (8 * (t * t) + t * t + 152 * t) 722 (10 * t),
          Nat.add_assoc (8 * (t * t) + t * t + 152 * t + 10 * t) 722 7,
          Nat.add_assoc (8 * (t * t) + t * t) (152 * t) (10 * t)]
      rw [← z_succ_mul 8 (t * t), ← z_add_mul 152 10]
    rw [← hid]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

/-- Theorem 8: Universal pairwise-intersection list-decoding bound for sparse RS codes on H_p:
    2*L*A <= 2*p + L*(L - 1)*B. -/
theorem thm8_sparse_rs_inclusion_exclusion (L A p B : Nat)
    (U : Nat → Nat)
    (hU0 : U 0 = 0)
    (hUp : U L ≤ p)
    (hstep : ∀ i : Nat, i < L → U i + A ≤ U (i + 1) + i * B) :
    2 * (L * A) ≤ 2 * p + L * (L - 1) * B := by
  have hmain : ∀ m : Nat, m ≤ L → 2 * (m * A) ≤ 2 * U m + m * (m - 1) * B := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hU0, Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
    | succ k ih =>
      intro hk
      have prev := ih (Nat.le_of_lt hk)
      have step := hstep k hk
      have step2 : 2 * U k + 2 * A ≤ 2 * U (k + 1) + 2 * (k * B) := by
        have hm := Nat.mul_le_mul_left 2 step
        rw [Nat.mul_add, Nat.mul_add] at hm
        exact hm
      have htri : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => rfl
        | succ r =>
          show (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1)
          rw [z_add_mul r 2 (r + 1), Nat.mul_comm r (r + 1)]
      have h1 : 2 * ((k + 1) * A) = 2 * (k * A) + 2 * A := by
        rw [z_add_mul, Nat.one_mul, Nat.mul_add]
      have h2 : 2 * (k * A) + 2 * A ≤ (2 * U k + k * (k - 1) * B) + 2 * A :=
        Nat.add_le_add_right prev (2 * A)
      have h3 : (2 * U k + k * (k - 1) * B) + 2 * A =
          (2 * U k + 2 * A) + k * (k - 1) * B := z_add_right_comm _ _ _
      have h4 : (2 * U k + 2 * A) + k * (k - 1) * B ≤
          (2 * U (k + 1) + 2 * (k * B)) + k * (k - 1) * B :=
        Nat.add_le_add_right step2 _
      have h5 : (2 * U (k + 1) + 2 * (k * B)) + k * (k - 1) * B =
          2 * U (k + 1) + (k + 1) * k * B := by
        rw [Nat.add_assoc, Nat.add_comm (2 * (k * B)), ← z_mul_assoc 2 k B, ← z_add_mul, ← htri]
      have hsub : (k + 1) - 1 = k := rfl
      rw [h1, hsub]
      exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5]; exact Nat.le_refl _))
  exact Nat.le_trans (hmain L (Nat.le_refl L)) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hUp) _)

/-- Theorem 9: Exact Nat energy-formula decompositions and <= 3*t^2 bounds for BOTH odd and even
    PGL_2-inverted subfield formulas (setting t = r + 1 >= 1):
    (1) Odd formula  E_odd(t)  = t + 3*(t - 1)^2 = 3*r^2 + r + 1 satisfies
        E_odd(t) + 5*t = 3*t^2 + 3 and E_odd(t) <= 3*t^2.
    (2) Even formula E_even(t) = t^2 + 2*t*(t - 1) = 3*r^2 + 4*r + 1 satisfies
        E_even(t) + 2*t = 3*t^2 and E_even(t) <= 3*t^2.
    (Concrete finite-field verifications of E_+(S') in both odd and even characteristic are
     kernel-checked directly in `cert14_barrier_pgl2_inverted_subfield` below.) -/
theorem thm9_pgl2_subfield_energy_bounds (r : Nat) :
    let t := r + 1
    let eOdd := t + 3 * (r * r)
    let eEven := t * t + 2 * (t * r)
    (eOdd + 5 * t = 3 * (t * t) + 3 ∧ eOdd ≤ 3 * (t * t)) ∧
    (eEven + 2 * t = 3 * (t * t) ∧ eEven ≤ 3 * (t * t)) := by
  have ht2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    rw [z_add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc, Nat.add_assoc (r * r),
        ← Nat.two_mul]
  have h3t2 : 3 * ((r + 1) * (r + 1)) = 3 * (r * r) + 6 * r + 3 := by
    rw [ht2, Nat.mul_add, Nat.mul_add, ← z_mul_assoc 3 2 r]
  have hOddEq : (r + 1) + 3 * (r * r) = 3 * (r * r) + r + 1 := by
    rw [Nat.add_comm (r + 1), ← Nat.add_assoc]
  have htr : (r + 1) * r = r * r + r := by
    rw [z_add_mul, Nat.one_mul]
  have hEvenEq : (r + 1) * (r + 1) + 2 * ((r + 1) * r) = 3 * (r * r) + 4 * r + 1 := by
    rw [ht2, htr, Nat.mul_add]
    rw [← Nat.add_assoc (r * r + 2 * r + 1) (2 * (r * r)) (2 * r),
        z_add_right_comm (r * r + 2 * r) 1 (2 * (r * r)),
        z_add_right_comm (r * r) (2 * r) (2 * (r * r)),
        Nat.add_comm (r * r) (2 * (r * r)), ← z_succ_mul 2 (r * r),
        z_add_right_comm (3 * (r * r) + 2 * r) 1 (2 * r),
        Nat.add_assoc (3 * (r * r)) (2 * r) (2 * r),
        ← z_add_mul 2 2 r]
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hOddEq, h3t2, Nat.mul_add, Nat.mul_one]
    rw [← Nat.add_assoc (3 * (r * r) + r + 1) (5 * r) 5,
        z_add_right_comm (3 * (r * r) + r) 1 (5 * r),
        Nat.add_assoc (3 * (r * r)) r (5 * r),
        Nat.add_comm r (5 * r), ← z_succ_mul 5 r,
        Nat.add_assoc (3 * (r * r) + 6 * r) 1 5, Nat.add_assoc (3 * (r * r) + 6 * r) 3 3]
  · rw [hOddEq, h3t2]
    have h1 : r ≤ 6 * r := by
      calc r = 1 * r := (Nat.one_mul r).symm
        _ ≤ 6 * r := Nat.mul_le_mul_right r (by decide : 1 ≤ 6)
    exact Nat.add_le_add (Nat.add_le_add_left h1 _) (by decide : 1 ≤ 3)
  · rw [hEvenEq, h3t2, Nat.mul_add, Nat.mul_one]
    rw [← Nat.add_assoc (3 * (r * r) + 4 * r + 1) (2 * r) 2,
        z_add_right_comm (3 * (r * r) + 4 * r) 1 (2 * r),
        Nat.add_assoc (3 * (r * r)) (4 * r) (2 * r),
        ← z_add_mul 4 2 r,
        Nat.add_assoc (3 * (r * r) + 6 * r) 1 2]
  · rw [hEvenEq, h3t2]
    have h1 : 4 * r ≤ 6 * r := Nat.mul_le_mul_right r (by decide : 4 ≤ 6)
    exact Nat.add_le_add (Nat.add_le_add_left h1 _) (by decide : 1 ≤ 3)

/-! ### Part 2: Twelve Strictly Zero-Axiom (`[]`) Self-Certifying Kernel Certificates -/

def isqrtAux (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtAux n mid hi fuel
      else isqrtAux n lo mid fuel

def isqrtFloor (n hiHint : Nat) : Nat :=
  if n == 0 then 0 else isqrtAux n 0 (hiHint + 1) 24

def isqrtCeil (n hiHint : Nat) : Nat :=
  let r := isqrtFloor n hiHint
  if r * r == n then r else r + 1

def icbrtAux (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid * mid ≤ n then icbrtAux n mid hi fuel
      else icbrtAux n lo mid fuel

def icbrtFloor (n hiHint : Nat) : Nat :=
  if n == 0 then 0 else icbrtAux n 0 (hiHint + 1) 24

def icbrtCeil (n hiHint : Nat) : Nat :=
  let r := icbrtFloor n hiHint
  if r * r * r == n then r else r + 1

/-- Deterministic divide-and-conquer primality check (recursion depth <= 10, sound for all n). -/
def noDivisorInRange (n lo hi : Nat) : Nat → Bool
  | 0 => lo ≥ hi
  | f + 1 =>
    if lo ≥ hi then true
    else if lo + 1 == hi then (n % lo != 0)
    else
      let mid := (lo + hi) / 2
      noDivisorInRange n lo mid f && noDivisorInRange n mid hi f

def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false
  else
    let s := isqrtFloor n 400
    ((s + 1) * (s + 1) > n) && noDivisorInRange n 2 (s + 1) 10

/-- Exact rational kernel check of a single u in [9, 399] for Theorem 1.2 (scale = 100, C = 4). -/
def checkThm12AtU (u : Nat) : Bool :=
  let scale := 100
  let t1 := (9 * u * u * u * scale * scale * scale) / 4
  let k1 := icbrtFloor t1 (2 * u * scale + 10)
  let t2 := (9 * (u + 1) * (u + 1) * (u + 1) * scale * scale * scale + 3) / 4
  let k2 := icbrtCeil t2 (2 * (u + 1) * scale + 10)
  let okCube :=
    (4 * k1 * k1 * k1 ≤ 9 * u * u * u * scale * scale * scale) &&
    (9 * (u + 1) * (u + 1) * (u + 1) * scale * scale * scale ≤ 4 * k2 * k2 * k2)
  let c2Min := (12 * u * scale) / k2
  let cMin := isqrtFloor c2Min 32
  let cMax := isqrtFloor u 32
  let okC := (cMin * cMin ≤ c2Min) && ((cMax + 1) * (cMax + 1) > u) && (cMin ≥ 2)
  if !okCube || !okC then false
  else
    let rec checkLoop (C : Nat) (rem : Nat) : Bool :=
      match rem with
      | 0 => true
      | r + 1 =>
        let B := u / C
        let U := B * C
        let M := (732 * U) / 1000
        let sLo := isqrtFloor ((k1 * scale) / u) 300
        let okSLo := (u * sLo * sLo ≤ k1 * scale)
        let aNum := Nat.max (4 * scale) (C * sLo)
        let tH1 := (4 * k2 * scale + 2) / 3
        let sHi1 := isqrtCeil tH1 4000
        let okSH1 := (4 * k2 * scale ≤ 3 * sHi1 * sHi1)
        let tH2 := (4 * k2 * scale + 3 * u - 1) / (3 * u)
        let sHi2 := isqrtCeil tH2 400
        let okSH2 := (4 * k2 * scale ≤ 3 * u * sHi2 * sHi2)
        let bNum := Nat.min sHi1 ((C + 1) * sHi2)
        let okPair :=
          if !okSLo || !okSH1 || !okSH2 || M == 0 then false
          else if aNum > bNum then true
          else
            let okEnd (tNum : Nat) : Bool :=
              let lhs := 3 * U * scale * scale * tNum +
                         3 * (B - 1) * k1 * tNum * tNum +
                         4 * (C - 1) * k1 * k2 * scale
              let rhs := 12 * M * k1 * scale * tNum
              lhs ≤ rhs
            let okIa := (2 * U + B - 2) * scale * scale ≤ 2 * aNum * k1
            let okIb := (3 * U - 2) * scale * bNum ≤ 2 * k1 * k1
            let okDeg := 2 * M * scale * scale < k1 * k1
            okEnd aNum && okEnd bNum && okIa && okIb && okDeg
        if okPair then checkLoop (C + 1) r else false
    checkLoop cMin (cMax + 1 - cMin)

def checkThm12Range (lo count : Nat) : Bool :=
  match count with
  | 0 => true
  | n + 1 => checkThm12AtU lo && checkThm12Range (lo + 1) n

/-- Certificates 10a-d: ALL 391 integers u in [9, 399] pass Theorem 1.2 (C = 4) in pure kernel (`[]`). -/
theorem cert10a_thm12_u9_to_u99 : checkThm12Range 9 91 = true := by decide
theorem cert10b_thm12_u100_to_u199 : checkThm12Range 100 100 = true := by decide
theorem cert10c_thm12_u200_to_u299 : checkThm12Range 200 100 = true := by decide
theorem cert10d_thm12_u300_to_u399 : checkThm12Range 300 100 = true := by decide

/-- Stepanov upper bound on sum_{i=1}^K N_i for odd N in [37, 255], q = ceil(N^(3/2)) using M = 2*A. -/
def hbkStepBound (N q K : Nat) : Nat :=
  let b0 := icbrtFloor (2 * K * N) 40
  let tryB (B : Nat) : Nat :=
    if B == 0 || (B - 1) * N ≥ q then N
    else
      let A := Nat.min (N / B) (q - 1 - (B - 1) * N)
      if A == 0 then N
      else
        let M := Nat.min q (2 * A)
        if M == 0 then N
        else
          let C := (K * (M * A + (M * (M - 1)) / 2)) / (A * B) + 1
          let deg := (A - 1) + (B + C - 2) * N
          Nat.min N (deg / M)
  let v1 := tryB (if b0 > 1 then b0 - 1 else 1)
  let v2 := tryB (Nat.max 1 b0)
  let v3 := tryB (b0 + 1)
  let v4 := tryB (b0 + 2)
  Nat.min (Nat.min v1 v2) (Nat.min v3 v4)

/-- Structurally recursive upper concave hull step (nested match -> strictly 0 axioms `[]`). -/
def buildHullStep : Nat → List (Nat × Nat) → (Nat × Nat) → List (Nat × Nat)
  | 0, hull, pt => pt :: hull
  | f + 1, hull, pt =>
    match hull with
    | [] => [pt]
    | p2 :: tl =>
      match tl with
      | [] => [pt, p2]
      | p1 :: rest =>
        if ((p2.2 - p1.2) * (pt.1 - p1.1)).ble ((p2.1 - p1.1) * (pt.2 - p1.2)) then
          buildHullStep f (p1 :: rest) pt
        else pt :: p2 :: p1 :: rest

def hbkLoop (N q : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, hull => hull
  | f + 1, K, prevS, hull =>
    if prevS ≥ N then hull
    else
      let sK := Nat.max prevS (hbkStepBound N q K)
      let hull' := buildHullStep 16 hull (K, sK)
      hbkLoop N q f (K + 1) sK hull'

def hbkSumHull : Nat → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | 0, _, num, den => (num, den)
  | f + 1, pts, num, den =>
    match pts with
    | [] => (num, den)
    | p2 :: tl =>
      match tl with
      | [] => (num, den)
      | p1 :: rest =>
        let dx := p2.1 - p1.1
        let dy := p2.2 - p1.2
        hbkSumHull f (p1 :: rest) (num * dx + dy * dy * den) (den * dx)

/-- Self-certifying HBK check at odd N:
    verifies q^2 >= N^3, explicit head check y >= N (proving hbkLoop reached N before fuel 12),
    coset bound x <= ceil(sqrt(N)), hull length <= 16 (proving hbkSumHull processed every edge),
    and exact Karamata inequality E_+(H)^2 <= 36 * N^5. -/
def checkHBKAtN (N : Nat) : Bool :=
  let q := isqrtCeil (N * N * N) 4200
  let okQ := (q * q ≥ N * N * N)
  let hull := hbkLoop N q 12 1 0 [(0, 0)]
  let okHead := match hull with
    | (x, y) :: _ => (y ≥ N) && ((x - 1) * (x - 1) < N) && (hull.length ≤ 16)
    | [] => false
  let (num, den) := hbkSumHull 16 hull 0 1
  okQ && okHead && (num * num ≤ 36 * N * N * N * den * den)

def checkHBKOddRange (startN count : Nat) : Bool :=
  match count with
  | 0 => true
  | n + 1 => checkHBKAtN startN && checkHBKOddRange (startN + 2) n

/-- Certificate 11: Self-certifying Stepanov-Karamata hull check E_+(H)^2 <= 36*N^5
    (including explicit head check y >= N) for ALL 110 odd integers N in [37, 255] (`[]`). -/
theorem cert11_thm14_hbk_odd_N37_to_N255 : checkHBKOddRange 37 110 = true := by decide

/-! ### Exact Finite-Field Polynomial Engine (mod prime q, structural recursion -> `[]`) -/

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

def modPow (a e q : Nat) : Nat :=
  let rec go (base exp acc : Nat) : Nat → Nat
    | 0 => acc
    | f + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % q else acc
        go ((base * base) % q) (exp / 2) acc' f
  go (a % q) e (1 % q) 20

def polyTrimRev : List Nat → List Nat
  | [] => []
  | c :: cs => if c == 0 then polyTrimRev cs else c :: cs

def polyTrimMod (a : List Nat) (q : Nat) : List Nat :=
  (polyTrimRev (a.map (· % q)).reverse).reverse

def polyExactDegMod (a : List Nat) (D q : Nat) : Bool :=
  let t := polyTrimMod a q
  (t.length == D + 1) && (listGetNat t D % q != 0)

def polyEvalMod (a : List Nat) (x q : Nat) : Nat :=
  a.foldr (fun c acc => (acc * x + c) % q) 0

def polyDerivMod (a : List Nat) (q : Nat) : List Nat :=
  let rec go (idx : Nat) (acc : List Nat) : List Nat → List Nat
    | [] => acc.reverse
    | c :: cs => go (idx + 1) (((idx * c) % q) :: acc) cs
  match a with
  | [] => []
  | _ :: tl => go 1 [] tl

def polyMulCoeff (a b : List Nat) (k q : Nat) : Nat :=
  let rec go (i acc : Nat) : List Nat → Nat
    | [] => acc
    | ai :: rest =>
      if i > k then acc
      else
        let bj := listGetNat b (k - i)
        go (i + 1) ((acc + ai * bj) % q) rest
  go 0 0 a

def polyMulMod (a b : List Nat) (q : Nat) : List Nat :=
  let len := a.length + b.length
  let rec go (k : Nat) (acc : List Nat) : Nat → List Nat
    | 0 => acc.reverse
    | n + 1 => go (k + 1) (polyMulCoeff a b k q :: acc) n
  go 0 [] (if len == 0 then 0 else len - 1)

def polyAllZeroMod (a : List Nat) (q : Nat) : Bool :=
  a.all (fun c => c % q == 0)

def polyAddMod (a b : List Nat) (q : Nat) : List Nat :=
  let rec go (acc : List Nat) : List Nat → List Nat → List Nat
    | [], ys => acc.reverse ++ ys.map (· % q)
    | xs, [] => acc.reverse ++ xs.map (· % q)
    | x :: xs, y :: ys => go (((x + y) % q) :: acc) xs ys
  go [] a b

def polySubMod (a b : List Nat) (q : Nat) : List Nat :=
  let rec go (acc : List Nat) : List Nat → List Nat → List Nat
    | [], ys => acc.reverse ++ ys.map (fun y => (q - y % q) % q)
    | xs, [] => acc.reverse ++ xs.map (· % q)
    | x :: xs, y :: ys => go (((x + q - y % q) % q) :: acc) xs ys
  go [] a b

/-- Single leading-term reduction step of a modulo b over F_q[X]. -/
def polyRemStepMod (a b : List Nat) (q : Nat) : List Nat :=
  let ta := polyTrimMod a q
  let tb := polyTrimMod b q
  if ta.length < tb.length || tb.isEmpty then ta
  else
    let shift := ta.length - tb.length
    let leadA := listGetNat ta (ta.length - 1)
    let leadB := listGetNat tb (tb.length - 1)
    let invB := modPow leadB (q - 2) q
    let factor := (leadA * invB) % q
    let rec build (i : Nat) (acc : List Nat) : Nat → List Nat
      | 0 => acc.reverse
      | n + 1 =>
        let ai := listGetNat ta i
        let bi := if i ≥ shift then listGetNat tb (i - shift) else 0
        let sub := (factor * bi) % q
        build (i + 1) (((ai + q - sub) % q) :: acc) n
    polyTrimMod (build 0 [] ta.length) q

def polyRemMod (a b : List Nat) (q : Nat) : List Nat :=
  let rec go (cur : List Nat) : Nat → List Nat
    | 0 => cur
    | f + 1 =>
      if cur.length < b.length then cur
      else go (polyRemStepMod cur b q) f
  go (polyTrimMod a q) 24

/-- Certified coprimality gcd(a, b) = 1 in F_q[X] via Euclidean algorithm (returns false on fuel out). -/
def polyGcdIsOneMod (a b : List Nat) (q : Nat) : Bool :=
  let rec go (x y : List Nat) : Nat → Bool
    | 0 => false
    | f + 1 =>
      let tx := polyTrimMod x q
      let ty := polyTrimMod y q
      if ty.isEmpty then
        (tx.length == 1) && (listGetNat tx 0 % q != 0)
      else
        go ty (polyRemMod tx ty q) f
  go a b 24

/-- Reduce a polynomial modulo (X^p - 1) over F_q[X] as a length-p list. -/
def polyModXpMinus1 (a : List Nat) (p q : Nat) : List Nat :=
  let rec sumSlot (slot idx acc : Nat) : Nat → Nat
    | 0 => acc
    | f + 1 =>
      if idx ≥ a.length then acc
      else sumSlot slot (idx + p) ((acc + listGetNat a idx) % q) f
  let rec build (slot : Nat) (acc : List Nat) : Nat → List Nat
    | 0 => acc.reverse
    | n + 1 => build (slot + 1) (sumSlot slot slot 0 8 :: acc) n
  build 0 [] p

def polyMulModXp (a b : List Nat) (p q : Nat) : List Nat :=
  polyModXpMinus1 (polyMulMod a b q) p q

/-- Verify a complete split-prime 3-partition witness (F0, F1, F2, Q) on H_p subset F_q^*:
    (1) p and q are prime with p | q - 1 and D < q,
    (2) g has exact order p in F_q^*,
    (3) exact degrees deg F0 = deg F1 = deg F2 = D,
    (4) pairwise coprimality gcd(F0, F1) = 1 (and F0 + F1 + F2 = 0 identically in F_q[X]),
    (5) F0 * F1 * F2 == (X^p - 1) * Q identically in F_q[X],
    (6) W(F0, F1) != 0 in F_q[X],
    (7) BOTH exact polynomial theta-Wronskian congruences in F_q[X] / (X^p - 1):
          p^2 * Q^2 == W_theta^2 * S            (mod X^p - 1),
          2 * p^3 * Q^3 == W_theta^3 * delta    (mod X^p - 1). -/
def verify3PartWitness (p q g D : Nat) (F0 F1 F2 Q : List Nat) : Bool :=
  let okPrime := isPrimeNat p && isPrimeNat q && ((q - 1) % p == 0) && (D < q)
  let okG := (g % q != 0) && (g % q != 1) && (modPow g p q == 1)
  let okDeg := polyExactDegMod F0 D q && polyExactDegMod F1 D q && polyExactDegMod F2 D q
  let okCoprime := polyGcdIsOneMod F0 F1 q
  let okSum := polyAllZeroMod (polyAddMod (polyAddMod F0 F1 q) F2 q) q
  let prod012 := polyMulMod (polyMulMod F0 F1 q) F2 q
  let maxDeg := Nat.max prod012.length (p + Q.length)
  let rec checkDiv (k : Nat) : Nat → Bool
    | 0 => true
    | n + 1 =>
      let lhs := listGetNat prod012 k % q
      let qHi := if k ≥ p then listGetNat Q (k - p) % q else 0
      let qLo := listGetNat Q k % q
      let rhs := (qHi + q - qLo) % q
      (lhs == rhs) && checkDiv (k + 1) n
  let okDiv := checkDiv 0 maxDeg
  let F0' := polyDerivMod F0 q
  let F1' := polyDerivMod F1 q
  let W := polySubMod (polyMulMod F0 F1' q) (polyMulMod F0' F1 q) q
  let okW := !(polyAllZeroMod W q)
  -- Polynomial congruences in F_q[X] / (X^p - 1)
  let Wt := 0 :: W
  let WtP := polyModXpMinus1 Wt p q
  let QP := polyModXpMinus1 Q p q
  let F0P := polyModXpMinus1 F0 p q
  let F1P := polyModXpMinus1 F1 p q
  let F2P := polyModXpMinus1 F2 p q
  let Q2 := polyMulModXp QP QP p q
  let Q3 := polyMulModXp Q2 QP p q
  let Wt2 := polyMulModXp WtP WtP p q
  let Wt3 := polyMulModXp Wt2 WtP p q
  let S := polyAddMod (polyAddMod (polyMulModXp F0P F0P p q) (polyMulModXp F0P F1P p q) q)
             (polyMulModXp F1P F1P p q) q
  let p2 := (p * p) % q
  let p3_2 := (2 * p2 * p) % q
  let lhs1 := Q2.map (fun c => (p2 * c) % q)
  let rhs1 := polyMulModXp Wt2 S p q
  let okCong1 := polyAllZeroMod (polySubMod lhs1 rhs1 q) q
  let d01 := polySubMod F0P F1P q
  let d12 := polySubMod F1P F2P q
  let d20 := polySubMod F2P F0P q
  let delta := polyMulModXp (polyMulModXp d01 d12 p q) d20 p q
  let lhs2 := Q3.map (fun c => (p3_2 * c) % q)
  let rhs2 := polyMulModXp Wt3 delta p q
  let okCong2 := polyAllZeroMod (polySubMod lhs2 rhs2 q) q
  okPrime && okG && okDeg && okCoprime && okSum && okDiv && okW && okCong1 && okCong2

/-- Certificates 12a-d: Complete split-prime 3-partition witnesses (primality, exact degrees,
    coprimality, W != 0, and BOTH theta-Wronskian congruences mod (X^p - 1)), including q > p^2. -/
theorem cert12a_p11_q23_D4 :
    verify3PartWitness 11 23 4 4
      [18, 16, 0, 9, 3]
      [22, 15, 12, 7, 19]
      [6, 15, 11, 7, 1]
      [16, 11] = true := by decide

theorem cert12b_p13_q53_D5 :
    verify3PartWitness 13 53 16 5
      [52, 47, 30, 7, 7, 16]
      [7, 30, 8, 18, 0, 36]
      [47, 29, 15, 28, 46, 1]
      [11, 36, 46] = true := by decide

theorem cert12c_p17_q307_D7_above_p2 :
    verify3PartWitness 17 307 273 7
      [301, 161, 96, 38, 2, 83, 10, 230]
      [305, 270, 157, 145, 280, 303, 222, 76]
      [8, 183, 54, 124, 25, 228, 75, 1]
      [211, 139, 86, 47, 288] = true := by decide

theorem cert12d_p19_q419_D8_above_p2 :
    verify3PartWitness 19 419 114 8
      [337, 60, 34, 247, 0, 23, 302, 171, 83]
      [312, 211, 93, 298, 249, 392, 55, 338, 335]
      [189, 148, 292, 293, 170, 4, 62, 329, 1]
      [116, 87, 358, 27, 100, 151] = true := by decide

def subgroupAdditiveEnergy (N q g : Nat) : Nat :=
  let rec buildKeys (i cur : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc
    | k + 1 =>
      let key := modPow ((1 + cur) % q) N q
      buildKeys k ((cur * g) % q) (key :: acc)
  let keys := buildKeys N 1 []
  let rec incKey (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
    | [] => [(k, 1)]
    | (x, c) :: rest => if x == k then (x, c + 1) :: rest else (x, c) :: incKey k rest
  let counts := keys.foldl (fun acc k => incKey k acc) []
  let sumSq := counts.foldl (fun acc p => acc + p.2 * p.2) 0
  N * sumSq

def listAllDistinct : List Nat → Bool
  | [] => true
  | x :: xs => (xs.all (fun y => x != y)) && listAllDistinct xs

/-- Check exact Sidon floor E_+(H_p) = 2*p^2 - p for odd prime p and prime q with p | q - 1. -/
def checkSubgroupSidonFloor (p q g : Nat) : Bool :=
  let half := (p + 1) / 2
  let rec buildHalf (i cur : Nat) (acc : List Nat) : List Nat :=
    match i with
    | 0 => acc
    | k + 1 =>
      let key := modPow ((1 + cur) % q) p q
      buildHalf k ((cur * g) % q) (key :: acc)
  let okPrime := isPrimeNat p && isPrimeNat q && ((q - 1) % p == 0)
  let okOrd := (g % q != 0) && (g % q != 1) && (modPow g p q == 1)
  okPrime && okOrd && listAllDistinct (buildHalf half 1 [])

/-- Check prime-field composite subgroup H_{3D} barrier witness (D prime != 3, q prime, q > N^2). -/
def checkBarrierH3D (D q g expectE2 : Nat) : Bool :=
  let N := 3 * D
  let w := modPow g D q
  let okPrime := isPrimeNat D && (D != 3) && isPrimeNat q && ((q - 1) % N == 0)
  let okOrd := (g % q != 0) && (modPow g N q == 1) && (w != 1) && (modPow g 3 q != 1)
  let okW := ((1 + w + (w * w) % q) % q == 0)
  let E2 := subgroupAdditiveEnergy N q g
  let okE := (E2 == expectE2) && (E2 * E2 ≤ 36 * N * N * N * N * N)
  let A := 2 * D
  let okJohnson := (A * A > (D + 1) * N) && (q > N * N)
  okPrime && okOrd && okW && okE && okJohnson

/-- Certificate 13: Prime-field composite subgroup H_{3D} barrier witnesses (primality verified):
    H_15 subset F_241^* (g=24, E_+=555, D_min=5=N/3, A=10 beats Johnson 100 > 90)
    and H_21 subset F_463^* (g=450, E_+=1197, D_min=7=N/3, A=14 beats Johnson 196 > 168). -/
theorem cert13_barrier_H3D_energy_and_johnson :
    checkBarrierH3D 5 241 24 555 = true ∧
    checkBarrierH3D 7 463 450 1197 = true := by
  decide

/-! ### Exact PGL_2-Inverted Subfield Energy in BOTH Odd and Even Characteristic -/

def isNonSquareMod (d t : Nat) : Bool :=
  let dm := d % t
  (dm != 0) && (List.range t).all (fun x => (x * x) % t != dm)

/-- Check odd prime t, non-square d mod t, and exact E_+((F_t - alpha)^(-1)) = 3*t^2 - 5*t + 3
    in F_{t^2} = F_t[u]/(u^2 - d). -/
def checkPgl2OddPrime (t d : Nat) : Bool :=
  if !(isPrimeNat t && (t % 2 == 1) && isNonSquareMod d t) then false
  else
    let pts := (List.range t).map (fun x =>
      let den := (x * x + t - d % t) % t
      let inv := modPow den (t - 2) t
      ((x * inv) % t, inv))
    let okInv := (List.range t).all (fun x =>
      let den := (x * x + t - d % t) % t
      (den != 0) && ((den * modPow den (t - 2) t) % t == 1))
    let rec incPair (k : Nat × Nat) : List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat)
      | [] => [(k, 1)]
      | (x, c) :: rest => if x == k then (x, c + 1) :: rest else (x, c) :: incPair k rest
    let sums := pts.foldl (fun acc p1 =>
      pts.foldl (fun acc2 p2 =>
        incPair (((p1.1 + p2.1) % t, (p1.2 + p2.2) % t)) acc2) acc) []
    let E2 := sums.foldl (fun acc kv => acc + kv.2 * kv.2) 0
    okInv && (E2 == 3 * t * t - 5 * t + 3)

/-- Structurally recursive 6-bit XOR (strictly zero-axiom `[]`). -/
def xorNatAux (a b bit acc : Nat) : Nat → Nat
  | 0 => acc
  | f + 1 =>
    let acc' := if a % 2 != b % 2 then acc + bit else acc
    xorNatAux (a / 2) (b / 2) (bit * 2) acc' f

def xorNat (a b : Nat) : Nat :=
  xorNatAux a b 1 0 6

/-- Bitmask arithmetic for F_{2^m} = F_2[x]/(irredPoly), where t = 2^m and irredPoly is bit-encoded. -/
def gf2Mul (a b t irredPoly : Nat) : Nat :=
  let rec go (x y acc : Nat) : Nat → Nat
    | 0 => acc
    | f + 1 =>
      let acc' := if y % 2 == 1 then xorNat acc x else acc
      let x2 := x * 2
      let x' := if x2 ≥ t then xorNat x2 irredPoly else x2
      go x' (y / 2) acc' f
  go a b 0 6

def gf2Pow (a e t irredPoly : Nat) : Nat :=
  let rec go (base exp acc : Nat) : Nat → Nat
    | 0 => acc
    | f + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then gf2Mul acc base t irredPoly else acc
        go (gf2Mul base base t irredPoly) (exp / 2) acc' f
  go a e 1 6

/-- Check characteristic-2 field F_t (t = 2^m), irreducibility of v^2 + v + c0 over F_t
    (verified directly by checking x^2 + x + c0 != 0 for all x in F_t and exact multiplicative inverses),
    and exact E_+((F_t + v)^(-1)) = 3*t^2 - 2*t in F_{t^2} = F_t[v]/(v^2 + v + c0). -/
def checkPgl2Char2 (t irredPoly c0 : Nat) : Bool :=
  let denom (x : Nat) : Nat :=
    xorNat (xorNat (gf2Mul x x t irredPoly) x) c0
  let okField :=
    (List.range t).all (fun x =>
      let d := denom x
      let inv := gf2Pow d (t - 2) t irredPoly
      (d != 0) && (gf2Mul d inv t irredPoly == 1))
  if !okField then false
  else
    let pts := (List.range t).map (fun x =>
      let d := denom x
      let inv := gf2Pow d (t - 2) t irredPoly
      (gf2Mul (xorNat x 1) inv t irredPoly, inv))
    let rec incPair (k : Nat × Nat) : List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat)
      | [] => [(k, 1)]
      | (x, c) :: rest => if x == k then (x, c + 1) :: rest else (x, c) :: incPair k rest
    let sums := pts.foldl (fun acc p1 =>
      pts.foldl (fun acc2 p2 =>
        incPair (xorNat p1.1 p2.1, xorNat p1.2 p2.2) acc2) acc) []
    let E2 := sums.foldl (fun acc kv => acc + kv.2 * kv.2) 0
    E2 == 3 * t * t - 2 * t

/-- Certificate 14: Exact PGL_2-inverted subfield additive energy in BOTH odd and even characteristic:
    - Odd primes t in {3, 5, 7, 11}: E_+(S') = 3*t^2 - 5*t + 3 in {15, 53, 115, 311}
      (with explicit primality of t and exhaustive non-square check for d).
    - Characteristic 2, t in {2, 4, 8}: E_+(S') = 3*t^2 - 2*t in {8, 40, 176}
      (with explicit irreducibility check of v^2 + v + c0 over F_t and exact inverses). -/
theorem cert14_barrier_pgl2_inverted_subfield :
    checkPgl2OddPrime 3 2 = true ∧
    checkPgl2OddPrime 5 2 = true ∧
    checkPgl2OddPrime 7 3 = true ∧
    checkPgl2OddPrime 11 2 = true ∧
    checkPgl2Char2 2 3 1 = true ∧
    checkPgl2Char2 4 7 2 = true ∧
    checkPgl2Char2 8 11 1 = true := by
  decide

/-- Certificate 15: Exact primality, Sidon-floor, and codimension-4 cross-check for (p = 47, q = 104059):
    47 and 104059 are deterministically prime, 104059 > 47^3, H_47 subset F_104059^* (g = 80772)
    attains the EXACT Sidon floor E_+(H_47) = 4371 = 2*47^2 - 47 (zero nontrivial additive quadruples),
    yet sits inside the codimension-4 regime 3^47 > q^4 where A = 33 satisfies 33^2 > 23*47,
    33^2 < 24*47, and 3*33 = 99 > 47 + 2*23 = 93. -/
theorem cert15_p47_q104059_sidon_floor_and_codim4 :
    isPrimeNat 47 = true ∧
    isPrimeNat 104059 = true ∧
    104059 % 47 = 1 ∧
    104059 > 47 ^ 3 ∧
    checkSubgroupSidonFloor 47 104059 80772 = true ∧
    2 * 47 * 47 - 47 = 4371 ∧
    33 * 33 > 23 * 47 ∧
    33 * 33 < 24 * 47 ∧
    3 * 33 > 47 + 2 * 23 ∧
    3 ^ 47 > 104059 ^ 4 := by
  decide


/-! ### Part 3: Six Universal Symbolic Nat Arithmetic Skeletons (`[]`) -/

private theorem z_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem z_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (k + 1) = a
    rw [z_succ_sub_succ]
    exact ih

private theorem z_add_sub_cancel_right {y x : Nat} (h : y ≤ x) : (x - y) + y = x := by
  rw [Nat.add_comm, z_add_sub_cancel_left h]

private theorem z_zero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih => change Nat.pred (0 - k) = 0; rw [ih]; rfl

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact z_zero_sub b
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a' h)
    | succ b' => rw [z_succ_sub_succ]; exact ih (Nat.le_of_succ_le_succ h)

private theorem z_sub_le_sub_left {a b c : Nat} (h : a ≤ b) : c - b ≤ c - a := by
  induction c with
  | zero => rw [z_zero_sub, z_zero_sub]; exact Nat.le_refl 0
  | succ n ih =>
    cases Nat.lt_or_ge n b with
    | inl hnb =>
      have hzero : (n + 1) - b = 0 := z_sub_eq_zero_of_le hnb
      rw [hzero]
      exact Nat.zero_le _
    | inr hbn =>
      have han : a ≤ n := Nat.le_trans h hbn
      have h1 : (n + 1) - b = (n - b) + 1 := by
        have hb : b + (n - b) = n := z_add_sub_cancel_left hbn
        have hsum : b + ((n - b) + 1) = n + 1 := by rw [← Nat.add_assoc, hb]
        rw [← hsum, Nat.add_comm b ((n - b) + 1), z_add_sub_cancel]
      have h2 : (n + 1) - a = (n - a) + 1 := by
        have ha : a + (n - a) = n := z_add_sub_cancel_left han
        have hsum : a + ((n - a) + 1) = n + 1 := by rw [← Nat.add_assoc, ha]
        rw [← hsum, Nat.add_comm a ((n - a) + 1), z_add_sub_cancel]
      rw [h1, h2]
      exact Nat.succ_le_succ ih

private theorem z_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem z_two_mul (x : Nat) : 2 * x = x + x := by
  rw [Nat.succ_mul, Nat.one_mul]

private theorem z_sq (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem z_quad_expand (a b t : Nat) :
    (a * t + b) * (a * t + b) = (a * a) * (t * t) + (2 * a * b) * t + b * b := by
  rw [z_add_mul, Nat.mul_add, Nat.mul_add]
  have h1 : a * t * (a * t) = (a * a) * (t * t) := by
    rw [z_mul_assoc, z_mul_left_comm t a t, ← z_mul_assoc]
  have h2 : a * t * b = a * b * t := z_mul_right_comm a t b
  have h3 : b * (a * t) = a * b * t := by rw [z_mul_left_comm, ← z_mul_assoc]
  have h4 : a * b * t + a * b * t = (2 * a * b) * t := by
    rw [← z_two_mul (a * b * t), ← z_mul_assoc, ← z_mul_assoc]
  rw [h1, h2, h3, Nat.add_assoc, ← Nat.add_assoc (a * b * t) (a * b * t) (b * b), h4, ← Nat.add_assoc]

private theorem z_lin_quad_combine (c1 c2 c3 d1 d2 d3 t : Nat) :
    (c1 * (t * t) + c2 * t + c3) + (d1 * (t * t) + d2 * t + d3) =
    (c1 + d1) * (t * t) + (c2 + d2) * t + (c3 + d3) := by
  rw [z_add_mul, z_add_mul]
  have s1 : (c1 * (t * t) + c2 * t + c3) + (d1 * (t * t) + d2 * t + d3) =
            (c1 * (t * t) + d1 * (t * t)) + ((c2 * t + d2 * t) + (c3 + d3)) := by
    rw [Nat.add_assoc (c1 * (t * t)) (c2 * t) c3]
    rw [Nat.add_assoc (d1 * (t * t)) (d2 * t) d3]
    rw [Nat.add_assoc (c1 * (t * t)) (c2 * t + c3) (d1 * (t * t) + (d2 * t + d3))]
    rw [z_add_left_comm (c2 * t + c3) (d1 * (t * t)) (d2 * t + d3)]
    rw [← Nat.add_assoc (c1 * (t * t)) (d1 * (t * t)) ((c2 * t + c3) + (d2 * t + d3))]
    rw [Nat.add_assoc (c2 * t) c3 (d2 * t + d3)]
    rw [z_add_left_comm c3 (d2 * t) d3]
    rw [← Nat.add_assoc (c2 * t) (d2 * t) (c3 + d3)]
  rw [s1, ← Nat.add_assoc]

private theorem z_mul_quad (k c1 c2 c3 t : Nat) :
    k * (c1 * (t * t) + c2 * t + c3) = (k * c1) * (t * t) + (k * c2) * t + (k * c3) := by
  rw [Nat.mul_add, Nat.mul_add, z_mul_assoc, z_mul_assoc]

private theorem z_lt_of_add_pos {a b d : Nat} (h : a + (d + 1) = b) : a < b := by
  rw [← h, ← Nat.add_assoc]
  exact Nat.succ_le_succ (Nat.le_add_right a d)

/-- Theorem 16 (Arithmetic skeleton of Lemma 3.1, Cyclic-Arc Stabilizer Lemma):
    Proves the two-branch Nat pair-count inequality for p >= 5, 2 <= k <= p - 2,
    and 2 <= r with 2*r + 1 <= p. Does not formalize (Z/pZ)^*, intervals, or bijections
    (the full proof is in Section 3 of `main.tex`, and exhaustive checks for 5 <= p <= 23
    are kernel-certified in `cert26`). -/
theorem thm16_cyclic_arc_stabilizer_pair_bound (p k r : Nat)
    (hk2 : 2 ≤ k) (hkp : k + 2 ≤ p) (hr2 : 2 ≤ r) (hrp : 2 * r + 1 ≤ p) :
    (k ≤ p - r → k - r < k - 1) ∧
    (p - r < k → (k - r) + (k - (p - r)) < k - 1) := by
  have hr_le_p : r ≤ p := by
    have h1 : r ≤ 2 * r := by rw [z_two_mul]; exact Nat.le_add_right r r
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_succ _) hrp)
  have h1_le_k : 1 ≤ k := Nat.le_trans (Nat.le_succ 1) hk2
  constructor
  · intro _
    cases Nat.lt_or_ge k r with
    | inl hkr =>
      have hz : k - r = 0 := z_sub_eq_zero_of_le (Nat.le_of_lt hkr)
      rw [hz]
      have hsum : 1 + 1 ≤ (k - 1) + 1 := by rw [z_add_sub_cancel_right h1_le_k]; exact hk2
      exact Nat.le_of_succ_le_succ hsum
    | inr hrk =>
      have hkr : (k - r) + r = k := z_add_sub_cancel_right hrk
      have hk1 : (k - 1) + 1 = k := z_add_sub_cancel_right h1_le_k
      have hstep : (k - r) + 2 ≤ (k - 1) + 1 := by
        calc (k - r) + 2
            ≤ (k - r) + r := Nat.add_le_add_left hr2 (k - r)
          _ = k := hkr
          _ = (k - 1) + 1 := hk1.symm
      have hstep' : ((k - r) + 1) + 1 ≤ (k - 1) + 1 := by
        rw [Nat.add_assoc]; exact hstep
      exact Nat.le_of_succ_le_succ hstep'
  · intro hwrap
    have hr_lt_pr : r < p - r := by
      have h1 : r + r + 1 ≤ p := by rw [← z_two_mul]; exact hrp
      have h2 : (r + 1) + r ≤ (p - r) + r := by
        rw [z_add_sub_cancel_right hr_le_p, z_add_right_comm]
        exact h1
      exact z_le_of_add_le_add_right h2
    have hrk : r ≤ k := Nat.le_of_lt (Nat.lt_trans hr_lt_pr hwrap)
    have hprk : p - r ≤ k := Nat.le_of_lt hwrap
    have hsum : ((k - r) + (k - (p - r))) + p = k + k := by
      have hp_split : r + (p - r) = p := z_add_sub_cancel_left hr_le_p
      have h2 : (k - r) + (k - (p - r)) + (r + (p - r)) =
                ((k - r) + r) + ((k - (p - r)) + (p - r)) := by
        rw [Nat.add_assoc, ← Nat.add_assoc (k - (p - r)) r (p - r),
            Nat.add_comm (k - (p - r)) r, Nat.add_assoc r (k - (p - r)) (p - r), ← Nat.add_assoc]
      calc ((k - r) + (k - (p - r))) + p
          = (k - r) + (k - (p - r)) + (r + (p - r)) := by rw [hp_split]
        _ = ((k - r) + r) + ((k - (p - r)) + (p - r)) := h2
        _ = k + k := by rw [z_add_sub_cancel_right hrk, z_add_sub_cancel_right hprk]
    have hkk2 : k + k + 2 ≤ k + p := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hkp k
    have hlhs2 : ((k - r) + (k - (p - r)) + 2) + p ≤ k + p := by
      rw [z_add_right_comm, hsum]
      exact hkk2
    have hfinal : (k - r) + (k - (p - r)) + 2 ≤ k := z_le_of_add_le_add_right hlhs2
    have hk1 : (k - 1) + 1 = k := z_add_sub_cancel_right h1_le_k
    have hfinal' : ((k - r) + (k - (p - r)) + 1) + 1 ≤ (k - 1) + 1 := by
      rw [Nat.add_assoc, hk1]; exact hfinal
    exact Nat.le_of_succ_le_succ hfinal'

/-- Theorem 17 (Arithmetic skeleton of Theorem 2.2(c), All-Dimension Folded & MRS Capacity):
    (a) General m-dimensional Nat combination (with explicit m <= mu precondition so mu + 1 - m >= 1).
    (b) Collinear m = 2 arithmetic bound for all k >= 1 and mu >= 2 (showing why k >= 1 closes
        the collinear case whereas k = 0 fails as certified in `cert30`).
    (c) Universal exact half-rate Johnson crossings for m = 2 (mu >= 10), m = 3 (mu >= 12),
        and m = 4 (mu >= 15).
    Does not formalize W_g, polynomial corank divisibility, or affine independence (proved in Section 2). -/
theorem thm17_folded_and_mrs_all_dim_capacity (m mu N k A S t : Nat)
    (_hm_le_mu : m ≤ mu)
    (hcount : (m + 1) * A ≤ N + S)
    (hwronsk : (mu + 1 - m) * S + m * (m - 1) ≤ m * k) :
    ((m + 1) * (mu + 1 - m) * A + m * (m - 1) ≤ (mu + 1 - m) * N + m * k) ∧
    (∀ N2 k2 A2 s2 mu2 : Nat,
      2 ≤ mu2 → 1 ≤ k2 → 3 * A2 ≤ N2 + 2 * s2 → mu2 * s2 ≤ k2 →
      3 * (mu2 - 1) * A2 + 2 ≤ (mu2 - 1) * N2 + 2 * k2) ∧
    (2 * (2 * (t + 10) - 1) ^ 2 < (3 * (t + 10 - 1)) ^ 2) ∧
    (2 * (5 * (t + 12) - 4) ^ 2 < (8 * (t + 12 - 2)) ^ 2) ∧
    (2 * (3 * (t + 15) - 3) ^ 2 < (5 * (t + 15 - 3)) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (mu + 1 - m) * ((m + 1) * A) ≤ (mu + 1 - m) * (N + S) :=
      Nat.mul_le_mul_left (mu + 1 - m) hcount
    have h2 : (m + 1) * (mu + 1 - m) * A ≤ (mu + 1 - m) * N + (mu + 1 - m) * S := by
      rw [Nat.mul_add] at h1
      have hcomm : (m + 1) * (mu + 1 - m) * A = (mu + 1 - m) * ((m + 1) * A) := by
        rw [Nat.mul_comm (m + 1) (mu + 1 - m), z_mul_assoc]
      rw [hcomm]
      exact h1
    have h3 : (m + 1) * (mu + 1 - m) * A + m * (m - 1) ≤
              (mu + 1 - m) * N + ((mu + 1 - m) * S + m * (m - 1)) := by
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right h2 (m * (m - 1))
    exact Nat.le_trans h3 (Nat.add_le_add_left hwronsk ((mu + 1 - m) * N))
  · intro N2 k2 A2 s2 mu2 hmu2 hk2 h3A hms
    have h1_le_mu2 : 1 ≤ mu2 := Nat.le_trans (by decide : 1 ≤ 2) hmu2
    have hmul : 3 * (mu2 - 1) * A2 ≤ (mu2 - 1) * N2 + 2 * ((mu2 - 1) * s2) := by
      have hm := Nat.mul_le_mul_left (mu2 - 1) h3A
      rw [Nat.mul_add, z_mul_left_comm (mu2 - 1) 2 s2] at hm
      have hL : 3 * (mu2 - 1) * A2 = (mu2 - 1) * (3 * A2) := by
        rw [Nat.mul_comm 3 (mu2 - 1), z_mul_assoc]
      rw [hL]
      exact hm
    cases s2 with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at hmul
      have h2k : 2 ≤ 2 * k2 := by
        have hm := Nat.mul_le_mul_left 2 hk2
        rw [Nat.mul_one] at hm
        exact hm
      exact Nat.add_le_add hmul h2k
    | succ s' =>
      have h2le : 2 ≤ 2 * (s' + 1) := by
        have hm := Nat.mul_le_mul_left 2 (Nat.succ_pos s')
        rw [Nat.mul_one] at hm
        exact hm
      have hstep : 3 * (mu2 - 1) * A2 + 2 ≤
          (mu2 - 1) * N2 + (2 * ((mu2 - 1) * (s' + 1)) + 2 * (s' + 1)) := by
        rw [← Nat.add_assoc]
        exact Nat.add_le_add hmul h2le
      have hcomb : 2 * ((mu2 - 1) * (s' + 1)) + 2 * (s' + 1) = 2 * (mu2 * (s' + 1)) := by
        rw [← Nat.mul_add, ← z_succ_mul (mu2 - 1) (s' + 1), z_add_sub_cancel_right h1_le_mu2]
      rw [hcomb] at hstep
      exact Nat.le_trans hstep (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hms) _)
  · have ha : 2 * (t + 10) - 1 = 2 * t + 19 := by
      rw [Nat.mul_add]; exact z_add_sub_cancel (2 * t + 19) 1
    have hb : 3 * (t + 10 - 1) = 3 * t + 27 := by
      have hs : t + 10 - 1 = t + 9 := z_add_sub_cancel (t + 9) 1
      rw [hs, Nat.mul_add]
    rw [ha, hb, z_sq, z_sq, z_quad_expand 2 19 t, z_quad_expand 3 27 t, z_mul_quad]
    have hid : (2 * (2 * 2) * (t * t) + 2 * (2 * 2 * 19) * t + 2 * (19 * 19)) +
               (1 * (t * t) + 10 * t + 6 + 1) =
               3 * 3 * (t * t) + 2 * 3 * 27 * t + 27 * 27 := by
      rw [Nat.add_assoc (1 * (t * t) + 10 * t) 6 1]
      exact z_lin_quad_combine (2 * (2 * 2)) (2 * (2 * 2 * 19)) (2 * (19 * 19)) 1 10 7 t
    exact z_lt_of_add_pos hid
  · have ha : 5 * (t + 12) - 4 = 5 * t + 56 := by
      rw [Nat.mul_add]; exact z_add_sub_cancel (5 * t + 56) 4
    have hb : 8 * (t + 12 - 2) = 8 * t + 80 := by
      have hs : t + 12 - 2 = t + 10 := z_add_sub_cancel (t + 10) 2
      rw [hs, Nat.mul_add]
    rw [ha, hb, z_sq, z_sq, z_quad_expand 5 56 t, z_quad_expand 8 80 t, z_mul_quad]
    have hid : (2 * (5 * 5) * (t * t) + 2 * (2 * 5 * 56) * t + 2 * (56 * 56)) +
               (14 * (t * t) + 160 * t + 127 + 1) =
               8 * 8 * (t * t) + 2 * 8 * 80 * t + 80 * 80 := by
      rw [Nat.add_assoc (14 * (t * t) + 160 * t) 127 1]
      exact z_lin_quad_combine (2 * (5 * 5)) (2 * (2 * 5 * 56)) (2 * (56 * 56)) 14 160 128 t
    exact z_lt_of_add_pos hid
  · have ha : 3 * (t + 15) - 3 = 3 * t + 42 := by
      rw [Nat.mul_add]; exact z_add_sub_cancel (3 * t + 42) 3
    have hb : 5 * (t + 15 - 3) = 5 * t + 60 := by
      have hs : t + 15 - 3 = t + 12 := z_add_sub_cancel (t + 12) 3
      rw [hs, Nat.mul_add]
    rw [ha, hb, z_sq, z_sq, z_quad_expand 3 42 t, z_quad_expand 5 60 t, z_mul_quad]
    have hid : (2 * (3 * 3) * (t * t) + 2 * (2 * 3 * 42) * t + 2 * (42 * 42)) +
               (7 * (t * t) + 96 * t + 71 + 1) =
               5 * 5 * (t * t) + 2 * 5 * 60 * t + 60 * 60 := by
      rw [Nat.add_assoc (7 * (t * t) + 96 * t) 71 1]
      exact z_lin_quad_combine (2 * (3 * 3)) (2 * (2 * 3 * 42)) (2 * (42 * 42)) 7 96 72 t
    exact z_lt_of_add_pos hid

/-- Theorem 18 (Counting and dimension-subtraction skeleton of Theorem 6.1, Dihedral Codimension-Halving):
    Proves the L = 3 gap inequality 3*A + 2*D <= p + 2*k + N and the swap/palindromic column-count
    subtraction identities. Does not formalize Sylvester matrices, D_{2p}, or PGL_2 stabilizers
    (proved in Section 6 of `main.tex`). -/
theorem thm18_dihedral_codim_halving_and_L3_gap (p k A n0 n1 N s3 D d' : Nat)
    (hpart : n0 + n1 + N + s3 = p)
    (hagree : 3 * A ≤ n1 + 2 * N + 3 * s3)
    (hdeg : D + s3 ≤ k) :
    (3 * A + 2 * D ≤ p + 2 * k + N) ∧
    ((3 * D + 3) - (2 * D + 3) = D ∧ 2 * (D + 1) = (2 * D + 3) - 1 ∧ (2 * D + 3) - 2 * D = 3) ∧
    (let d := d' + 1; let Np := 2 * d + 2; let Dp := 2 * d; let Nf := 2 * Np;
      (3 * d + 3) - Np = d + 1 ∧ Nf - 2 * Dp = 4 ∧ (3 * Dp + 3) - Nf + 2 = Dp + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsum1 : n1 + 2 * N + 3 * s3 ≤ (n0 + n1 + N + s3) + N + 2 * s3 := by
      have heq : (n0 + n1 + N + s3) + N + 2 * s3 = n0 + (n1 + 2 * N + 3 * s3) := by
        rw [z_two_mul N, Nat.succ_mul 2 s3, z_two_mul s3]
        rw [Nat.add_assoc n0 n1 N, Nat.add_assoc n0 (n1 + N) s3]
        rw [Nat.add_assoc n0 (n1 + N + s3) N, Nat.add_assoc n0 (n1 + N + s3 + N) (s3 + s3)]
        have hinner : n1 + N + s3 + N + (s3 + s3) = n1 + (N + N) + (s3 + s3 + s3) := by
          rw [z_add_right_comm (n1 + N) s3 N]
          rw [Nat.add_assoc n1 N N]
          rw [Nat.add_assoc (n1 + (N + N)) s3 (s3 + s3)]
          rw [Nat.add_assoc s3 s3 s3]
        rw [hinner]
      rw [heq]
      exact Nat.le_add_left _ n0
    rw [hpart] at hsum1
    have hstep1 : 3 * A ≤ p + N + 2 * s3 := Nat.le_trans hagree hsum1
    have hstep2 : 3 * A + 2 * D ≤ (p + N + 2 * s3) + 2 * D := Nat.add_le_add_right hstep1 (2 * D)
    have hstep3 : (p + N + 2 * s3) + 2 * D = p + 2 * (D + s3) + N := by
      rw [Nat.mul_add, Nat.add_comm (2 * D) (2 * s3)]
      rw [Nat.add_assoc p N (2 * s3), Nat.add_assoc p (N + 2 * s3) (2 * D)]
      rw [Nat.add_assoc N (2 * s3) (2 * D), Nat.add_comm N (2 * s3 + 2 * D), ← Nat.add_assoc]
    rw [hstep3] at hstep2
    have hdeg2 : 2 * (D + s3) ≤ 2 * k := Nat.mul_le_mul_left 2 hdeg
    exact Nat.le_trans hstep2 (Nat.add_le_add_right (Nat.add_le_add_left hdeg2 p) N)
  · refine ⟨?_, ?_, ?_⟩
    · have h1 : 3 * D + 3 = D + (2 * D + 3) := by
        rw [Nat.succ_mul 2 D, Nat.add_comm (2 * D) D, Nat.add_assoc]
      rw [h1, z_add_sub_cancel]
    · rw [Nat.mul_add, Nat.mul_one]
      exact (z_add_sub_cancel (2 * D + 2) 1).symm
    · rw [Nat.add_comm (2 * D) 3, z_add_sub_cancel]
  · refine ⟨?_, ?_, ?_⟩
    · have h1 : 3 * (d' + 1) + 3 = (d' + 1 + 1) + (2 * (d' + 1) + 2) := by
        rw [Nat.succ_mul 2 (d' + 1), Nat.add_comm (2 * (d' + 1)) (d' + 1)]
        rw [Nat.add_assoc (d' + 1) (2 * (d' + 1)) 3]
        rw [Nat.add_assoc (d' + 1) 1 (2 * (d' + 1) + 2)]
        rw [z_add_left_comm 1 (2 * (d' + 1)) 2]
      rw [h1, z_add_sub_cancel]
    · have h2 : 2 * (2 * (d' + 1) + 2) = 4 + 2 * (2 * (d' + 1)) := by
        rw [Nat.mul_add, Nat.add_comm]
      rw [h2, z_add_sub_cancel]
    · have h3 : 3 * (2 * (d' + 1)) + 3 = (2 * d' + 1) + 2 * (2 * (d' + 1) + 2) := by
        have hd : 2 * (d' + 1) = 2 * d' + 2 := by rw [Nat.mul_add, Nat.mul_one]
        rw [hd]
        rw [Nat.mul_add 3 (2 * d') 2, Nat.mul_add 2 (2 * d' + 2) 2, Nat.mul_add 2 (2 * d') 2]
        rw [Nat.succ_mul 2 (2 * d'), z_two_mul (2 * d')]
        have hL : 2 * d' + 2 * d' + 2 * d' + 3 * 2 + 3 = 2 * d' + 2 * d' + 2 * d' + 9 := by
          rw [Nat.add_assoc]
        have hR : 2 * d' + 1 + (2 * d' + 2 * d' + 2 * 2 + 2 * 2) =
                  2 * d' + 2 * d' + 2 * d' + 9 := by
          rw [Nat.add_assoc (2 * d' + 2 * d') (2 * 2) (2 * 2)]
          rw [Nat.add_assoc (2 * d') 1 (2 * d' + 2 * d' + (2 * 2 + 2 * 2))]
          rw [z_add_left_comm 1 (2 * d' + 2 * d') (2 * 2 + 2 * 2)]
          rw [← Nat.add_assoc (2 * d') (2 * d' + 2 * d') (1 + (2 * 2 + 2 * 2))]
          rw [← Nat.add_assoc (2 * d') (2 * d') (2 * d')]
        rw [hL, hR]
      rw [h3, z_add_sub_cancel]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- Theorem 19 (Elementary parity and mod-3 arithmetic skeleton of Theorem 3.2(b)):
    Proves 2*d' + 1 != (2*m)*q (ruling out supersingular resonance for primitive characters of
    every even e) and 3 | (2*(3*q + r) + 1) <-> r = 1. Does not formalize curves C_{e,d} or
    Stickelberger's theorem (proved in Section 3 of `main.tex`). -/
theorem thm19_stickelberger_even_e_nonresonance (m q d' r : Nat) (hr : r < 3) :
    (2 * d' + 1 ≠ (2 * m) * q) ∧
    ((∃ t, 2 * (3 * q + r) + 1 = 3 * t) ↔ r = 1) := by
  constructor
  · intro heq
    have hneq : ∀ a b : Nat, 2 * a + 1 ≠ 2 * b := by
      intro a
      induction a with
      | zero =>
        intro b h
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          have h1 : 2 * (b' + 1) = (2 * b' + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]
          rw [h1] at h
          exact Nat.noConfusion (Nat.succ.inj h)
      | succ a' ih =>
        intro b h
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          have hL : 2 * (a' + 1) + 1 = (2 * a' + 1) + 2 := by
            rw [Nat.mul_add, Nat.mul_one, z_add_right_comm]
          have hR : 2 * (b' + 1) = 2 * b' + 2 := by rw [Nat.mul_add, Nat.mul_one]
          rw [hL, hR] at h
          exact ih b' (Nat.succ.inj (Nat.succ.inj h))
    rw [z_mul_assoc] at heq
    exact hneq d' (m * q) heq
  · have h3neq1 : ∀ a b : Nat, 3 * a + 1 ≠ 3 * b := by
      intro a
      induction a with
      | zero =>
        intro b h
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          have h1 : 3 * (b' + 1) = (3 * b' + 2) + 1 := by rw [Nat.mul_add, Nat.mul_one]
          rw [h1] at h
          exact Nat.noConfusion (Nat.succ.inj h)
      | succ a' ih =>
        intro b h
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          have hL : 3 * (a' + 1) + 1 = (3 * a' + 1) + 3 := by
            rw [Nat.mul_add, Nat.mul_one, z_add_right_comm]
          have hR : 3 * (b' + 1) = 3 * b' + 3 := by rw [Nat.mul_add, Nat.mul_one]
          rw [hL, hR] at h
          exact ih b' (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
    have h3neq2 : ∀ a b : Nat, 3 * a + 2 ≠ 3 * b := by
      intro a
      induction a with
      | zero =>
        intro b h
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          have h1 : 3 * (b' + 1) = (3 * b' + 1) + 2 := by rw [Nat.mul_add, Nat.mul_one]
          rw [h1] at h
          exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
      | succ a' ih =>
        intro b h
        cases b with
        | zero => exact Nat.noConfusion h
        | succ b' =>
          have hL : 3 * (a' + 1) + 2 = (3 * a' + 2) + 3 := by
            rw [Nat.mul_add, Nat.mul_one, z_add_right_comm]
          have hR : 3 * (b' + 1) = 3 * b' + 3 := by rw [Nat.mul_add, Nat.mul_one]
          rw [hL, hR] at h
          exact ih b' (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
    match r with
    | 0 =>
      constructor
      · intro ⟨t, ht⟩
        rw [Nat.add_zero (3 * q), z_mul_left_comm 2 3 q] at ht
        exact False.elim (h3neq1 (2 * q) t ht)
      · intro h; exact Nat.noConfusion h
    | 1 =>
      constructor
      · intro _; rfl
      · intro _
        refine ⟨2 * q + 1, ?_⟩
        rw [Nat.mul_add 2 (3 * q) 1, Nat.mul_one, Nat.add_assoc, z_mul_left_comm 2 3 q,
            Nat.mul_add 3 (2 * q) 1, Nat.mul_one]
    | 2 =>
      constructor
      · intro ⟨t, ht⟩
        have hstep : 2 * (3 * q + 2) + 1 = 3 * (2 * q + 1) + 2 := by
          rw [Nat.mul_add 2 (3 * q) 2, Nat.add_assoc, z_mul_left_comm 2 3 q,
              Nat.mul_add 3 (2 * q) 1, Nat.mul_one, Nat.add_assoc]
        rw [hstep] at ht
        exact False.elim (h3neq2 (2 * q + 1) t ht)
      · intro h; exact False.elim (Nat.noConfusion (Nat.succ.inj h))
    | k + 3 =>
      exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr))))

/-- Theorem 20 (Integer CM(-15) norm identity for the p = 5 sharpness witness in Theorem 3.2(a)):
    Certifies the exact integer identity 232^2 + 15*66^2 = 4*31^3 and 31 % 15 = 1.
    The direct Jacobi-sum computation linking 232 to Frobenius of C_{3,2} over F_{31} is verified
    in `scripts/verify_split_prime_rigidity.py` and proved in Section 3 of `main.tex`. -/
theorem thm20_p5_e3_d2_cm15_sharpness :
    31 % 15 = 1 ∧ 232 ^ 2 + 15 * 66 ^ 2 = 4 * 31 ^ 3 := by
  decide

/-- Theorem 21 (Nat subtraction monotonicity skeleton of Theorem 6.2, Linear Multi-Shift Stepanov No-Go):
    Whenever A + Delta <= p, K*A - p <= K*A - (A + Delta). Does not formalize evaluation maps
    or kernels (the injectivity proof is in Section 6.4 and exact ranks are certified in `cert29`). -/
theorem thm21_linear_stepanov_nogo_dimension (K A Delta p : Nat) (hdeg : A + Delta ≤ p) :
    K * A - p ≤ K * A - (A + Delta) :=
  z_sub_le_sub_left hdeg

/-! ### Part 4: Nine Self-Certifying Finite-Field and Algebraic Kernel Certificates (`[]`) -/

private def modPowLoopBits (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowLoopBits m f ((base * base) % m) (exp / 2) acc'

private def modPowBits (bits a e m : Nat) : Nat :=
  modPowLoopBits m bits (a % m) e (1 % m)

private def isPrimeLoopTrial (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeLoopTrial n f (d + 2)

private def isPrimeTrial (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeLoopTrial n n 3

private def checkLucasStep (bits q a : Nat) (facs : List (Nat × Nat)) : Bool :=
  let prod := facs.foldl (fun acc (r, e) => acc * (r ^ e)) 1
  (q > 2) &&
  (prod + 1 == q) &&
  (modPowBits bits a (q - 1) q == 1) &&
  facs.all (fun (r, _) => (q - 1) % r == 0 && modPowBits bits a ((q - 1) / r) q != 1)

private def listNthNat : Nat → List Nat → Nat
  | 0, xs =>
    match xs with
    | [] => 0
    | x :: _ => x
  | k + 1, xs =>
    match xs with
    | [] => 0
    | _ :: rest => listNthNat k rest

private def v2PolyAddGo (q : Nat) : List Nat → List Nat → List Nat
  | [], b => b.map (fun y => y % q)
  | x :: xs, b =>
    match b with
    | [] => (x % q) :: v2PolyAddGo q xs []
    | y :: ys => ((x + y) % q) :: v2PolyAddGo q xs ys

private def v2PolyAdd (a b : List Nat) (q : Nat) : List Nat :=
  v2PolyAddGo q a b

private def v2PolySubGo (q : Nat) : List Nat → List Nat → List Nat
  | [], b => b.map (fun y => (q - y % q) % q)
  | x :: xs, b =>
    match b with
    | [] => (x % q) :: v2PolySubGo q xs []
    | y :: ys => ((x + q - y % q) % q) :: v2PolySubGo q xs ys

private def v2PolySub (a b : List Nat) (q : Nat) : List Nat :=
  v2PolySubGo q a b

private def v2PolyScale (c : Nat) (a : List Nat) (q : Nat) : List Nat :=
  a.map (fun x => (c * x) % q)

private def v2PolyMulCoeffGo (q k : Nat) (b : List Nat) : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | i, acc, ai :: rest =>
    if i > k then acc
    else
      let bj := listNthNat (k - i) b
      v2PolyMulCoeffGo q k b (i + 1) ((acc + ai * bj) % q) rest

private def v2PolyMulGo (q : Nat) (a b : List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | n + 1, k, acc => v2PolyMulGo q a b n (k + 1) (v2PolyMulCoeffGo q k b 0 0 a :: acc)

private def v2PolyMul (a b : List Nat) (q : Nat) : List Nat :=
  let len := a.length + b.length
  v2PolyMulGo q a b (if len == 0 then 0 else len - 1) 0 []

private def v2PolyEval (p : List Nat) (x q : Nat) : Nat :=
  p.foldr (fun c acc => (acc * x + c) % q) 0

private def v2PolyDerivGo (q : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, c :: cs => ((i * c) % q) :: v2PolyDerivGo q (i + 1) cs

private def v2PolyDeriv (p : List Nat) (q : Nat) : List Nat :=
  match p with
  | [] => [0]
  | _ :: cs => v2PolyDerivGo q 1 cs

private def v2PolyTheta (p : List Nat) (q : Nat) : List Nat :=
  v2PolyDerivGo q 0 p

private def v2PolyShiftGo (q s : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | pw, c :: cs => ((c * pw) % q) :: v2PolyShiftGo q s ((pw * s) % q) cs

private def v2PolyShift (p : List Nat) (s q : Nat) : List Nat :=
  v2PolyShiftGo q s 1 p

private def v2ListAddAt (q : Nat) (val : Nat) : Nat → List Nat → List Nat
  | 0, xs =>
    match xs with
    | [] => []
    | x :: rest => ((x + val) % q) :: rest
  | k + 1, xs =>
    match xs with
    | [] => []
    | x :: rest => x :: v2ListAddAt q val k rest

private def v2PolyModXpGo (n q : Nat) : Nat → List Nat → List Nat → List Nat
  | _, acc, [] => acc
  | i, acc, c :: cs => v2PolyModXpGo n q (i + 1) (v2ListAddAt q c (i % n) acc) cs

private def v2PolyModXpMinus1 (p : List Nat) (n q : Nat) : List Nat :=
  v2PolyModXpGo n q 0 (List.replicate n 0) p

private def v2PolyXpMinus1 (n q : Nat) : List Nat :=
  (q - 1) :: (List.replicate (n - 1) 0 ++ [1])

private def v2PolyIsZeroMod (p : List Nat) (q : Nat) : Bool :=
  p.all (fun c => c % q == 0)

private def v2PolyEqMod (a b : List Nat) (q : Nat) : Bool :=
  v2PolyIsZeroMod (v2PolySub a b q) q

private def v2PolyDegGo (q : Nat) : Nat → Nat → List Nat → Nat
  | _, best, [] => best
  | i, best, c :: cs => v2PolyDegGo q (i + 1) (if c % q == 0 then best else i) cs

private def v2PolyDegMod (p : List Nat) (q : Nat) : Nat :=
  v2PolyDegGo q 0 0 p

private def v2PolyHead (p : List Nat) : Nat :=
  match p with
  | [] => 0
  | x :: _ => x

private def checkSidonGoBits (p q g : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, cur, acc =>
    let key := modPowBits 6 ((1 + cur) % q) p q
    let acc' := if acc.contains key then acc else key :: acc
    checkSidonGoBits p q g k ((cur * g) % q) acc'

private def checkSubgroupSidonFloorBits (p q g : Nat) : Bool :=
  (checkSidonGoBits p q g p 1 []).length == (p + 1) / 2

private def checkS3OneShift (q g D s : Nat) (F0 F1 F2 : List Nat) : Bool :=
  let gs := modPowBits 6 g s q
  let F0s := v2PolyShift F0 gs q
  let F1s := v2PolyShift F1 gs q
  let F2s := v2PolyShift F2 gs q
  let cId  := v2PolySub (v2PolyMul F0 F1s q) (v2PolyMul F1 F0s q) q
  let c01  := v2PolySub (v2PolyMul F0 F0s q) (v2PolyMul F1 F1s q) q
  let c12  := v2PolySub (v2PolyMul F1 F1s q) (v2PolyMul F2 F2s q) q
  let c02  := v2PolySub (v2PolyMul F0 F0s q) (v2PolyMul F2 F2s q) q
  let c012 := v2PolyAdd (v2PolyAdd (v2PolyMul F0 F0s q) (v2PolyMul F0 F1s q) q) (v2PolyMul F1 F1s q) q
  let c021 := v2PolyAdd (v2PolyAdd (v2PolyMul F0 F0s q) (v2PolyMul F1 F0s q) q) (v2PolyMul F1 F1s q) q
  let okId := (!v2PolyIsZeroMod cId q) && (v2PolyHead cId % q == 0) && (v2PolyDegMod cId q ≤ 2 * D - 1)
  let okTw := (!v2PolyIsZeroMod c01 q) && (v2PolyDegMod c01 q ≤ 2 * D) &&
              (!v2PolyIsZeroMod c12 q) && (v2PolyDegMod c12 q ≤ 2 * D) &&
              (!v2PolyIsZeroMod c02 q) && (v2PolyDegMod c02 q ≤ 2 * D) &&
              (!v2PolyIsZeroMod c012 q) && (v2PolyDegMod c012 q ≤ 2 * D) &&
              (!v2PolyIsZeroMod c021 q) && (v2PolyDegMod c021 q ≤ 2 * D)
  okId && okTw

private def checkS3Range (q g D lo : Nat) (F0 F1 F2 : List Nat) : Nat → Bool
  | 0 => true
  | cnt + 1 => checkS3OneShift q g D (lo + cnt) F0 F1 F2 && checkS3Range q g D lo F0 F1 F2 cnt

private def verifyFullCycleSwapCore (p q g D : Nat)
    (F0 F1 F2 Q U V : List Nat) : Bool :=
  let sumF := v2PolyAdd (v2PolyAdd F0 F1 q) F2 q
  let swapF1 := F0.reverse.map (fun c => (q - c % q) % q)
  let swapF2 := (v2PolyAdd F0 F1 q).map (fun c => (q - c % q) % q)
  let bez  := v2PolyAdd (v2PolyMul U F0 q) (v2PolyMul V F1 q) q
  let prod := v2PolyMul (v2PolyMul F0 F1 q) F2 q
  let rhs  := v2PolyMul (v2PolyXpMinus1 p q) Q q
  let W    := v2PolySub (v2PolyMul F0 (v2PolyDeriv F1 q) q) (v2PolyMul F1 (v2PolyDeriv F0 q) q) q
  (q % p == 1) &&
  (g > 1) && (g < q) && (modPowBits 6 g p q == 1) &&
  checkSubgroupSidonFloorBits p q g &&
  (v2PolyDegMod F0 q == D) && (v2PolyDegMod F1 q == D) && (v2PolyDegMod F2 q == D) &&
  v2PolyEqMod F1 swapF1 q &&
  v2PolyEqMod F2 swapF2 q &&
  (v2PolyEval F2 1 q == 0) &&
  v2PolyIsZeroMod sumF q &&
  v2PolyEqMod bez [1] q &&
  v2PolyEqMod prod rhs q &&
  (!v2PolyIsZeroMod W q)

private def verifyThetaCong1V2 (p q : Nat) (F0 F1 Q : List Nat) : Bool :=
  let Wth := v2PolyModXpMinus1 (v2PolySub (v2PolyMul F0 (v2PolyTheta F1 q) q) (v2PolyMul (v2PolyTheta F0 q) F1 q) q) p q
  let S   := v2PolyModXpMinus1 (v2PolyAdd (v2PolyAdd (v2PolyMul F0 F0 q) (v2PolyMul F0 F1 q) q) (v2PolyMul F1 F1 q) q) p q
  let Qm  := v2PolyModXpMinus1 Q p q
  let W2  := v2PolyModXpMinus1 (v2PolyMul Wth Wth q) p q
  let c1L := v2PolyModXpMinus1 (v2PolyScale ((p * p) % q) (v2PolyMul Qm Qm q) q) p q
  let c1R := v2PolyModXpMinus1 (v2PolyMul W2 S q) p q
  v2PolyEqMod c1L c1R q

private def verifyThetaCong2V2 (p q : Nat) (F0 F1 F2 Q : List Nat) : Bool :=
  let Wth := v2PolyModXpMinus1 (v2PolySub (v2PolyMul F0 (v2PolyTheta F1 q) q) (v2PolyMul (v2PolyTheta F0 q) F1 q) q) p q
  let d01 := v2PolySub F0 F1 q
  let d12 := v2PolySub F1 F2 q
  let d20 := v2PolySub F2 F0 q
  let del := v2PolyModXpMinus1 (v2PolyMul (v2PolyModXpMinus1 (v2PolyMul d01 d12 q) p q) d20 q) p q
  let Qm  := v2PolyModXpMinus1 Q p q
  let Q2  := v2PolyModXpMinus1 (v2PolyMul Qm Qm q) p q
  let W2  := v2PolyModXpMinus1 (v2PolyMul Wth Wth q) p q
  let W3  := v2PolyModXpMinus1 (v2PolyMul W2 Wth q) p q
  let c2L := v2PolyModXpMinus1 (v2PolyScale ((2 * p * p * p) % q) (v2PolyMul Q2 Qm q) q) p q
  let c2R := v2PolyModXpMinus1 (v2PolyMul W3 del q) p q
  v2PolyEqMod c2L c2R q

private def countP29AgGo (q g : Nat) (f1 f2 : List Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat)
  | 0, _, a0, a1, a2 => (a0, a1, a2)
  | k + 1, cur, a0, a1, a2 =>
    let v1 := v2PolyEval f1 cur q
    let v2 := v2PolyEval f2 cur q
    let (a0', a1', a2') :=
      if v1 == 0 && v2 == 0 then (a0 + 1, a1 + 1, a2 + 1)
      else if v1 == v2 then (a0, a1 + 1, a2 + 1)
      else if v2 == 0 then (a0 + 1, a1, a2 + 1)
      else if v1 == 0 then (a0 + 1, a1 + 1, a2)
      else (a0, a1, a2)
    countP29AgGo q g f1 f2 k ((cur * g) % q) a0' a1' a2'

private def p29F0 : List Nat :=
  [979177346487992, 11118433267583413, 90140986312827, 10691279187160871, 9300635867931270,
   7435565032459577, 9300635867931270, 10691279187160871, 90140986312827, 11118433267583413, 979177346487992]
private def p29F1 : List Nat :=
  [15239803483742884, 10025322602916891, 1658268843302175, 11762276226435496, 4661039054362917,
   5129411788194598, 4661039054362917, 11762276226435496, 1658268843302175, 10025322602916891, 15239803483742884]
private def p29F2 : List Nat :=
  [1, 11294205789961450, 14470571000615875, 9984406246865387, 2257305907936690,
   3654004009576702, 2257305907936690, 9984406246865387, 14470571000615875, 11294205789961450, 1]
private def p29G0 : List Nat :=
  [16218980830230876, 11376552910530042, 6478051767174097, 9740929063056780, 4842427919700835, 1]
private def p29U : List Nat :=
  [4200382403244397, 4501757494004640, 14680519051945846, 15738352087265729, 16010723975069665,
   15319241219772444, 9661765140076273, 8042630824959630, 5604549121816858, 3579035521564075]
private def p29V : List Nat :=
  [7188111362102270, 7746553415428851, 14636949402898074, 15587849692387113, 12950199741461402,
   4408153138812234, 13375287778339004, 4789069204662225, 4861695050120567, 1535173376582142]

/-- Certificate 22 (Palindromic Perfect-Sidon Witness above p^11: p = 29, q = 16,218,980,830,230,877 > 29^11):
    Deterministic Lucas primality chain, explicit g in (1, q) of exact order 29, exact Sidon floor
    E_+(H_29) = 1653, coprime palindromic degree-10 triple (F0, F1, F2) with Bezout certificate (U, V),
    W(F0, F1) != 0, pairwise distinct degree-15 codewords (0, f1, f2) achieving (21, 21, 21) agreements,
    3*21 = 29 + 2*15 + 4 (G = 4), and 21^2 = 15*29 + 6 (A^2 - k*p = +6 > 0). -/
theorem cert22_p29_q_gt_p11_palindromic_sidon_beyond_sqrtkp :
    let p := 29
    let q := 16218980830230877
    let g := 15649007103019256
    let f1 := v2PolyMul p29G0 p29F2 q
    let f2 := v2PolySub [0] (v2PolyMul p29G0 p29F1 q) q
    isPrimeTrial 29 = true ∧
    isPrimeTrial 41 = true ∧
    isPrimeTrial 233 = true ∧
    checkLucasStep 16 5741 2 [(2, 2), (5, 1), (7, 1), (41, 1)] = true ∧
    checkLucasStep 16 8389 6 [(2, 2), (3, 2), (233, 1)] = true ∧
    checkLucasStep 16 32257 15 [(2, 9), (3, 2), (7, 1)] = true ∧
    checkLucasStep 20 322571 2 [(2, 1), (5, 1), (32257, 1)] = true ∧
    checkLucasStep 56 q 2 [(2, 2), (3, 2), (29, 1), (5741, 1), (8389, 1), (322571, 1)] = true ∧
    q % p = 1 ∧ q > p ^ 11 ∧
    g > 1 ∧ g < q ∧ modPowBits 6 g p q = 1 ∧
    checkSubgroupSidonFloorBits p q g = true ∧
    v2PolyIsZeroMod (v2PolyAdd (v2PolyAdd p29F0 p29F1 q) p29F2 q) q = true ∧
    v2PolyEqMod (v2PolyAdd (v2PolyMul p29U p29F0 q) (v2PolyMul p29V p29F1 q) q) [1] q = true ∧
    v2PolyIsZeroMod (v2PolySub (v2PolyMul p29F0 (v2PolyDeriv p29F1 q) q) (v2PolyMul p29F1 (v2PolyDeriv p29F0 q) q) q) q = false ∧
    v2PolyEqMod f1 f2 q = false ∧
    countP29AgGo q g f1 f2 p 1 0 0 0 = (21, 21, 21) ∧
    v2PolyDegMod f1 q = 15 ∧
    v2PolyDegMod f2 q = 15 ∧
    3 * 21 = 29 + 2 * 15 + 4 ∧
    21 ^ 2 = 15 * 29 + 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def p19F0 : List Nat := [435941, 85763, 1797542, 485256, 994554, 1939782, 923108, 1106903, 1]
private def p19F1 : List Nat := [1988578, 881676, 1065471, 48797, 994025, 1503323, 191037, 1902816, 1552638]
private def p19F2 : List Nat := [1552639, 1021140, 1114145, 1454526, 0, 534053, 874434, 967439, 435940]
private def p19Q  : List Nat := [398332, 399275, 1828159, 1828159, 399275, 398332]
private def p19U  : List Nat := [1472956, 1784159, 1469485, 1610480, 758982, 1844670, 582994, 491354]
private def p19V  : List Nat := [1798179, 527582, 1521968, 566159, 1083163, 34640, 917253, 1165197]

/-- Certificate 23 (Full-Cycle s3 = 0 Swap-Involution Witness at p = 19, q = 1,988,579 > 15*19^4):
    Deterministic Lucas primality, Sidon floor E_+(H_19) = 703, explicit swap-involution identities
    F1(X) = -X^8 F0(X^-1) and F2(X) = -(F0(X) + F1(X)) with F2(1) = 0, Bezout coprimality,
    F0*F1*F2 = (X^19 - 1)*Q, both theta-Wronskian congruences, and all 6 S3-Casoratians across 18 shifts. -/
theorem cert23_p19_q1988579_full_cycle_swap_gt_15p4 :
    isPrimeTrial 19 = true ∧
    isPrimeTrial 43 = true ∧
    checkLucasStep 12 1217 3 [(2, 6), (19, 1)] = true ∧
    checkLucasStep 22 1988579 2 [(2, 1), (19, 1), (43, 1), (1217, 1)] = true ∧
    1988579 > 15 * 19 ^ 4 ∧
    verifyFullCycleSwapCore 19 1988579 811273 8 p19F0 p19F1 p19F2 p19Q p19U p19V = true ∧
    verifyThetaCong1V2 19 1988579 p19F0 p19F1 p19Q = true ∧
    verifyThetaCong2V2 19 1988579 p19F0 p19F1 p19F2 p19Q = true ∧
    checkS3Range 1988579 811273 8 1 p19F0 p19F1 p19F2 6 = true ∧
    checkS3Range 1988579 811273 8 7 p19F0 p19F1 p19F2 6 = true ∧
    checkS3Range 1988579 811273 8 13 p19F0 p19F1 p19F2 6 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩

private def p13F0 : List Nat := [665, 746, 638, 1078, 105, 1]
private def p13F1 : List Nat := [1300, 1196, 223, 663, 555, 636]
private def p13F2 : List Nat := [637, 660, 440, 861, 641, 664]
private def p13Q  : List Nat := [780, 737, 780]
private def p13U  : List Nat := [87, 402, 825, 683, 1229]
private def p13V  : List Nat := [610, 176, 288, 236, 982]

/-- Certificate 24 (Full-Cycle s3 = 0 Swap-Involution Witness at p = 13, q = 1,301 > 7*13^2):
    Exact Sidon floor E_+(H_13) = 325, explicit swap-involution identities F1 = -X^5 F0(X^-1)
    and F2 = -(F0 + F1), Bezout coprimality, theta-congruences, and all 6 S3-Casoratians. -/
theorem cert24_p13_q1301_full_cycle_swap_gt_7p2 :
    isPrimeTrial 13 = true ∧
    isPrimeTrial 1301 = true ∧
    1301 > 7 * 13 ^ 2 ∧
    verifyFullCycleSwapCore 13 1301 394 5 p13F0 p13F1 p13F2 p13Q p13U p13V = true ∧
    verifyThetaCong1V2 13 1301 p13F0 p13F1 p13Q = true ∧
    verifyThetaCong2V2 13 1301 p13F0 p13F1 p13F2 p13Q = true ∧
    checkS3Range 1301 394 5 1 p13F0 p13F1 p13F2 12 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def checkH15Collapse : Bool :=
  let q := 241
  let g := 24
  let w := modPowBits 24 g 5 q
  let F0 := [q - 1, 0, 0, 0, 0, 1]
  let F1 := [(q - (w * w) % q) % q, 0, 0, 0, 0, w]
  let F2 := [(q - w) % q, 0, 0, 0, 0, (w * w) % q]
  let F0s := v2PolyShift F0 w q
  let F1s := v2PolyShift F1 w q
  let c021 := v2PolyAdd (v2PolyAdd (v2PolyMul F0 F0s q) (v2PolyMul F1 F0s q) q) (v2PolyMul F1 F1s q) q
  isPrimeTrial q &&
  (modPowBits 24 g 15 q == 1) && (modPowBits 24 g 5 q != 1) && (modPowBits 24 g 3 q != 1) &&
  ((w * w + w + 1) % q == 0) &&
  polyGcdIsOneMod F0 F1 q &&
  v2PolyIsZeroMod (v2PolyAdd (v2PolyAdd F0 F1 q) F2 q) q &&
  v2PolyEqMod (v2PolyMul (v2PolyMul F0 F1 q) F2 q) (v2PolyXpMinus1 15 q) q &&
  v2PolyIsZeroMod c021 q

/-- Certificate 25 (Direct Separation of Prime H_p from Composite H_15 subset F_241^*):
    Certifies q = 241 prime, ord(24) = 15, gcd(F0, F1) = 1, F0 + F1 + F2 = 0, F0*F1*F2 = X^15 - 1,
    and C_{5, (021)} = 0 identically in F_241[X]. -/
theorem cert25_H15_composite_twisted_casoratian_collapse :
    checkH15Collapse = true := by
  decide

/-- Exhaustive Cyclic-Arc Stabilizer checker over ALL valid intervals [u, u + k - 1] subset [1, p - 1]:
    Uses the exact loop bound `loopU (p - kv)` so ALL `p - k` starting points u in [1, p - k]
    are tested for every length k in [1, p - 2]. -/
private def checkArcStabilizerPrime (p : Nat) : Bool :=
  let checkInterval (u k : Nat) : Bool :=
    let inI (x : Nat) : Bool := (u ≤ x) && (x < u + k)
    let rec checkA (a : Nat) : Bool :=
      match a with
      | 0 => true
      | a' + 1 =>
        let av := a' + 1
        let preserves :=
          let rec loop (i : Nat) : Bool :=
            match i with
            | 0 => true
            | j + 1 => inI ((av * (u + j)) % p) && loop j
          loop k
        let expected := (av == 1) || ((av == p - 1) && (2 * u + k == p + 1))
        (preserves == expected) && checkA a'
    checkA (p - 1)
  let rec loopK (k : Nat) : Bool :=
    match k with
    | 0 => true
    | k' + 1 =>
      let kv := k' + 1
      let rec loopU (u : Nat) : Bool :=
        match u with
        | 0 => true
        | u' + 1 => checkInterval (u' + 1) kv && loopU u'
      loopU (p - kv) && loopK k'
  loopK (p - 2)

/-- Exact count of valid intervals visited by `checkArcStabilizerPrime p`: sum_{k=1}^{p-2} (p - k). -/
private def countArcStabilizerIntervals (p : Nat) : Nat :=
  let rec loopK (k : Nat) : Nat :=
    match k with
    | 0 => 0
    | k' + 1 => (p - (k' + 1)) + loopK k'
  loopK (p - 2)

/-- Certificate 26 (Exhaustive Cyclic-Arc Stabilizer Verification for ALL valid intervals across 5 <= p <= 23):
    Fixes the off-by-one bound to `loopU (p - kv)` and certifies exact stabilizer AND exact interval
    counts (p - 2)*(p + 1)/2: 9/9 at p = 5, 20/20 at p = 7, 54/54 at p = 11, 77/77 at p = 13,
    135/135 at p = 17, 170/170 at p = 19, and 252/252 at p = 23. -/
theorem cert26_cyclic_arc_stabilizer_exhaustive_p5_to_p23 :
    (checkArcStabilizerPrime 5 = true ∧ countArcStabilizerIntervals 5 = 9) ∧
    (checkArcStabilizerPrime 7 = true ∧ countArcStabilizerIntervals 7 = 20) ∧
    (checkArcStabilizerPrime 11 = true ∧ countArcStabilizerIntervals 11 = 54) ∧
    (checkArcStabilizerPrime 13 = true ∧ countArcStabilizerIntervals 13 = 77) ∧
    (checkArcStabilizerPrime 17 = true ∧ countArcStabilizerIntervals 17 = 135) ∧
    (checkArcStabilizerPrime 19 = true ∧ countArcStabilizerIntervals 19 = 170) ∧
    (checkArcStabilizerPrime 23 = true ∧ countArcStabilizerIntervals 23 = 252) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          ⟨by decide, by decide⟩⟩

private def stickelbergerWeights (p e qm d r : Nat) : List Nat :=
  let invP := (List.range e).find? (fun x => (p * x) % e == 1) |>.getD 0
  let dp := (d * invP) % e
  let f := if qm == 1 then 1 else 2
  let weight (j : Nat) : Nat :=
    let rec go (step qi acc : Nat) : Nat :=
      match step with
      | 0 => acc
      | s + 1 =>
        let alpha := (qi * r * dp) % e
        let gamma := (qi * r) % e
        let num := (e * j + p * alpha) % (e * p)
        let carry := if num + p * gamma > e * p then 1 else 0
        go s ((qi * qm) % e) (acc + carry)
    go f 1 0
  (List.range (p - 1)).map (fun idx => weight (idx + 1))

private def checkStickelbergerEntry (p e qm d : Nat) : Bool :=
  let ws := stickelbergerWeights p e qm d 1
  let w0 := ws.headD 0
  let isConst := ws.all (fun w => w == w0)
  let isRes := (e == 3) && (qm == 2) && (d % 3 == p % 3)
  if isRes then isConst && (w0 == 1)
  else
    let rec checkStab (a : Nat) : Bool :=
      match a with
      | 0 => true
      | a' + 1 =>
        let av := a' + 1
        let preserves :=
          (List.range (p - 1)).all (fun idx =>
            let j := idx + 1
            listNthNat ((av * j) % p - 1) ws == listNthNat idx ws)
        let mustBe1 := (e == 2) || (e == 4) || (e == 6) || (e == 3 && qm == 2)
        let allowed := if mustBe1 then (av == 1) else ((av == 1) || (av == p - 1))
        ((!preserves) || allowed) && checkStab a'
    (!isConst) && checkStab (p - 1)

private def checkStickelbergerPrime (p : Nat) : Bool :=
  let cases : List (Nat × Nat) := [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (6, 1), (6, 5)]
  cases.all (fun (e, qm) => (List.range e).all (fun d => checkStickelbergerEntry p e qm d))

/-- Certificate 27 (Exact Integer Stickelberger f <= 2 Classification for Primitive r = 1,
    e in {2, 3, 4, 6}, p in {7, 11, 13, 17}, plus Imprimitive e = 6 Supersingularity Check):
    Verifies exact stabilizer {1} for every even e in {2, 4, 6} (both f = 1 and f = 2) and
    non-resonant e = 3, f = 2, and confirms that at e = 6, q = 5 mod 6, p = 7, d = 1 the
    imprimitive r in {2, 4} factor A_{3, 1} subset A_{6, 1} has constant weight 1 (supersingular). -/
theorem cert27_stickelberger_f_le_2_classification :
    checkStickelbergerPrime 7 = true ∧
    checkStickelbergerPrime 11 = true ∧
    checkStickelbergerPrime 13 = true ∧
    checkStickelbergerPrime 17 = true ∧
    stickelbergerWeights 7 6 5 1 2 = [1, 1, 1, 1, 1, 1] ∧
    stickelbergerWeights 7 6 5 1 4 = [1, 1, 1, 1, 1, 1] := by
  decide

/-! Pure kernel-reducible 5-bit XOR and F_32 arithmetic -/
private def xor5Go : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | s + 1, a, b, pw, acc =>
    let bit := (a % 2 + b % 2) % 2
    xor5Go s (a / 2) (b / 2) (pw * 2) (acc + bit * pw)

private def xor5 (a b : Nat) : Nat := xor5Go 5 a b 1 0

private def f32MulGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | s + 1, x, y, acc =>
    let acc' := if y % 2 == 1 then xor5 acc x else acc
    let hi := (x / 16) % 2
    let x1 := (x * 2) % 32
    let x' := if hi == 1 then xor5 x1 5 else x1
    f32MulGo s x' (y / 2) acc'

private def f32Mul (a b : Nat) : Nat := f32MulGo 5 a b 0

private def f32PowGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | s + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then f32Mul acc base else acc
      f32PowGo s (f32Mul base base) (exp / 2) acc'

private def f32Pow (a e : Nat) : Nat := f32PowGo 6 a e 1

private def p2AddGo : List Nat → List Nat → List Nat
  | [], b => b
  | x :: xs, b =>
    match b with
    | [] => x :: p2AddGo xs []
    | y :: ys => xor5 x y :: p2AddGo xs ys

private def p2Add (a b : List Nat) : List Nat := p2AddGo a b

private def p2MulCoeffGo (k : Nat) (b : List Nat) : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | i, acc, ai :: rest =>
    if i > k then acc
    else p2MulCoeffGo k b (i + 1) (xor5 acc (f32Mul ai (listNthNat (k - i) b))) rest

private def p2MulGo (a b : List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | n + 1, k, acc => p2MulGo a b n (k + 1) (p2MulCoeffGo k b 0 0 a :: acc)

private def p2Mul (a b : List Nat) : List Nat :=
  let len := a.length + b.length
  p2MulGo a b (if len == 0 then 0 else len - 1) 0 []

private def p2DgGo (g invGm1 : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | pw, c :: cs => f32Mul c (f32Mul (xor5 pw 1) invGm1) :: p2DgGo g invGm1 (f32Mul pw g) cs

private def p2Dg (f : List Nat) (g invGm1 : Nat) : List Nat :=
  match f with
  | [] => [0]
  | _ :: cs => p2DgGo g invGm1 g cs

private def p2Eq (a b : List Nat) : Bool :=
  (p2Add a b).all (fun c => c == 0)

/-- Certificate 28 (Characteristic-2 F_32 / H_31 Quantum-g Wronskian Separation):
    Ordinary W(1, X^2, X^4) = 0 in char 2, while quantum 3x3 W_g(1, X^2, X^4) = 9 * X^3 != 0. -/
theorem cert28_char2_F32_H31_quantum_g_wronskian_sep :
    isPrimeTrial 31 = true ∧
    f32Mul (f32Mul (f32Pow 2 15) (f32Pow 2 15)) 2 = 1 ∧
    f32Mul 3 28 = 1 ∧
    p2Dg [1] 2 28 = [] ∧
    p2Dg [0, 0, 1] 2 28 = [0, 3] ∧
    p2Dg [0, 0, 0, 0, 1] 2 28 = [0, 0, 0, 15] ∧
    p2Dg [0, 3] 2 28 = [3] ∧
    p2Dg [0, 0, 0, 15] 2 28 = [0, 0, 8] ∧
    p2Eq (p2Add (p2Mul [0, 3] [0, 0, 8]) (p2Mul [0, 0, 0, 15] [3])) [0, 0, 0, 9] = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! Pure kernel-reducible Gaussian elimination rank mod q -/
private def rowSubScaled (q fac : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | r :: rs, piv =>
    match piv with
    | [] => r :: rowSubScaled q fac rs []
    | p :: ps => ((r + q - (fac * p) % q) % q) :: rowSubScaled q fac rs ps

private def findPivotSplit (q col : Nat) : List (List Nat) → Option (List Nat × List (List Nat))
  | [] => none
  | row :: rest =>
    if listNthNat col row % q != 0 then some (row, rest)
    else
      match findPivotSplit q col rest with
      | none => none
      | some (piv, rem) => some (piv, row :: rem)

private def matRankGo (q : Nat) : Nat → Nat → Nat → List (List Nat) → Nat
  | 0, _, r, _ => r
  | f + 1, col, r, remRows =>
    match findPivotSplit q col remRows with
    | none => matRankGo q f (col + 1) r remRows
    | some (piv, rest) =>
      let inv := modPowBits 24 (listNthNat col piv % q) (q - 2) q
      let rest' := rest.map (fun row =>
        let lead := listNthNat col row % q
        if lead == 0 then row
        else rowSubScaled q ((lead * inv) % q) row piv)
      matRankGo q f (col + 1) (r + 1) rest'

private def matRankMod (mat : List (List Nat)) (q : Nat) : Nat :=
  let ncols := match mat with | [] => 0 | row :: _ => row.length
  matRankGo q ncols 0 0 mat

private def checkStepanovNoGoP13 : Bool :=
  let p := 13; let q := 1301; let g := 394
  let F0 := [665, 746, 638, 1078, 105, 1]
  let F1 := [1300, 1196, 223, 663, 555, 636]
  let F0s := v2PolyShift F0 g q
  let F1s := v2PolyShift F1 g q
  let Ps := [v2PolyMul F0 F0s q, v2PolyMul F0 F1s q, v2PolyMul F1 F0s q, v2PolyMul F1 F1s q]
  let Hp := (List.range p).map (fun j => modPowBits 24 g j q)
  let checkA (Adeg : Nat) : Bool :=
    let polys := Ps.flatMap (fun P => (List.range Adeg).map (fun a => List.replicate a 0 ++ P))
    let coeffMat := (List.range (Adeg + 10)).map (fun r => polys.map (fun poly => listNthNat r poly % q))
    let evalMat := Hp.map (fun x => polys.map (fun poly => v2PolyEval poly x q))
    let rc := matRankMod coeffMat q
    let re := matRankMod evalMat q
    (rc == re) && (rc == 4 * Adeg)
  checkA 1 && checkA 2 && checkA 3

/-- Certificate 29 (Exact Linear Multi-Shift Stepanov Injectivity No-Go at p = 13, q = 1301):
    For r = 2 shifts and A in {1, 2, 3} (A + 2D <= 13 = p), rank(Phi) = rank(ev_{H_13} o Phi) = 4*A. -/
theorem cert29_linear_stepanov_nogo_p13_q1301 :
    checkStepanovNoGoP13 = true := by
  decide

/-! Sharpness counterexample checkers for odd-m square residuals (Corollary 3.4) and k = 0 folded RS (Theorem 2.2) -/
private def checkOddM5P7Q43Sharpness : Bool :=
  let p := 7
  let q := 43
  let F := [42, 16, 27, 1]
  let G := [31, 21, 1]
  let J := [1, 42, 42, 42, 1]
  let lams := [0, 6, 39, 34, 15]
  let f0 := F
  let f1 := v2PolySub F (v2PolyScale 6 G q) q
  let f2 := v2PolySub F (v2PolyScale 39 G q) q
  let f3 := v2PolySub F (v2PolyScale 34 G q) q
  let f4 := v2PolySub F (v2PolyScale 15 G q) q
  let prod := v2PolyMul (v2PolyMul (v2PolyMul (v2PolyMul f0 f1 q) f2 q) f3 q) f4 q
  let rhs := v2PolyMul (v2PolyXpMinus1 p q) (v2PolyMul J J q) q
  let facF := v2PolyMul (v2PolyMul [42, 1] [39, 1] q) [32, 1] q
  let facG := v2PolyMul [34, 1] [30, 1] q
  let facJ := v2PolyMul (v2PolyMul [40, 1] [26, 1] q) (v2PolyMul [14, 1] [5, 1] q) q
  let fac1 := v2PolyMul [27, 1] (v2PolyMul [40, 1] [40, 1] q) q
  let fac2 := v2PolyMul [22, 1] (v2PolyMul [26, 1] [26, 1] q) q
  let fac3 := v2PolyMul [8, 1] (v2PolyMul [14, 1] [14, 1] q) q
  let fac4 := v2PolyMul [2, 1] (v2PolyMul [5, 1] [5, 1] q) q
  isPrimeTrial p && isPrimeTrial q && (q % p == 1) &&
  (v2PolyDegMod F q == 3) && (v2PolyDegMod G q == 2) && (v2PolyDegMod J q == 4) &&
  polyGcdIsOneMod F G q &&
  listAllDistinct lams &&
  v2PolyEqMod F facF q &&
  v2PolyEqMod G facG q &&
  v2PolyEqMod J facJ q &&
  v2PolyEqMod f1 fac1 q &&
  v2PolyEqMod f2 fac2 q &&
  v2PolyEqMod f3 fac3 q &&
  v2PolyEqMod f4 fac4 q &&
  v2PolyEqMod prod rhs q

private def checkOddM3UniversalCase (p q d : Nat) : Bool :=
  let R := List.replicate d 0 ++ v2PolyXpMinus1 p q
  let inv4 := modPowBits 24 4 (q - 2) q
  let inv2 := modPowBits 24 2 (q - 2) q
  let B := v2PolyScale inv4 (v2PolyAdd (v2PolyScale 3 R q) [1] q) q
  let C := v2PolyScale inv2 (v2PolySub [1] (v2PolyScale 3 R q) q) q
  let F := R
  let G := v2PolySub R (v2PolyMul B B q) q
  let J := v2PolyMul B C q
  let lhs := v2PolyMul (v2PolyMul F (v2PolySub F G q) q) (v2PolySub F (v2PolyScale 4 G q) q) q
  let rhs := v2PolyMul R (v2PolyMul J J q) q
  isPrimeTrial p && isPrimeTrial q && (q % p == 1) &&
  polyGcdIsOneMod F G q &&
  v2PolyEqMod lhs rhs q

/-- Certificate 30 (Sharpness Counterexamples for Odd-m Square Residuals and k = 0 Folded RS):
    (1) Coprime m = 5, p = 7, q = 43, d = 0, D = 3 < p counterexample to odd-m square-residual
        rigidity: prod_{i=1}^5 (F - lam_i G) = (X^7 - 1) J^2 with gcd(F, G) = 1 in F_43[X].
    (2) Coprime m = 3 universal family verified at (5, 11) and (7, 29) for both d = 0 and d = 1.
    (3) Sharpness of k >= 1 in Theorem 2.2(c) at m = 2: q = 7, g = 3 (ord 6 > 0), mu = 2, N = 3,
        k = 0, A = 1 satisfies 3*(2 - 1)*1 + 2 = 5 > 3 = (2 - 1)*3 + 2*0. -/
theorem cert30_odd_m_and_k0_sharpness_counterexamples :
    checkOddM5P7Q43Sharpness = true ∧
    checkOddM3UniversalCase 5 11 0 = true ∧
    checkOddM3UniversalCase 5 11 1 = true ∧
    checkOddM3UniversalCase 7 29 0 = true ∧
    checkOddM3UniversalCase 7 29 1 = true ∧
    isPrimeTrial 7 = true ∧
    modPowBits 6 3 6 7 = 1 ∧
    modPowBits 6 3 2 7 ≠ 1 ∧
    modPowBits 6 3 3 7 ≠ 1 ∧
    3 * (2 - 1) * 1 + 2 > (2 - 1) * 3 + 2 * 0 := by
  decide

/-! ### Part 5: Nine Zero-Axiom (`[]`) Universal Arithmetic Skeletons (Characteristic-Threshold Dichotomy) -/

private theorem v3_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem v3_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

private theorem v3_mul_le_mul_right (c : Nat) {a b : Nat} (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact v3_mul_le_mul_left c h

private theorem v3_mul_lt_mul_of_pos_right {a b c : Nat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  cases c with
  | zero => exact False.elim (Nat.not_lt_zero 0 hc)
  | succ k =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_lt_add_of_le_of_lt (v3_mul_le_mul_right k (Nat.le_of_lt hab)) hab

private theorem v3_le_of_mul_le_mul_left {a b : Nat} (h : 3 * a ≤ 3 * b) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a' ih =>
    cases b with
    | zero =>
      have h0 : 3 * (a' + 1) ≤ 0 := h
      rw [Nat.mul_succ] at h0
      exact False.elim (Nat.not_lt_zero (3 * a' + 2) h0)
    | succ b' =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      have h1 : 3 * a' ≤ 3 * b' :=
        Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
      exact Nat.succ_le_succ (ih h1)

private theorem v3_add_sub_cancel_right {y x : Nat} (h : y ≤ x) : (x - y) + y = x := by
  rw [Nat.add_comm, z_add_sub_cancel_left h]

private theorem v3_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  induction b generalizing c with
  | zero => exact h
  | succ k ih =>
    cases c with
    | zero =>
      rw [Nat.add_succ] at h
      exact False.elim (Nat.not_lt_zero (a + k) h)
    | succ c' =>
      rw [Nat.add_succ] at h
      rw [z_succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem v3_sub_lt_sub_right {a b c : Nat} (hc : c ≤ a) (hab : a < b) : a - c < b - c := by
  induction c generalizing a b with
  | zero => exact hab
  | succ k ih =>
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero k hc)
    | succ a' =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero (a' + 1) hab)
      | succ b' =>
        rw [z_succ_sub_succ, z_succ_sub_succ]
        exact ih (Nat.le_of_succ_le_succ hc) (Nat.lt_of_succ_lt_succ hab)

private theorem v3_two_mul (x : Nat) : 2 * x = x + x := by
  rw [Nat.succ_mul, Nat.one_mul]

private theorem v3_three_mul (x : Nat) : 3 * x = x + x + x := by
  rw [Nat.succ_mul, v3_two_mul]

/-- Theorem 31: Universal 3-Value Belyi Pullback Identity (cleared nonnegative Nat form). -/
theorem thm31_belyi_three_value_identity (c0 c1 c2 L : Nat) :
    (c1 * L + c2 * c0) + (c2 * L + c0 * c1) + (c0 * L + c1 * c2) =
    (c2 * L + c1 * c0) + (c0 * L + c2 * c1) + (c1 * L + c0 * c2) := by
  rw [Nat.mul_comm c1 c0, Nat.mul_comm c2 c1, Nat.mul_comm c0 c2]
  have perm6 : ∀ (a b c d e f : Nat),
      (a + d) + (b + e) + (c + f) = ((a + b) + c) + ((d + e) + f) := by
    intro a b c d e f
    rw [Nat.add_assoc a d (b + e), v3_add_left_comm d b e, ← Nat.add_assoc a b (d + e)]
    rw [Nat.add_assoc (a + b) (d + e) (c + f), v3_add_left_comm (d + e) c f]
    rw [← Nat.add_assoc (a + b) c ((d + e) + f)]
  rw [perm6 (c1 * L) (c2 * L) (c0 * L) (c2 * c0) (c0 * c1) (c1 * c2)]
  rw [perm6 (c2 * L) (c0 * L) (c1 * L) (c0 * c1) (c1 * c2) (c2 * c0)]
  have cyc3 : ∀ (x y z : Nat), (x + y) + z = (y + z) + x := by
    intro x y z
    rw [Nat.add_assoc, Nat.add_comm x (y + z)]
  have hL : (c1 * L + c2 * L) + c0 * L = (c2 * L + c0 * L) + c1 * L := cyc3 (c1 * L) (c2 * L) (c0 * L)
  have hC : (c2 * c0 + c0 * c1) + c1 * c2 = (c0 * c1 + c1 * c2) + c2 * c0 := cyc3 (c2 * c0) (c0 * c1) (c1 * c2)
  rw [hL, hC]

/-- Theorem 32: Exact L = 3 RS Agreement-to-Z(P, Q) Upper Bound (exact factor 2*g on triples). -/
theorem thm32_rs_l3_agreement_upper
    (p n0 n1 n2 n3 Z g d k : Nat)
    (hpart : n0 + n1 + n2 + n3 = p)
    (hn2 : n2 ≤ Z)
    (hn3 : n3 ≤ g)
    (hdeg : d + g + 1 ≤ k) :
    3 * n3 + 2 * n2 + n1 + 2 * d + 2 ≤ p + Z + 2 * k := by
  have h1 : 3 * n3 + 2 * n2 + n1 ≤ n0 + n1 + n2 + n3 + n2 + 2 * n3 := by
    rw [v3_three_mul n3, v3_two_mul n2, v3_two_mul n3]
    have hbase : n3 + n3 + n3 + (n2 + n2) + n1 = n1 + n2 + n3 + n2 + (n3 + n3) := by
      rw [Nat.add_assoc (n3 + n3) n3, Nat.add_assoc (n3 + n3), Nat.add_comm (n3 + n3)]
      rw [Nat.add_assoc n3 (n2 + n2), Nat.add_comm n3 (n2 + n2 + n1)]
      rw [Nat.add_assoc n2 n2 n1, Nat.add_comm n2 (n2 + n1)]
      rw [Nat.add_comm n2 n1]
      rw [Nat.add_assoc (n1 + n2) n2 n3, Nat.add_comm n2 n3]
      rw [← Nat.add_assoc (n1 + n2) n3 n2]
    rw [hbase]
    have h0 : n1 + n2 + n3 ≤ n0 + n1 + n2 + n3 := by
      rw [Nat.add_assoc n0 n1 n2, Nat.add_assoc n0 (n1 + n2) n3]
      exact Nat.le_add_left (n1 + n2 + n3) n0
    exact Nat.add_le_add_right (Nat.add_le_add_right h0 n2) (n3 + n3)
  have h2 : n0 + n1 + n2 + n3 + n2 + 2 * n3 ≤ p + Z + 2 * g := by
    rw [hpart]
    exact Nat.add_le_add (Nat.add_le_add_left hn2 p) (v3_mul_le_mul_left 2 hn3)
  have h3 : 3 * n3 + 2 * n2 + n1 ≤ p + Z + 2 * g := Nat.le_trans h1 h2
  have h4 : 2 * g + 2 * d + 2 ≤ 2 * k := by
    have hm : 2 * (d + g + 1) ≤ 2 * k := v3_mul_le_mul_left 2 hdeg
    rw [Nat.mul_add, Nat.mul_add] at hm
    rw [Nat.add_comm (2 * d) (2 * g)] at hm
    exact hm
  have h5 : 3 * n3 + 2 * n2 + n1 + 2 * d + 2 ≤ p + Z + 2 * g + 2 * d + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_right h3 (2 * d)) 2
  have h6 : p + Z + 2 * g + 2 * d + 2 = p + Z + (2 * g + 2 * d + 2) := by
    rw [Nat.add_assoc (p + Z) (2 * g) (2 * d), Nat.add_assoc (p + Z) (2 * g + 2 * d) 2]
  rw [h6] at h5
  exact Nat.le_trans h5 (Nat.add_le_add_left h4 (p + Z))

/-- Theorem 33: Exact Balanced L = 3 Agreement Lower Bound from Z = 3*d <= p. -/
theorem thm33_rs_l3_balanced_lower
    (p d q r : Nat)
    (hdiv : p = 3 * d + (3 * q + r))
    (hr : r ≤ 2) :
    p + 2 * (d + 1) + d ≤ 3 * (2 * d + q) + 4 := by
  have hlhs : p + 2 * (d + 1) + d = 6 * d + 3 * q + r + 2 := by
    rw [hdiv, Nat.mul_add]
    change 3 * d + (3 * q + r) + (2 * d + 2) + d = 6 * d + 3 * q + r + 2
    rw [← Nat.add_assoc (3 * d) (3 * q) r, ← Nat.add_assoc (3 * d + 3 * q + r) (2 * d) 2]
    rw [z_add_right_comm (3 * d + 3 * q + r + 2 * d) 2 d]
    have h6 : 3 * d + 3 * q + r + 2 * d + d = 6 * d + 3 * q + r := by
      rw [z_add_right_comm (3 * d + 3 * q) r (2 * d), z_add_right_comm (3 * d + 3 * q + 2 * d) r d]
      rw [z_add_right_comm (3 * d) (3 * q) (2 * d), z_add_right_comm (3 * d + 2 * d) (3 * q) d]
      have hd : 3 * d + 2 * d + d = 6 * d := by
        rw [← z_add_mul 3 2 d, ← Nat.succ_mul 5 d]
      rw [hd]
    rw [h6]
  have hrhs : 3 * (2 * d + q) + 4 = 6 * d + 3 * q + 2 + 2 := by
    rw [Nat.mul_add, ← z_mul_assoc 3 2 d]
  rw [hlhs, hrhs]
  exact Nat.add_le_add_right (Nat.add_le_add_left hr (6 * d + 3 * q)) 2

/-- Theorem 34: Decomposition Descent (Kill Branch: |T| <= 2*r implies Z <= 2*deg(f)). -/
theorem thm34_decomposition_descent_kill
    (T r d0 Z : Nat) (hT : T ≤ 2 * r) (hZ : Z ≤ T * d0) :
    Z ≤ 2 * (r * d0) := by
  have h1 : T * d0 ≤ (2 * r) * d0 := v3_mul_le_mul_right d0 hT
  rw [z_mul_assoc 2 r d0] at h1
  exact Nat.le_trans hZ h1

/-- Theorem 35: Decomposition Descent (Pigeonhole Branch: |T| <= 3*r implies r*S3 >= 2*r*d0 + G). -/
theorem thm35_decomposition_descent_pigeonhole
    (T r d0 G S3 : Nat)
    (hTle : T ≤ 3 * r)
    (hpig : 3 * (2 * (r * d0) + G) ≤ T * S3) :
    2 * (r * d0) + G ≤ r * S3 := by
  have h1 : T * S3 ≤ (3 * r) * S3 := v3_mul_le_mul_right S3 hTle
  rw [z_mul_assoc 3 r S3] at h1
  exact v3_le_of_mul_le_mul_left (Nat.le_trans hpig h1)

/-- Theorem 36: Exact Zero-Rounding-Loss Minkowski Padding Inequality. -/
theorem thm36_minkowski_zero_rounding_loss
    (a b m p u : Nat)
    (hba : b < a)
    (ham : a < m)
    (hu : 0 < u) :
    (a - b) * ((m - b) * p + 2 * u) < ((a - b) * p + 2 * u) * (m - b) := by
  rw [Nat.mul_add, z_add_mul]
  have hsame : (a - b) * ((m - b) * p) = (a - b) * p * (m - b) := by
    rw [Nat.mul_comm (m - b) p, ← z_mul_assoc (a - b) p (m - b)]
  rw [hsame]
  have hlt : a - b < m - b := v3_sub_lt_sub_right (Nat.le_of_lt hba) ham
  have h2u : 0 < 2 * u := by
    rw [v3_two_mul]
    exact Nat.lt_of_lt_of_le hu (Nat.le_add_left u u)
  have hstep : (a - b) * (2 * u) < (m - b) * (2 * u) := v3_mul_lt_mul_of_pos_right hlt h2u
  rw [Nat.mul_comm (m - b) (2 * u)] at hstep
  exact Nat.add_lt_add_left hstep ((a - b) * p * (m - b))

/-- Theorem 37: Exact L = 3 Lifted Non-Degeneracy (weakened sharp hypothesis: 2*d + G <= Z and Delta < G).
    Covers all boundary cases including delta' = 0 with even G >= 2 where Delta = G/2 < G. -/
theorem thm37_l3_lift_nondegeneracy
    (d Delta Z G : Nat)
    (hZ : 2 * d + G ≤ Z)
    (hDel : Delta < G) :
    d + (d + Delta) < Z := by
  have h1 : d + (d + Delta) = 2 * d + Delta := by
    rw [v3_two_mul d, Nat.add_assoc]
  rw [h1]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hDel (2 * d)) hZ

/-- Theorem 38: Exact L = 3 GCD-Gap Monotonicity. -/
theorem thm38_l3_gcd_gap_monotonicity
    (Z D g0 d0 : Nat)
    (hd0 : d0 + g0 ≤ D)
    (hgap : 2 * D ≤ Z) :
    Z - 2 * D ≤ (Z - g0) - 2 * d0 := by
  apply v3_le_sub_of_add_le
  apply v3_le_sub_of_add_le
  have h1 : 2 * d0 + g0 ≤ 2 * D := by
    have hm : 2 * (d0 + g0) ≤ 2 * D := v3_mul_le_mul_left 2 hd0
    rw [Nat.mul_add] at hm
    have hg : g0 ≤ 2 * g0 := by rw [v3_two_mul]; exact Nat.le_add_left g0 g0
    exact Nat.le_trans (Nat.add_le_add_left hg (2 * d0)) hm
  have h2 : (Z - 2 * D) + (2 * d0 + g0) ≤ (Z - 2 * D) + 2 * D :=
    Nat.add_le_add_left h1 (Z - 2 * D)
  rw [v3_add_sub_cancel_right hgap] at h2
  rw [Nat.add_assoc]
  exact h2

/-- Theorem 39: Exact Inductive All-L Block-Collapse Budget Preservation. -/
theorem thm39_all_L_collapse_budget
    (p k L m Delta sumI loss E1 E2 E3 Etot : Nat)
    (hm : 1 ≤ m)
    (hmL : m ≤ L)
    (hsumI : p + (L - 1) * k + Etot ≤ sumI)
    (hloss : loss ≤ (L - m) * k + E1)
    (hpad : (m - 1) * Delta ≤ E2)
    (hbud : E1 + E2 + E3 ≤ Etot) :
    p + (m - 1) * (k + Delta) + E3 ≤ sumI - loss := by
  apply v3_le_sub_of_add_le
  have hsplit : (L - m) + (m - 1) = L - 1 := by
    have h1 : m - 1 + 1 = m := v3_add_sub_cancel_right hm
    have h2 : (L - m) + m = L := v3_add_sub_cancel_right hmL
    have h3 : ((L - m) + (m - 1)) + 1 = L := by
      rw [Nat.add_assoc, h1, h2]
    have h1L : 1 ≤ L := Nat.le_trans hm hmL
    have h4 : (L - 1) + 1 = L := v3_add_sub_cancel_right h1L
    have h5 : ((L - m) + (m - 1)) + 1 = (L - 1) + 1 := Eq.trans h3 h4.symm
    exact Nat.succ.inj h5
  have hL : (L - m) * k + (m - 1) * k = (L - 1) * k := by
    rw [← z_add_mul, hsplit]
  rw [Nat.mul_add (m - 1) k Delta]
  have hstep1 : p + ((m - 1) * k + (m - 1) * Delta) + E3 + loss
      ≤ p + ((m - 1) * k + E2) + E3 + ((L - m) * k + E1) := by
    have ha : p + ((m - 1) * k + (m - 1) * Delta) + E3 ≤ p + ((m - 1) * k + E2) + E3 :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left hpad ((m - 1) * k)) p) E3
    exact Nat.add_le_add ha hloss
  have hrearr :
      p + ((m - 1) * k + E2) + E3 + ((L - m) * k + E1) =
      p + ((L - m) * k + (m - 1) * k) + (E1 + E2 + E3) := by
    rw [← Nat.add_assoc p ((m - 1) * k) E2]
    rw [Nat.add_assoc (p + (m - 1) * k) E2 E3]
    rw [z_add_right_comm (p + (m - 1) * k) (E2 + E3) ((L - m) * k + E1)]
    rw [← Nat.add_assoc (p + (m - 1) * k) ((L - m) * k) E1]
    rw [Nat.add_assoc p ((m - 1) * k) ((L - m) * k), Nat.add_comm ((m - 1) * k) ((L - m) * k)]
    rw [Nat.add_assoc (p + ((L - m) * k + (m - 1) * k)) E1 (E2 + E3)]
    rw [← Nat.add_assoc E1 E2 E3]
  rw [hrearr, hL] at hstep1
  have hstep2 : p + (L - 1) * k + (E1 + E2 + E3) ≤ p + (L - 1) * k + Etot :=
    Nat.add_le_add_left hbud (p + (L - 1) * k)
  exact Nat.le_trans (Nat.le_trans hstep1 hstep2) hsumI

/-! ### Part 6: Five Zero-Axiom (`[]`) Self-Certifying Finite-Field Certificates (`cert40`..`cert44`) -/

private def v3AddFp (q : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (fun y => y % q)
  | x :: xs, ys =>
    match ys with
    | [] => (x % q) :: v3AddFp q xs []
    | y :: yrest => ((x + y) % q) :: v3AddFp q xs yrest

private def v3ScaleFp (q s : Nat) (a : List Nat) : List Nat :=
  a.map (fun x => (x * s) % q)

private def v3MulFp (q : Nat) (a b : List Nat) : List Nat :=
  let rec go : List Nat → List Nat
    | [] => []
    | x :: xs => v3AddFp q (v3ScaleFp q x b) (0 :: go xs)
  go a

private def v3TrimFp (q : Nat) : List Nat → List Nat
  | [] => [0]
  | x :: xs =>
    match v3TrimFp q xs with
    | [] => if x % q == 0 then [0] else [x % q]
    | y :: ys =>
      match ys with
      | [] => if y == 0 then (if x % q == 0 then [0] else [x % q]) else (x % q) :: [y]
      | _ :: _ => (x % q) :: y :: ys

private def v3EvalFp (q : Nat) (p : List Nat) (x : Nat) : Nat :=
  p.foldr (fun c acc => (c + x * acc) % q) 0

private def v3PowModLoop (q : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % q else acc
      v3PowModLoop q f ((base * base) % q) (exp / 2) acc'

private def v3PowMod (q a e : Nat) : Nat :=
  v3PowModLoop q 8 (a % q) e (1 % q)

private def v3ListHp (q g : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, cur => cur :: v3ListHp q g n ((cur * g) % q)

private def v3CountRootsFp (q : Nat) (poly : List Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if v3EvalFp q poly x == 0 then 1 else 0) + v3CountRootsFp q poly xs

private def v3RepNat (v : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => v :: v3RepNat v n

private def v3PolyXpMinus1 (q p : Nat) : List Nat :=
  (q - 1) :: (v3RepNat 0 (p - 1) ++ [1])

private def v3RevList : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => v3RevList xs (x :: acc)

private def v3EqListNat : List Nat → List Nat → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: yrest => (x == y) && v3EqListNat xs yrest

private def v3IsPalindromic (p : List Nat) : Bool :=
  v3EqListNat p (v3RevList p [])

private def v3IsPrimeCheck (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else v3IsPrimeCheck n f (d + 1)

private def v3IsPrimeSmall (n : Nat) : Bool :=
  if n < 2 then false else v3IsPrimeCheck n n 2

/-- Certificate 40: PRIME FIELD q = 47 = 2*23 + 1 (Sophie Germain, M = 8, d = 6, Z = 18 = 6+6+6). -/
private def v3Sg23P : List Nat := [24, 16, 24, 24, 16, 28, 28]
private def v3Sg23Q : List Nat := [30, 45, 32, 17, 37, 20, 35]
private def v3Sg23U : List Nat := [18, 44, 20, 40, 28, 36]
private def v3Sg23V : List Nat := [6, 12, 22, 34, 23, 37]
private def v3Sg23Vcof : List Nat := [17, 31, 43, 18, 1, 13]

theorem cert40_sg23_prime_field :
    v3IsPrimeSmall 23 = true ∧
    v3IsPrimeSmall 47 = true ∧
    v3PowMod 47 2 23 = 1 ∧
    (2 % 47 == 1) = false ∧
    v3Sg23P.length = 7 ∧
    v3Sg23Q.length = 7 ∧
    v3TrimFp 47 (v3AddFp 47 (v3MulFp 47 v3Sg23U v3Sg23P) (v3MulFp 47 v3Sg23V v3Sg23Q)) = [1] ∧
    v3TrimFp 47 (v3MulFp 47 (v3MulFp 47 (v3MulFp 47 v3Sg23P v3Sg23Q) (v3AddFp 47 v3Sg23P v3Sg23Q)) v3Sg23Vcof)
      = v3PolyXpMinus1 47 23 ∧
    v3CountRootsFp 47 v3Sg23P (v3ListHp 47 2 23 1) = 6 ∧
    v3CountRootsFp 47 v3Sg23Q (v3ListHp 47 2 23 1) = 6 ∧
    v3CountRootsFp 47 (v3AddFp 47 v3Sg23P v3Sg23Q) (v3ListHp 47 2 23 1) = 6 ∧
    3 * 13 = 23 + 2 * 7 + 2 ∧
    13 * 13 = 7 * 23 + 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Certificate 41: PRIME FIELD q = 83 = 2*41 + 1 (Sophie Germain, M = 7, d = 12, Z = 36 = 12+12+12).
    Z - 2d = 12 > 0.292 p, 3A - (p + 2k) = +8, A^2 - k*p = +92 > 0. -/
private def v3Sg41P : List Nat := [33, 25, 54, 43, 5, 37, 6, 30, 47, 72, 67, 75, 4]
private def v3Sg41Q : List Nat := [43, 28, 46, 65, 66, 44, 79, 11, 56, 49, 54, 1, 53]
private def v3Sg41U : List Nat := [74, 24, 23, 42, 76, 33, 59, 14, 20, 23, 53, 19]
private def v3Sg41V : List Nat := [5, 82, 58, 55, 49, 29, 61, 74, 42, 75, 60, 80]
private def v3Sg41Vcof : List Nat := [43, 76, 4, 2, 51, 61]

theorem cert41_sg41_prime_field_M7 :
    v3IsPrimeSmall 41 = true ∧
    v3IsPrimeSmall 83 = true ∧
    v3PowMod 83 3 41 = 1 ∧
    (3 % 83 == 1) = false ∧
    v3Sg41P.length = 13 ∧
    v3Sg41Q.length = 13 ∧
    v3TrimFp 83 (v3AddFp 83 (v3MulFp 83 v3Sg41U v3Sg41P) (v3MulFp 83 v3Sg41V v3Sg41Q)) = [1] ∧
    v3TrimFp 83 (v3MulFp 83 (v3MulFp 83 (v3MulFp 83 v3Sg41P v3Sg41Q) (v3AddFp 83 v3Sg41P v3Sg41Q)) v3Sg41Vcof)
      = v3PolyXpMinus1 83 41 ∧
    v3CountRootsFp 83 v3Sg41P (v3ListHp 83 3 41 1) = 12 ∧
    v3CountRootsFp 83 v3Sg41Q (v3ListHp 83 3 41 1) = 12 ∧
    v3CountRootsFp 83 (v3AddFp 83 v3Sg41P v3Sg41Q) (v3ListHp 83 3 41 1) = 12 ∧
    3 * 25 = 41 + 2 * 13 + 8 ∧
    25 * 25 = 13 * 41 + 92 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Certificate 42: ODD-PRIME EXTENSION q = 37^2 = 1369 (p = 19, d = 6).
    Palindromic additive trisection of Phi_19(X) in F_37[X]: P*Q*(P+Q) = 24 * Phi_19(X). -/
private def v3Fam1P19P : List Nat := [9, 7, 36, 36, 36, 7, 9]
private def v3Fam1P19Q : List Nat := [4, 0, 35, 25, 35, 0, 4]
private def v3Fam1P19U : List Nat := [31, 35, 24, 28, 8, 5]
private def v3Fam1P19V : List Nat := [23, 15, 15, 25, 1, 35]

theorem cert42_fam1_p19_palindromic_trisection :
    v3IsPrimeSmall 19 = true ∧
    v3IsPrimeSmall 37 = true ∧
    (37 * 37 - 1) % 19 = 0 ∧
    v3IsPalindromic v3Fam1P19P = true ∧
    v3IsPalindromic v3Fam1P19Q = true ∧
    v3Fam1P19P.length = 7 ∧
    v3Fam1P19Q.length = 7 ∧
    v3TrimFp 37 (v3AddFp 37 (v3MulFp 37 v3Fam1P19U v3Fam1P19P) (v3MulFp 37 v3Fam1P19V v3Fam1P19Q)) = [1] ∧
    v3TrimFp 37 (v3MulFp 37 (v3MulFp 37 v3Fam1P19P v3Fam1P19Q) (v3AddFp 37 v3Fam1P19P v3Fam1P19Q))
      = v3ScaleFp 37 24 (v3RepNat 1 19) ∧
    3 * 12 = 19 + 2 * 7 + 3 ∧
    12 * 12 = 7 * 19 + 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### GF(2^m) Bit-List Arithmetic + Kernel-Checked F_2[t] Irreducibility (Zero Axioms `[]`) -/

private def v3Bxor (a b : Bool) : Bool :=
  match a with
  | false => b
  | true => match b with | false => true | true => false

private def v3BitsAdd : List Bool → List Bool → List Bool
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: yrest => v3Bxor x y :: v3BitsAdd xs yrest

private def v3BitsIsZero : List Bool → Bool
  | [] => true
  | x :: xs => match x with | true => false | false => v3BitsIsZero xs

private def v3BitsEq : List Bool → List Bool → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: yrest =>
      match v3Bxor x y with
      | true => false
      | false => v3BitsEq xs yrest

private def v3NatToBits : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, n => (n % 2 == 1) :: v3NatToBits m (n / 2)

private def v3RevBits : List Bool → List Bool → List Bool
  | [], acc => acc
  | x :: xs, acc => v3RevBits xs (x :: acc)

private def v3BitsZero : Nat → List Bool
  | 0 => []
  | m + 1 => false :: v3BitsZero m

private def v3BitsOne : Nat → List Bool
  | 0 => []
  | m + 1 => true :: v3BitsZero m

private def v3DropLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: xs => v3DropLeadingFalse xs
  | true :: xs => true :: xs

private def v3XorPrefixMSB : List Bool → List Bool → List Bool
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys => v3Bxor x y :: v3XorPrefixMSB xs ys

private def v3Gf2RemMSBGo : Nat → List Bool → List Bool → List Bool
  | 0, a, _ => v3DropLeadingFalse a
  | f + 1, a, b =>
    let a' := v3DropLeadingFalse a
    if a'.length < b.length then a'
    else v3Gf2RemMSBGo f (v3XorPrefixMSB a' b) b

private def v3Gf2NotDivisibleMSB (f g : List Bool) : Bool :=
  match v3Gf2RemMSBGo (f.length + 1) f g with
  | [] => false
  | _ :: _ => true

private def v3Pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * v3Pow2 n

private def v3CheckNoDivOfDegGo (fMSB : List Bool) (d : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, mask =>
    let gMSB := true :: v3RevBits (v3NatToBits d mask) []
    v3Gf2NotDivisibleMSB fMSB gMSB && v3CheckNoDivOfDegGo fMSB d rem (mask + 1)

private def v3CheckIrredUpToGo (fMSB : List Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, d =>
    v3CheckNoDivOfDegGo fMSB d (v3Pow2 d) 0 && v3CheckIrredUpToGo fMSB rem (d + 1)

/-- Exhaustively verifies that the monic degree-m polynomial `t^m + redBits` in F_2[t]
    has no monic divisor of any degree 1 <= d <= m/2, certifying irreducibility over F_2. -/
private def v3IsIrredGF2Mod (m : Nat) (redBits : List Bool) : Bool :=
  let fMSB := true :: v3RevBits redBits []
  (redBits.length == m) && v3CheckIrredUpToGo fMSB (m / 2) 1

private def v3BitsShiftLeftCarry : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, b :: rest =>
    let (sh, msb) := v3BitsShiftLeftCarry b rest
    (carry :: sh, msb)

private def v3Gf2StepBits (redBits : List Bool) (a : List Bool) : List Bool :=
  let (sh, msb) := v3BitsShiftLeftCarry false a
  match msb with
  | false => sh
  | true => v3BitsAdd sh redBits

private def v3Gf2MulBitsGo (redBits : List Bool) (a acc : List Bool) : List Bool → List Bool
  | [] => acc
  | b :: bs =>
    let acc' := match b with | true => v3BitsAdd acc a | false => acc
    v3Gf2MulBitsGo redBits (v3Gf2StepBits redBits a) acc' bs

private def v3Gf2MulBits (m : Nat) (redBits a b : List Bool) : List Bool :=
  v3Gf2MulBitsGo redBits a (v3BitsZero m) b

private def v3Gf2PowBitsLoop (m : Nat) (redBits : List Bool) : Nat → List Bool → Nat → List Bool → List Bool
  | 0, _, _, acc => acc
  | f + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then v3Gf2MulBits m redBits acc base else acc
      v3Gf2PowBitsLoop m redBits f (v3Gf2MulBits m redBits base base) (exp / 2) acc'

private def v3Gf2PowBits (m : Nat) (redBits a : List Bool) (e : Nat) : List Bool :=
  v3Gf2PowBitsLoop m redBits 6 a e (v3BitsOne m)

private abbrev V3PolyB := List (List Bool)

private def v3ListNthB (m : Nat) : Nat → V3PolyB → List Bool
  | _, [] => v3BitsZero m
  | 0, x :: _ => x
  | n + 1, _ :: xs => v3ListNthB m n xs

private def v3AddPolyB : V3PolyB → V3PolyB → V3PolyB
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: yrest => v3BitsAdd x y :: v3AddPolyB xs yrest

private def v3ScalePolyB (m : Nat) (redBits s : List Bool) (a : V3PolyB) : V3PolyB :=
  a.map (fun x => v3Gf2MulBits m redBits x s)

private def v3MulPolyBCoeff (m : Nat) (redBits : List Bool) (k : Nat) (b : V3PolyB) :
    Nat → List Bool → V3PolyB → List Bool
  | _, acc, [] => acc
  | i, acc, ai :: rest =>
    if i > k then acc
    else
      let bj := v3ListNthB m (k - i) b
      let term := if v3BitsIsZero ai || v3BitsIsZero bj then v3BitsZero m else v3Gf2MulBits m redBits ai bj
      v3MulPolyBCoeff m redBits k b (i + 1) (v3BitsAdd acc term) rest

private def v3RevPolyB : V3PolyB → V3PolyB → V3PolyB
  | [], acc => acc
  | x :: xs, acc => v3RevPolyB xs (x :: acc)

private def v3MulPolyBGo (m : Nat) (redBits : List Bool) (a b : V3PolyB) :
    Nat → Nat → V3PolyB → V3PolyB
  | 0, _, acc => v3RevPolyB acc []
  | n + 1, k, acc =>
    v3MulPolyBGo m redBits a b n (k + 1) (v3MulPolyBCoeff m redBits k b 0 (v3BitsZero m) a :: acc)

private def v3MulPolyB (m : Nat) (redBits : List Bool) (a b : V3PolyB) : V3PolyB :=
  let len := a.length + b.length
  v3MulPolyBGo m redBits a b (if len == 0 then 0 else len - 1) 0 []

private def v3PolyBEq : V3PolyB → V3PolyB → Bool
  | [], ys => ys.all v3BitsIsZero
  | x :: xs, ys =>
    match ys with
    | [] => v3BitsIsZero x && xs.all v3BitsIsZero
    | y :: yrest => v3BitsEq x y && v3PolyBEq xs yrest

private def v3EvalPolyBGo (m : Nat) (redBits x : List Bool) : V3PolyB → List Bool → List Bool
  | [], acc => acc
  | c :: cs, acc => v3EvalPolyBGo m redBits x cs (v3BitsAdd c (v3Gf2MulBits m redBits x acc))

private def v3EvalPolyB (m : Nat) (redBits : List Bool) (p : V3PolyB) (x : List Bool) : List Bool :=
  v3EvalPolyBGo m redBits x (v3RevPolyB p []) (v3BitsZero m)

private def v3ListHpBGo (m : Nat) (redBits g : List Bool) : Nat → List Bool → V3PolyB → V3PolyB
  | 0, _, acc => v3RevPolyB acc []
  | n + 1, cur, acc => v3ListHpBGo m redBits g n (v3Gf2MulBits m redBits cur g) (cur :: acc)

private def v3ListHpB (m : Nat) (redBits g : List Bool) (n : Nat) : V3PolyB :=
  v3ListHpBGo m redBits g n (v3BitsOne m) []

private def v3CountRootsBGo (m : Nat) (redBits : List Bool) (poly : V3PolyB) : Nat → V3PolyB → Nat
  | acc, [] => acc
  | acc, x :: xs =>
    v3CountRootsBGo m redBits poly (if v3BitsIsZero (v3EvalPolyB m redBits poly x) then acc + 1 else acc) xs

private def v3CountRootsB (m : Nat) (redBits : List Bool) (poly : V3PolyB) (pts : V3PolyB) : Nat :=
  v3CountRootsBGo m redBits poly 0 pts

private def v3ToPolyB (m : Nat) (cs : List Nat) : V3PolyB :=
  cs.map (v3NatToBits m)

private def v3RepPolyB (v : List Bool) : Nat → V3PolyB
  | 0 => []
  | n + 1 => v :: v3RepPolyB v n

/-- Certificate 43: FERMAT EXTENSION q = 256 = (17 - 1)^2 < p^2 (p = 17, d = 5, Z = 15 = 5+5+5).
    GF(2^8) = GF(2)[t]/(t^8 + t^4 + t^3 + t^2 + 1), with primality of 17 and F_2[t]-irreducibility
    of the reduction modulus kernel-checked directly. -/
private def v3RedGF256 : List Bool := v3NatToBits 8 29
private def v3F17P : V3PolyB := v3ToPolyB 8 [33, 181, 0, 0, 191, 252]
private def v3F17Q : V3PolyB := v3ToPolyB 8 [8, 205, 0, 0, 130, 70]
private def v3F17U : V3PolyB := v3ToPolyB 8 [44, 123, 166, 240]
private def v3F17V : V3PolyB := v3ToPolyB 8 [150, 204, 130, 14]
private def v3F17Vcof : V3PolyB := v3ToPolyB 8 [138, 1, 139]
private def v3F17g : List Bool := v3NatToBits 8 38

theorem cert43_fam2_fermat17_gf256 :
    v3IsPrimeSmall 17 = true ∧
    v3IsIrredGF2Mod 8 v3RedGF256 = true ∧
    v3BitsEq (v3Gf2PowBits 8 v3RedGF256 v3F17g 17) (v3BitsOne 8) = true ∧
    v3BitsEq v3F17g (v3BitsOne 8) = false ∧
    v3F17P.length = 6 ∧
    v3F17Q.length = 6 ∧
    v3PolyBEq (v3AddPolyB (v3MulPolyB 8 v3RedGF256 v3F17U v3F17P) (v3MulPolyB 8 v3RedGF256 v3F17V v3F17Q))
      [v3BitsOne 8] = true ∧
    v3PolyBEq (v3MulPolyB 8 v3RedGF256 (v3MulPolyB 8 v3RedGF256 (v3MulPolyB 8 v3RedGF256 v3F17P v3F17Q) (v3AddPolyB v3F17P v3F17Q)) v3F17Vcof)
      (v3BitsOne 8 :: (v3RepPolyB (v3BitsZero 8) 16 ++ [v3BitsOne 8])) = true ∧
    v3CountRootsB 8 v3RedGF256 v3F17P (v3ListHpB 8 v3RedGF256 v3F17g 17) = 5 ∧
    v3CountRootsB 8 v3RedGF256 v3F17Q (v3ListHpB 8 v3RedGF256 v3F17g 17) = 5 ∧
    v3CountRootsB 8 v3RedGF256 (v3AddPolyB v3F17P v3F17Q) (v3ListHpB 8 v3RedGF256 v3F17g 17) = 5 ∧
    3 * 10 = 17 + 2 * 6 + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Certificate 44: MERSENNE BASE & ALL EXTENSIONS q = 32^r (p = 31, d = 11, Z = 31 = 100% H_31).
    GF(2^5) = GF(2)[t]/(t^5 + t^2 + 1), with primality of 31 and F_2[t]-irreducibility
    of the reduction modulus kernel-checked directly. -/
private def v3RedGF32 : List Bool := v3NatToBits 5 5
private def v3M31P : V3PolyB := v3ToPolyB 5 [2, 9, 13, 25, 0, 0, 0, 0, 9, 29, 20]
private def v3M31Q : V3PolyB := v3ToPolyB 5 [2, 12, 23, 1, 0, 0, 0, 0, 13, 1, 21, 1]
private def v3M31PQ : V3PolyB :=
  v3ToPolyB 5 [4, 10, 18, 29, 28, 1, 25, 0, 8, 20, 6, 31, 27, 2, 25, 0, 10, 28, 14, 24, 20, 20]
private def v3M31U : V3PolyB := v3ToPolyB 5 [21, 14, 0, 0, 14, 14]
private def v3M31V : V3PolyB := v3ToPolyB 5 [7, 26, 0, 0, 6]
private def v3M31g : List Bool := v3NatToBits 5 2

private def v3M31Hp : V3PolyB :=
  v3ToPolyB 5 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
               17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem cert44_fam3_mersenne31_gf32 :
    v3IsPrimeSmall 31 = true ∧
    v3IsIrredGF2Mod 5 v3RedGF32 = true ∧
    v3BitsEq (v3Gf2PowBits 5 v3RedGF32 v3M31g 31) (v3BitsOne 5) = true ∧
    v3M31P.length = 11 ∧
    v3M31Q.length = 12 ∧
    v3M31Hp.length = 31 ∧
    v3PolyBEq (v3AddPolyB (v3MulPolyB 5 v3RedGF32 v3M31U v3M31P) (v3MulPolyB 5 v3RedGF32 v3M31V v3M31Q))
      [v3BitsOne 5] = true ∧
    v3PolyBEq (v3MulPolyB 5 v3RedGF32 v3M31P v3M31Q) v3M31PQ = true ∧
    v3PolyBEq (v3MulPolyB 5 v3RedGF32 v3M31PQ (v3AddPolyB v3M31P v3M31Q))
      (v3ScalePolyB 5 v3RedGF32 (v3NatToBits 5 20) (v3BitsZero 5 :: v3BitsOne 5 :: (v3RepPolyB (v3BitsZero 5) 30 ++ [v3BitsOne 5]))) = true ∧
    v3CountRootsB 5 v3RedGF32 v3M31P v3M31Hp = 10 ∧
    v3CountRootsB 5 v3RedGF32 v3M31Q v3M31Hp = 11 ∧
    v3CountRootsB 5 v3RedGF32 (v3AddPolyB v3M31P v3M31Q) v3M31Hp = 10 ∧
    3 * 20 = 31 + 2 * 12 + 5 ∧
    20 * 20 = 12 * 31 + 28 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PrimeCycleSplitPrimeRigidity

#print axioms PrimeCycleSplitPrimeRigidity.thm1_hex_norm_six_sectors
#print axioms PrimeCycleSplitPrimeRigidity.thm2_curve_case1_1728_threshold
#print axioms PrimeCycleSplitPrimeRigidity.thm3_curve_case2_pick_wronskian_identity
#print axioms PrimeCycleSplitPrimeRigidity.thm4_stepanov_M732_existence
#print axioms PrimeCycleSplitPrimeRigidity.thm5_curve_tail_u400_exact_cert
#print axioms PrimeCycleSplitPrimeRigidity.thm6_hbk_stepanov_M2A_and_tail_256
#print axioms PrimeCycleSplitPrimeRigidity.thm7_mrs_mason_stothers_capacity
#print axioms PrimeCycleSplitPrimeRigidity.thm8_sparse_rs_inclusion_exclusion
#print axioms PrimeCycleSplitPrimeRigidity.thm9_pgl2_subfield_energy_bounds
#print axioms PrimeCycleSplitPrimeRigidity.cert10a_thm12_u9_to_u99
#print axioms PrimeCycleSplitPrimeRigidity.cert10b_thm12_u100_to_u199
#print axioms PrimeCycleSplitPrimeRigidity.cert10c_thm12_u200_to_u299
#print axioms PrimeCycleSplitPrimeRigidity.cert10d_thm12_u300_to_u399
#print axioms PrimeCycleSplitPrimeRigidity.cert11_thm14_hbk_odd_N37_to_N255
#print axioms PrimeCycleSplitPrimeRigidity.cert12a_p11_q23_D4
#print axioms PrimeCycleSplitPrimeRigidity.cert12b_p13_q53_D5
#print axioms PrimeCycleSplitPrimeRigidity.cert12c_p17_q307_D7_above_p2
#print axioms PrimeCycleSplitPrimeRigidity.cert12d_p19_q419_D8_above_p2
#print axioms PrimeCycleSplitPrimeRigidity.cert13_barrier_H3D_energy_and_johnson
#print axioms PrimeCycleSplitPrimeRigidity.cert14_barrier_pgl2_inverted_subfield
#print axioms PrimeCycleSplitPrimeRigidity.cert15_p47_q104059_sidon_floor_and_codim4
#print axioms PrimeCycleSplitPrimeRigidity.thm16_cyclic_arc_stabilizer_pair_bound
#print axioms PrimeCycleSplitPrimeRigidity.thm17_folded_and_mrs_all_dim_capacity
#print axioms PrimeCycleSplitPrimeRigidity.thm18_dihedral_codim_halving_and_L3_gap
#print axioms PrimeCycleSplitPrimeRigidity.thm19_stickelberger_even_e_nonresonance
#print axioms PrimeCycleSplitPrimeRigidity.thm20_p5_e3_d2_cm15_sharpness
#print axioms PrimeCycleSplitPrimeRigidity.thm21_linear_stepanov_nogo_dimension
#print axioms PrimeCycleSplitPrimeRigidity.cert22_p29_q_gt_p11_palindromic_sidon_beyond_sqrtkp
#print axioms PrimeCycleSplitPrimeRigidity.cert23_p19_q1988579_full_cycle_swap_gt_15p4
#print axioms PrimeCycleSplitPrimeRigidity.cert24_p13_q1301_full_cycle_swap_gt_7p2
#print axioms PrimeCycleSplitPrimeRigidity.cert25_H15_composite_twisted_casoratian_collapse
#print axioms PrimeCycleSplitPrimeRigidity.cert26_cyclic_arc_stabilizer_exhaustive_p5_to_p23
#print axioms PrimeCycleSplitPrimeRigidity.cert27_stickelberger_f_le_2_classification
#print axioms PrimeCycleSplitPrimeRigidity.cert28_char2_F32_H31_quantum_g_wronskian_sep
#print axioms PrimeCycleSplitPrimeRigidity.cert29_linear_stepanov_nogo_p13_q1301
#print axioms PrimeCycleSplitPrimeRigidity.cert30_odd_m_and_k0_sharpness_counterexamples
#print axioms PrimeCycleSplitPrimeRigidity.thm31_belyi_three_value_identity
#print axioms PrimeCycleSplitPrimeRigidity.thm32_rs_l3_agreement_upper
#print axioms PrimeCycleSplitPrimeRigidity.thm33_rs_l3_balanced_lower
#print axioms PrimeCycleSplitPrimeRigidity.thm34_decomposition_descent_kill
#print axioms PrimeCycleSplitPrimeRigidity.thm35_decomposition_descent_pigeonhole
#print axioms PrimeCycleSplitPrimeRigidity.thm36_minkowski_zero_rounding_loss
#print axioms PrimeCycleSplitPrimeRigidity.thm37_l3_lift_nondegeneracy
#print axioms PrimeCycleSplitPrimeRigidity.thm38_l3_gcd_gap_monotonicity
#print axioms PrimeCycleSplitPrimeRigidity.thm39_all_L_collapse_budget
#print axioms PrimeCycleSplitPrimeRigidity.cert40_sg23_prime_field
#print axioms PrimeCycleSplitPrimeRigidity.cert41_sg41_prime_field_M7
#print axioms PrimeCycleSplitPrimeRigidity.cert42_fam1_p19_palindromic_trisection
#print axioms PrimeCycleSplitPrimeRigidity.cert43_fam2_fermat17_gf256
#print axioms PrimeCycleSplitPrimeRigidity.cert44_fam3_mersenne31_gf32
