/-
  PrimeCycleSplitPrimeRigidity.lean
  Standalone ZERO-IMPORT, ZERO-`set_option`, STRICTLY ZERO-AXIOM (`[]`),
  ZERO-`sorry`, ZERO-`native_decide` Lean 4.37.1 formalization and external-`leanchecker`
  certification for:
  "Intrinsic Positive-Characteristic Rigidity and Structural Boundaries on Split Prime Cycles"

  Scope honesty:
  - Part 1 (9 universal symbolic theorems over Nat/Bool) certifies the algebraic and
    arithmetic inequality backbones of Theorems 1.2, 1.3, 1.4, 1.5, and 2.1.
  - Part 2 (12 self-certifying computational theorems) certifies the finite rational
    parameter tables (u in [9, 399] for Theorem 1.2; all 110 odd N in [37, 255] with
    explicit termination head check y >= N for Theorem 1.4) and all concrete finite-field
    witnesses with deterministic primality, coprimality, exact degrees, both theta-Wronskian
    congruences mod (X^p - 1), explicit quadratic non-residue / irreducibility checks,
    both odd- and even-characteristic PGL_2-inverted subfield energies, and the exact
    Sidon-floor / codimension-4 audit of (p = 47, q = 104059).
  - Analytic, geometric, and polynomial-ring steps (Minkowski's theorems, Pick's theorem,
    prime-field Wronskian nonvanishing, Mason-Stothers, and Karamata-Cauchy-Schwarz)
    are proved in full in the accompanying manuscript `main.tex`.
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
