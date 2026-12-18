module

public import Erdos361.UpperBound.SeedTail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational certificates for lower bounds on the middle score functions -/

@[expose] public section

namespace Erdos361

/-- The three kinds of lower constructions used on the middle interval. -/
inductive MiddleScore where
  | seed (k : ℕ)
  | ramp (p : ℕ)
  | four
  deriving DecidableEq, Repr

namespace MiddleScore

/-- The thirteen middle constructions before restricting the target. -/
def all : List MiddleScore :=
  [.seed 2, .seed 3, .seed 4, .seed 5, .seed 7, .seed 10,
   .ramp 2, .ramp 3, .ramp 5, .ramp 7, .ramp 11, .ramp 13, .four]

/-- A construction is available if its defining divisibility test holds. -/
def Available (d : MiddleScore) (n : ℕ) : Prop :=
  match d with
  | .seed k => 0 < k
  | .ramp p => Nat.Prime p ∧ ¬ p ∣ n
  | .four => ¬ 4 ∣ n

instance (d : MiddleScore) (n : ℕ) : Decidable (d.Available n) := by
  cases d <;> unfold Available <;> infer_instance

/-- The actual real score of the chosen construction. -/
noncomputable def value (d : MiddleScore) (s : ℝ) : ℝ :=
  match d with
  | .seed k => reciprocalSeedScore k s
  | .ramp p => primeRampScore p s
  | .four => s / 4

/-- The rational certificate keeps precisely the terms active at its sample r. -/
def witness (d : MiddleScore) (r x : ℚ) : ℚ :=
  match d with
  | .seed k => ∑ j ∈ Finset.Icc 1 k,
      if (j : ℚ) / (k + 1 : ℕ) ≤ r then min x ((j : ℚ) / k) - (j : ℚ) / (k + 1 : ℕ) else 0
  | .ramp p => (∑ j ∈ Finset.range p,
      if (j : ℚ) / (p - 1 : ℕ) ≤ r then x - (j : ℚ) / (p - 1 : ℕ) else 0) / p
  | .four => x / 4

/-- Each available construction contributes its score to the full candidate. -/
theorem value_le_candidate (d : MiddleScore) {n : ℕ} {s : ℝ} (hav : d.Available n)
    (hs : 0 < s) (hu : s ≤ 1 / 2) : d.value s ≤ lowCutoffCandidate s n := by
  classical
  cases d with
  | seed k =>
    have hk : k ≠ 0 := Nat.ne_of_gt hav
    apply LE.le.trans _ (constructionScore_le_lowCutoffCandidate hs hu n k)
    unfold constructionScore value
    split_ifs <;> first | exact le_rfl | exact le_max_left .. | contradiction
  | ramp p =>
    obtain ⟨hp, hd⟩ := hav
    apply LE.le.trans _ (constructionScore_le_lowCutoffCandidate hs hu n p)
    simp [constructionScore, value, hp.ne_zero, hd, hp]
  | four =>
    have hd : ¬4 ∣ n := hav
    have hpow : ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ 4 = p^a := ⟨2, 2, by decide, by decide, rfl⟩
    apply LE.le.trans _ (constructionScore_le_lowCutoffCandidate hs hu n 4)
    simp only [constructionScore, value, ite_eq_right (by decide : (4 : ℕ) ≠ 0),
      ite_eq_right hd, ite_eq_right (by decide : ¬ Nat.Prime 4), ite_eq_left hpow,
      Nat.cast_ofNat, le_max_right]

end MiddleScore

/-- Seed score with the active bands selected at a fixed cutoff. -/
noncomputable def frozenSeedScore (k : ℕ) (r x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, if (j : ℝ) / (k + 1 : ℕ) ≤ r then
    min x ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ) else 0

/-- Ramp score with the active bands selected at a fixed cutoff. -/
noncomputable def frozenRampScore (p : ℕ) (r x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p, if (j : ℝ) / (p - 1 : ℕ) ≤ r then
    x - (j : ℝ) / (p - 1 : ℕ) else 0) / p

theorem frozenSeedScore_concave {a b u v : ℝ} (k : ℕ) (r : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
    u * frozenSeedScore k r a + v * frozenSeedScore k r b ≤
      frozenSeedScore k r (u * a + v * b) := by
  have hconst (z : ℝ) : u * z + v * z = z := by rw [← add_mul, hsum, one_mul]
  have hterm (q l : ℝ) :
      u * (min a q - l) + v * (min b q - l) ≤ min (u * a + v * b) q - l := by
    have hmin : u * min a q + v * min b q ≤ min (u * a + v * b) q := by
      apply le_min
      · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left a q) hu)
          (mul_le_mul_of_nonneg_left (min_le_left b q) hv)
      · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right a q) hu)
          (mul_le_mul_of_nonneg_left (min_le_right b q) hv)).trans_eq (hconst q)
    linarith only [hmin, hconst l]
  unfold frozenSeedScore
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · exact hterm _ _
  · simp

-- The ramp is affine, so the signs of the convex weights play no role.
set_option linter.unusedVariables false in
theorem frozenRampScore_concave {a b u v : ℝ} (p : ℕ) (r : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
    u * frozenRampScore p r a + v * frozenRampScore p r b ≤
      frozenRampScore p r (u * a + v * b) := by
  unfold frozenRampScore
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · have hconst (z : ℝ) : u * z + v * z = z := by rw [← add_mul, hsum, one_mul]
    linarith only [hconst ((j : ℝ) / (p - 1 : ℕ))]
  · simp

namespace MiddleScore

private noncomputable def frozen (d : MiddleScore) (r x : ℝ) : ℝ :=
  match d with
  | .seed k => frozenSeedScore k r x
  | .ramp p => frozenRampScore p r x
  | .four => x / 4

private theorem frozen_le_value (d : MiddleScore) (r x : ℝ) : d.frozen r x ≤ d.value x := by
  cases d with
  | seed k =>
    unfold frozen frozenSeedScore value reciprocalSeedScore
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  | ramp p =>
    unfold frozen frozenRampScore value primeRampScore
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> simp
  | four => exact le_rfl

private theorem cast_witness (d : MiddleScore) (r x : ℚ) :
    (d.witness r x : ℝ) = d.frozen r x := by
  have htest (j t : ℕ) : (j : ℚ) / t ≤ r ↔ (j : ℝ) / t ≤ (r : ℝ) := by
    rw [← Rat.cast_le (K := ℝ) (p := (j : ℚ) / t) (q := r)]
    push_cast
    rfl
  cases d <;> simp only [witness, frozen, frozenSeedScore, frozenRampScore, Rat.cast_sum,
    Rat.cast_div, apply_ite, Rat.cast_sub, Rat.cast_min, Rat.cast_natCast, Rat.cast_zero,
    Rat.cast_ofNat, htest]

private theorem frozen_concave (d : MiddleScore) (r : ℝ) {u v a b : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
    u * d.frozen r a + v * d.frozen r b ≤ d.frozen r (u * a + v * b) := by
  cases d with
  | seed k => exact frozenSeedScore_concave k r hu hv hsum
  | ramp p => exact frozenRampScore_concave p r hu hv hsum
  | four => dsimp [frozen]; linarith

/-- Two rational endpoint checks certify an affine lower bound throughout the cell. -/
theorem certifies_value (d : MiddleScore) (a b r m h : ℚ) {s : ℝ}
    (hleft : m*a+h ≤ d.witness r a) (hright : m*b+h ≤ d.witness r b)
    (has : (a : ℝ) ≤ s) (hsb : s ≤ (b : ℝ)) : (m : ℝ)*s+h ≤ d.value s := by
  have hl : (m : ℝ)*a+h ≤ d.frozen r a := by
    rw [← cast_witness]
    exact_mod_cast hleft
  have hr : (m : ℝ)*b+h ≤ d.frozen r b := by
    rw [← cast_witness]
    exact_mod_cast hright
  apply LE.le.trans _ (frozen_le_value d r s)
  rcases (has.trans hsb).eq_or_lt with heq | hab
  · have he : s = (a : ℝ) := le_antisymm (hsb.trans heq.ge) has
    simpa only [he] using hl
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr hab
  let u : ℝ := ((b : ℝ) - s) / ((b : ℝ) - a)
  let v : ℝ := (s - (a : ℝ)) / ((b : ℝ) - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hsb) hba.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr has) hba.le
  have hs : u+v = 1 := by
    dsimp [u, v]
    field_simp [hba.ne']
    ring
  have hx : u*(a : ℝ)+v*b = s := by
    dsimp [u, v]
    field_simp [hba.ne']
    ring
  calc
    (m : ℝ)*s+h = m*(u*a+v*b)+(u+v)*h := by rw [hx, hs, one_mul]
    _ = u*(m*a+h)+v*(m*b+h) := by ring
    _ ≤ u*d.frozen r a+v*d.frozen r b :=
      add_le_add (mul_le_mul_of_nonneg_left hl hu) (mul_le_mul_of_nonneg_left hr hv)
    _ ≤ d.frozen r (u*a+v*b) := frozen_concave d r hu hv hs
    _ = d.frozen r s := congrArg (d.frozen r) hx

/-- An available construction certifies the same lower bound for the full candidate. -/
theorem certifies (d : MiddleScore) {n : ℕ} (hav : d.Available n) (a b r m h : ℚ) {s : ℝ}
    (hleft : m*a+h ≤ d.witness r a) (hright : m*b+h ≤ d.witness r b)
    (has : (a : ℝ) ≤ s) (hsb : s ≤ (b : ℝ)) (hs : 0 < s) (hu : s ≤ 1 / 2) :
    (m : ℝ)*s+h ≤ lowCutoffCandidate s n :=
  (d.certifies_value a b r m h hleft hright has hsb).trans (d.value_le_candidate hav hs hu)

end MiddleScore

end Erdos361
