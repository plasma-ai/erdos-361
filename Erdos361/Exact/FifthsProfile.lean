module

public import Erdos361.Exact.FifthsControl
import Erdos361.Exact.FifthsLarge
import Erdos361.Exact.FifthsMid
import Erdos361.Exact.FifthsTenth
import Erdos361.Exact.FourSmall
import Erdos361.Exact.FourZero
import Erdos361.Exact.SevenEndpoint
import Erdos361.Exact.SevenRampZero
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Equality in the prefix bound at two fifths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Equality on the ramp strictly before the join rules out the
interval alternative at the join. -/
theorem seven_ramp_endpoint {s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hl : 2 / 5 ≤ s) (hu : s < 11 / 24)
    (hm : P s = (3 * s - 1 / 2) / 7) (he : 1 / 8 ≤ P (11 / 24)) :
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (11 / 24) 7 μ lam ∧ μ 0 = 11 / 24 := by
  apply (seven_endpoint_profile hP hS he ha).resolve_left
  intro hz
  linarith [Shared.profile_sub_le hP.toIsProfile (show 1 / 3 ≤ s by linarith)]

/-- At positive scale below two fifteenths the reverse pair reaches
the order-seven join. The tight budget occurs only at one tenth. -/
private theorem fifths_small (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hb : a < 2 / 15) (hm : P (2 / 5) = 1 / 10) :
    1 / 8 ≤ P (11 / 24) := by
  by_cases he : a = 1 / 10
  · subst a
    exact fifths_tenth hP hS hm
  let s : ℝ := 2 / 5
  have hs : 0 < s := by unfold s; norm_num
  have hpos : 0 < ⌈s / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (s / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ s / a)
  rw [hK, Nat.cast_succ] at hlow hhigh
  have haK := (div_le_iff₀ ha).mp hlow
  have hKa := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  have hroom : 3 * s - 1 < ((K : ℝ) - 1) * a := by
    unfold s at *
    rcases lt_or_gt_of_ne he with h | h
    · linarith
    have hlt : (3 : ℝ) < K + (1 : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith) ha.le
    have : 3 < K + 1 := by exact_mod_cast hlt
    have hk : (3 : ℝ) ≤ K := by exact_mod_cast (show 3 ≤ K by omega)
    linarith [mul_le_mul_of_nonneg_right hk ha.le]
  have hg := four_small_growth hP hS ha hKa haK hroom
    (by unfold s; linarith) (show s < 11 / 24 by unfold s; norm_num)
  unfold s at hg
  linarith

/-- Unless the ramp reaches the join, the quarter bound persists on
a right neighborhood. This forces equality back to one quarter. -/
private theorem fifths_zero (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (2 / 5) = 1 / 10) (he : P (11 / 24) < 1 / 8) :
    1 / 16 ≤ P (1 / 4) ∧ (∀ᶠ n in U, ¬ 4 ∣ n) := by
  let b := 2 / 5 + min (1 / 100) (1 / 8 - P (11 / 24))
  have hs : 2 / 5 < b := lt_add_of_pos_right _ (lt_min (by norm_num) (by linarith))
  have hupper (u : ℝ) (hl : 2 / 5 ≤ u) (hu : u ≤ b) : P u ≤ u / 4 := by
    by_contra! h
    unfold b at hu
    have h₁ := min_le_left (1 / 100) (1 / 8 - P (11 / 24))
    have h₂ := min_le_right (1 / 100) (1 / 8 - P (11 / 24))
    linarith [seven_ramp_zero hP hS (by linarith : 0 < u) (by linarith) h]
  have hq := four_zero_mass hP (hS.mono fun _ h => h.2) hs hupper (by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  refine ⟨by linarith, Ultrafilter.eventually_not.mpr ?_⟩
  intro h4
  have h60 : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n) := by
    filter_upwards [hS, h4] with n hn h
    exact ⟨by omega, hn.2⟩
  have hcap := (Row15.scaled_all (by norm_num) le_rfl).profile_le hP h60 le_rfl (by norm_num)
  linarith [Shared.profile_sub_le hP.toIsProfile (by norm_num : (37 : ℝ) / 150 ≤ 1 / 4)]

theorem fifths_profile : FifthsProfile := by
  intro U S P a hP hS ha hm
  rcases le_or_gt (3 / 20) a with h | h
  · exact Or.inl (fifths_large hP hS h hm)
  rcases le_or_gt (2 / 15) a with h' | h'
  · exact False.elim (fifths_mid hP hS h' h hm)
  right
  rcases le_or_gt (1 / 8) (P (11 / 24)) with he | he
  · exact Or.inr (seven_ramp_endpoint hP hS ha le_rfl (by norm_num) (by linarith) he)
  rcases ha.eq_or_lt with rfl | hp
  · exact Or.inl (fifths_zero hP hS hm he)
  exact False.elim (he.not_ge (fifths_small hP hS hp h' hm))

end Erdos361.Reciprocal
