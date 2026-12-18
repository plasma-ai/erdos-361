module

public import Erdos361.UpperBound.Rows.Row24.SliverTriple
import all Erdos361.UpperBound.Rows.Row24.Sliver
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The packing sliver at equality on the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- On the lower edge of the packing range the first triple gives a strict mass floor.
The second triple uses the actual greatest member of this same prefix. -/
theorem final_packing_sliver (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hs₁ : s < 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a) (ha₁ : a ≤ (4 * s - 1) / 8)
    (heq : P s = (5 * s - 1) / 11) :
    (s - 4 * a) / 8 < P (s - 3 * a) ∧
      ∃ D : PackingPrefix U S P a (s - 3 * a), D.d * D.k ≤ 7 ∧
        (5 * s - 1) / 11 - a ≤ P (s - 3 * a) + max 0 (D.b - (1 - 3 * s + 5 * a)) / 8 := by
  have h4 : 4 * a ≤ s := by linarith
  obtain ⟨ht, hD⟩ := sliverTriple_bounds hP h420 (by linarith) h4 (by linarith)
    (by linarith) (by linarith) (by linarith) hs₁.le
  have hgap : (s - 4 * a) / 8 + max ((4 * s - 1 - 7 * a) / 18) ((4 * s - 8 * a - 1) / 2) <
      (5 * s - 1) / 11 - a := by
    rw [add_max]
    exact max_lt (by linarith) (by linarith)
  have hmass : (s - 4 * a) / 8 < P (s - 3 * a) := by linarith
  have hp : 0 < P (s - 3 * a) := by linarith
  obtain ⟨D⟩ := exists_packingPrefix hP (by linarith) hp
  have hprod : D.d * D.k ≤ 7 := by
    by_contra! h
    have h₈ : (8 : ℝ) ≤ D.d * D.k := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [mul_le_mul_of_nonneg_right h₈ hp.le, D.span, D.b_le, hmass]
  refine ⟨hmass, D, hprod, ?_⟩
  have hd := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hprod
  linarith only [heq, hD D hd]

/-- Both alternatives for the donor mass are weak inequalities in the sliver certificates.
The checked contradiction thus applies at equality as well. -/
theorem final_packing_sliver_lt (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hs₁ : s < 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a) (ha₁ : a ≤ (4 * s - 1) / 8) :
    P s < (5 * s - 1) / 11 := by
  refine lt_of_le_of_ne (profile_le_sliver hP h420 hs₁.le ha₀ ha₁) fun heq => ?_
  obtain ⟨hmass, D, hprod, ht⟩ := final_packing_sliver hP h420 hs₁ ha₀ ha₁ heq
  have hp : 0 < P (s - 3 * a) := by linarith
  have hd₇ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hprod
  have hd : D.d ∣ 420 := by
    have hd₀ := D.d_pos
    generalize D.d = d at hd₀ hd₇ ⊢
    interval_cases d <;> decide
  obtain ⟨q, hq, hl, hr⟩ := packingDonor_threshold hP D.toPrefixDonor h420 hd (by linarith) hp
  obtain ⟨cut, -⟩ := sliverCutAt_exists (sliver_type_mem D.toPrefixDonor hprod)
  rw [show D.b - (1 - 3 * s + 5 * a) = D.b - a - (1 + 4 * a - 3 * s) by ring] at ht
  rcases le_total (D.b - a) (1 + 4 * a - 3 * s) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)] at ht
    have hrows := sliver_constraints D (by linarith) hs₁.le (by linarith) ha₀ ha₁ hp
      (soft := false) ⟨h, by linarith⟩ hl hr
    have hw := witness_sound (cut.checked q hq false) hrows
    norm_num [Form.val_const] at hw
  · rw [max_eq_right (sub_nonneg.mpr h)] at ht
    have hrows := sliver_constraints D (by linarith) hs₁.le (by linarith) ha₀ ha₁ hp
      (soft := true) ⟨h, ht⟩ hl hr
    have hw := witness_sound (cut.checked q hq true) hrows
    norm_num [Form.val_const] at hw


end Erdos361.Reciprocal
