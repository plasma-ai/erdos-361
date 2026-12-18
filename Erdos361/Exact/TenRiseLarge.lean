module

public import Erdos361.Exact.TenRiseData
import all Erdos361.Exact.TenProfileLarge
import Erdos361.Exact.TenProfilePositive
import Erdos361.Exact.TenProfileProjection
import Erdos361.Exact.ZeroAffine
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The minimum on the rising order-ten interval

At zero scale the full interval would extend to three tenths.
At positive scale, moving a little budget from another slot into
the full interval gives the projected word bound at its left endpoint.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A full interval starting at the left endpoint forces positive scale. -/
theorem ten_rise_positive (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (htail : P s - P (921 / 3080) = s - 921 / 3080) : 0 < a := by
  by_contra! ha
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun n =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)
  obtain rfl := le_antisymm ha ha₀
  have hfull := zero_affine_right hP (hS.mono fun _ hn => hn.2) (by norm_num) hl
    (q := 1) (r := P (921 / 3080) - 921 / 3080)
    (fun _ h _ => by linarith [profile_sub_le hP.toIsProfile h]) (by linarith) hu.le
  exact lt_irrefl _ (ten_profile_positive hP hS
    (by linarith [profile_sub_le hP.toIsProfile (hl.trans hu).le]))

/-- Shift the first positive cutoff down to raise the endpoint slot.
The projected mass lost in that shift can be arbitrarily small. -/
theorem ten_rise_projection (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 921 / 3080 < s) (_hu : s < 3 / 10)
    (htail : P s - P (921 / 3080) = s - 921 / 3080) (ha : 0 < a) :
    TenRiseProjection P a := by
  have hbound := windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)
  intro t ht hb
  change windowMass P a (921 / 3080) + (t.map (windowMass P a)).sum ≤ a
  induction t with
  | nil => simpa using (hbound.2.2 (921 / 3080)).2
  | cons y ys ih =>
    rcases (ht y (by simp)).1.eq_or_lt with hzero | hy
    · have hz : windowMass P a y = 0 := by
        rw [windowMass, profile_of_nonpos hP.toIsProfile hzero.ge,
          profile_of_nonpos hP.toIsProfile (by linarith), sub_self]
      rw [List.map_cons, List.sum_cons, hz, zero_add]
      exact ih (fun z hz => ht z (List.mem_cons_of_mem _ hz)) (by rw [List.sum_cons] at hb; linarith)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := exists_between (lt_min hy (lt_min (sub_pos.mpr hl) hε))
    obtain ⟨hdy, hd⟩ := lt_min_iff.mp hd
    obtain ⟨hds, hde⟩ := lt_min_iff.mp hd
    have hpos : (921 : ℝ) / 3080 < 921 / 3080 + δ := by linarith
    have hfill : P (921 / 3080 + δ) - P (921 / 3080) = 921 / 3080 + δ - 921 / 3080 := by
      linarith [profile_sub_le hP.toIsProfile hpos.le,
        profile_sub_le hP.toIsProfile (by linarith : 921 / 3080 + δ ≤ s)]
    let w := (921 / 3080 + δ) :: (y - δ) :: ys
    have hnonneg : ∀ i, 0 ≤ w.get i := by
      intro i
      rcases List.mem_cons.mp (List.get_mem w i) with h | h
      · rw [h]
        linarith
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        linarith
      exact (ht _ (List.mem_cons_of_mem _ h)).1
    have hsum : ∑ i, w.get i ≤ 1 + a := by
      rw [← List.sum_ofFn, List.ofFn_get]
      simp only [w, List.sum_cons] at hb ⊢
      linarith
    have hh : 2 ≤ w.length := by simp [w]
    have h := ten_projection_word hP (hS.mono fun _ hn => hn.1) ha (by norm_num) hpos hfill
      hh w.get ⟨0, by omega⟩ rfl hnonneg hsum
    rw [← List.sum_ofFn] at h
    change (List.ofFn (windowMass P a ∘ w.get)).sum ≤ a at h
    rw [← List.map_ofFn, List.ofFn_get] at h
    simp only [w, List.map_cons, List.sum_cons] at h ⊢
    linarith only [h, hde, hbound.1 hpos.le, hbound.2.1 (y - δ) y (by linarith)]

/-- A projected word with three equal slots and reflection about the
omitted target less four minima rule out the large scales. -/
theorem ten_rise_large (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (921 / 3080) = 3 / 56) (hproj : TenRiseProjection P a) :
    a < (1 - 921 / 3080) / 5 := by
  by_contra! ha
  have ha' : a < 1 / 5 := by
    by_contra! h
    have h2 := hS.mono fun _ hn => (by decide : 2 ∣ 420).trans hn.1
    linarith [ten_half_reflect hP h2 h,
      profile_monotone hP.toIsProfile (by norm_num : (921 : ℝ) / 3080 ≤ 3 / 10)]
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  by_cases h : 4 * (921 / 3080) - 1 ≤ a
  · have hword := hproj [921 / 3080, 921 / 3080, 921 / 3080] (by norm_num)
      (by simp; linarith)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hzero _ (by linarith : 921 / 3080 - a ≤ a)] at hword
    linarith
  let t := (1 + a - 921 / 3080) / 3
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 921 / 3080 := by unfold t; linarith
  have ht'' : t - a ≤ a := by unfold t; linarith
  have hword := hproj [t, t, t] (by simp [ht, ht']) (by simp; unfold t; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hzero _ ht''] at hword
  have hsize := profile_sub_le hP.toIsProfile ht'
  have hp : 1 / 55 ≤ P (921 / 3080 - a) := by unfold t at *; linarith
  have hlt : a ≤ 921 / 3080 - a := by
    by_contra! h
    linarith [hzero _ h.le]
  have hbound := profile_sub_le hP.toIsProfile hlt
  rw [hzero _ le_rfl] at hbound
  obtain ⟨homit, hlim⟩ := omittedPeriodMultiple hP (leastPositive_actualPeriod hP
    (by linarith)) 4
  have href : P (921 / 3080) - P t + (P (1 - 4 * a - t) - P (1 - 4 * a - 921 / 3080)) ≤
      921 / 3080 - t := by
    have heq : 1 - 4 * a = 2 * ((1 - 4 * a) / 2) := by ring
    rw [heq]
    apply pairCountOmittedLimit hP.toIsProfile homit _ ht ht'
    rw [← heq]
    simpa only [Int.cast_sub, Int.cast_mul, Nat.cast_ofNat] using hlim
  rw [hzero _ (by linarith : 1 - 4 * a - 921 / 3080 ≤ a)] at href
  have hshift := profile_sub_le hP.toIsProfile
    (show 1 - 4 * a - t ≤ 921 / 3080 - a by unfold t; linarith)
  unfold t at *
  linarith

end Erdos361.Reciprocal
