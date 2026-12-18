module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallHoles
import Erdos361.Exact.EighthJoinSmallPrefix
import Erdos361.Exact.FifthRiseMid
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four windows starting at minimum scale one eleventh

Use two copies of the lowest window. Any surplus forces that prefix
onto at most one third of the labels. Otherwise the residual prefix
through one tenth is dense and its fourth sum crosses the switch.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The four windows end two, two, one and zero periods below the switch. -/
private theorem eighth_join_small_word (D : EighthJoinData U S P a)
    (hl : 1 / 11 ≤ a) (hu : a < 1 / 10) (hc : LongThirdCap U S P) :
    1 / 12 - 5 * a / 6 ≤ P (23 / 60 - 3 * a) := by
  have hp := eighth_join_small_prefix D (by linarith) hu
  let s : ℝ := 23 / 60
  have hs : s = 23 / 60 := rfl
  let t : Fin 4 → ℝ := ![s - 2 * a, s - 2 * a, s - a, s]
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  obtain ⟨T, -, hT, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 4 t
    D.hP.toIsProfile hy (tendsto_natCast_div_self D.hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> norm_num [t, s] <;> linarith)
    (by norm_num [t, s, Fin.sum_univ_four]; linarith)
  by_contra! h
  have hsur : a < ∑ i, windowMass P a (t i) := by
    simp [t, Fin.sum_univ_four, windowMass]
    rw [show s - 2 * a - a = s - 3 * a by ring, show s - a - a = s - 2 * a by ring, hs]
    linarith only [D.hm, hp, h]
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  obtain ⟨e, b, A, he, -, hev, -, -, -, hrank, hsub, -⟩ :=
    surplusWord D.hP h420 hy (by decide : 2 ≤ 4) hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) hsur
  have h₁ := Finset.card_le_card (hsub 0 1 le_rfl)
  have h₂ := Finset.card_le_card (hsub 0 2 (by simp [t]; linarith))
  have h₃ := Finset.card_le_card (hsub 0 3 (by simp [t]; linarith))
  rw [Fin.sum_univ_four] at hrank
  refine eighth_join_small_labels D hl hu hc hp (A := A 0) (by omega) (by omega) (hT 0) ?_
  filter_upwards [hev] with n hn z hzn hzT
  rw [← hn.2.2 0, ← ZMod.cast_natCast hn.1 z]
  exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hzn hzT)

/-- The prefix through one tenth has density at least five sixths.
Its step and Lev parameter are one, and the fourth sum forces
a full continuation into the order-five rise. -/
theorem eighth_join_small_eleventh (D : EighthJoinData U S P a)
    (hl : 1 / 11 ≤ a) (hu : a < 1 / 10) (hc : LongThirdCap U S P) : False := by
  have hq := eighth_join_small_word D hl hu hc
  have ha : a ≤ 23 / 60 - 3 * a := by
    by_contra! h
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ h.le] at hq
    linarith
  have hw := profile_sub_le D.hP.toIsProfile ha
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl] at hw
  have hg : P (1 / 9) ≤ P (1 / 10) := eighth_join_small_gap D hl hc
  have hp := hq.trans ((profile_monotone D.hP.toIsProfile
    (show 23 / 60 - 3 * a ≤ 1 / 9 by linarith)).trans hg)
  have hp₀ : 0 < P (1 / 10) := by linarith
  obtain ⟨X⟩ := A10.exists_prefixDonor D.hP (by norm_num) hp₀
  have hdk : X.d * X.k ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
    linarith only [hu, hp, X.span, X.b_le, mul_le_mul_of_nonneg_right h₂ hp₀.le]
  have hd := le_antisymm ((Nat.le_mul_of_pos_right X.d X.k_pos).trans hdk) X.d_pos
  have hk := le_antisymm ((Nat.le_mul_of_pos_left X.k X.d_pos).trans hdk) X.k_pos
  have hspan := X.span
  norm_num [hd, hk] at hspan
  have hfill : ∀ᶠ n in U, ∀ z : ℕ, (X.lower 4 n : ℝ) ≤ z →
      (z : ℝ) ≤ X.upper 4 n → z ∈ S n := by
    filter_upwards [X.contains 4 (by omega)] with n hn z hz hz'
    have : Subsingleton (ZMod X.d) := by rw [hd]; infer_instance
    exact hn z (Subsingleton.elim _ _) (by exact_mod_cast hz) hz'
  have he := profile_eq_add_of_filled D.hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 23 / 60)
    (by norm_num : (23 : ℝ) / 60 ≤ 29 / 75) (X.lower_limit 4) (X.upper_limit 4)
    (by norm_num [hd, hk]; linarith only [hw, hq, hp, X.b_le])
    (by norm_num [hd, hk]; linarith only [hspan, hp, hl]) hfill
  have hi := profile_sub_le D.hP.toIsProfile (by norm_num : (23 : ℝ) / 60 ≤ 77 / 200)
  have hj := profile_sub_le D.hP.toIsProfile (by norm_num : (77 : ℝ) / 200 ≤ 29 / 75)
  have E : FifthRiseData U S P a (77 / 200) (29 / 75) :=
    ⟨D.hP, D.hS.mono fun _ h => ⟨(by decide : 420 ∣ 4620).trans h.1, h.2⟩,
      by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
      by linarith only [hi, hj, D.hm, he], by linarith only [D.hm, he],
      23 / 60, le_rfl, by norm_num, by linarith only [D.hm]⟩
  exact fifth_rise_mid E (by linarith) (by linarith)

end Erdos361.Reciprocal
