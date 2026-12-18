module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.PairTail
import Erdos361.UpperBound.Anchors.A10.P8Packing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The large-minimum self-pair bound on the late Row 16 cutoff band -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

private theorem selfPair_tail_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a t : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha : 1 / 7 ≤ a) (has : a ≤ s) (hat : a ≤ t) (ht : 4 * t ≤ 1 + a)
    (hex : a / 2 < windowMass P a t + windowMass P a t) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let H := 2 * t - 3 * a / 2
  let τ := min s (2 * a)
  have hs : 0 ≤ s := by linarith
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hHtop : H ≤ 1 / 2 - a := by dsimp [H]; linarith
  have hH₂ : H + 2 * s < 1 := by linarith
  have hτa : a ≤ τ := le_min has (by linarith)
  have hτs : τ ≤ s := min_le_left _ _
  have hτa₂ : τ ≤ 2 * a := min_le_right _ _
  obtain ⟨e, b, C, he, hodd, -, -, hC₀, hC, hmiss, hb, htail⟩ :=
    A10.exists_fourfoldPairTail hP h60 (by linarith) (by linarith) le_rfl (by linarith) hex
  have htail' : ∀ c ∈ C, LabelTail U S e c H := by
    simpa only [← two_mul, H] using htail
  obtain ⟨n, hn, hbn⟩ := (h60.and hb).exists
  let _ : NeZero e := ⟨by omega⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  let A := insert 0 (Finset.univ.filter (fun r : ZMod e => 0 < μ r))
  let F := Finset.univ.filter (fun r : ZMod e => 0 < μ r ∧ lam r < τ)
  have hA₀ : 0 ∈ A := Finset.mem_insert_self _ _
  have hFA : F ⊆ A := fun r hr => Finset.mem_insert_of_mem <|
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1⟩
  have hcost (r : ZMod e) (hr : r ∈ A) :
      ∃ z, 0 ≤ z ∧ z < s ∧ LabelCost U S e r z := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨0, le_rfl, by linarith, labelCost_zero e⟩
    have hμ := (Finset.mem_filter.mp hr).2
    obtain ⟨hpack, hleast⟩ := labelPacking (NeZero.pos e) hP hs hL hμ
    exact ⟨lam r, by linarith, by linarith, labelCost_of_leastScale hP.le_atTop hL hμ⟩
  have hmass : (∑ r ∈ A, μ r) = (e : ℝ) * P s := by
    rw [← sum_labelMass hP.toIsProfile hL]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    apply le_antisymm _ (labelMass_nonneg hL r)
    exact le_of_not_gt (fun h => hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, h⟩)))
  have hmU (r : ZMod e) : μ r ≤ s - a := by
    have h := labelMass_le_width (NeZero.pos e) hP hs hL r
    rwa [max_eq_right (sub_nonneg.mpr has)] at h
  by_cases he₇ : e = 7
  · subst e
    have h₂miss : b ∉ C + A + A := by
      intro h
      obtain ⟨_, hu, r, hr, rfl⟩ := Finset.mem_add.mp h
      obtain ⟨c, hc, q, hq, rfl⟩ := Finset.mem_add.mp hu
      obtain ⟨z, hz₀, hz, hzc⟩ := hcost q hq
      obtain ⟨w, _, hw, hwc⟩ := hcost r hr
      have hh := labelTail_add_labelCost (add_nonneg hH hz₀)
        (labelTail_add_labelCost hH (htail' c hc) hzc) hwc
      linarith [one_le_of_labelTail_target hP hb hh]
    have hsupport := A10.halfSupport_twoSlotPacking hodd hn hC₀ hA₀ hC (hbn.symm ▸ h₂miss)
    have hA : A.card ≤ 2 := by omega
    have hAR : (A.card : ℝ) ≤ 2 := by exact_mod_cast hA
    have hsum := Finset.sum_le_sum (s := A) (fun r _ => hmU r)
    rw [hmass, Finset.sum_const, nsmul_eq_mul] at hsum
    have h := mul_le_mul_of_nonneg_right hAR (sub_nonneg.mpr has)
    norm_num at hsum
    linarith
  have he₉ : 9 ≤ e := by obtain ⟨k, hk⟩ := hodd; omega
  have hDcard : e ≤ (C + C).card + 2 :=
    A10.halfSupport_double_card hodd hC₀ hC (hbn.symm ▸ hmiss)
  have hFdisjoint : Disjoint F ((C + C).image (fun r => b - r)) := by
    refine Finset.disjoint_left.mpr (fun r hr hmem => ?_)
    obtain ⟨_, hv, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp hv
    obtain ⟨hμ, hleast⟩ := (Finset.mem_filter.mp hr).2
    have hsum : c + d + r = b := by rw [← heq]; abel
    have hdouble := A10.labelTail_add_labelTail hP.le_atTop hH hH
      (htail' c hc) (htail' d hd)
    have htrip := labelTail_add_labelCost (show 0 ≤ H + H by positivity) hdouble
      (labelCost_of_leastScale hP.le_atTop hL hμ)
    rw [hsum] at htrip
    linarith [one_le_of_labelTail_target hP hb htrip]
  have hFcard : F.card ≤ 2 := by
    have hu := Finset.card_le_univ (F ∪ (C + C).image (fun r => b - r))
    rw [Finset.card_union_of_disjoint hFdisjoint, ZMod.card,
      Finset.card_image_of_injective _ (fun x y h => sub_right_inj.mp h)] at hu
    omega
  have hfiltered : A.filter (· ∈ F) = F := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨hFA hr, hr⟩⟩
  have hsum : (e : ℝ) * P s ≤ A.card * (s - τ) + F.card * (τ - a) := by
    rw [← hmass]
    calc
      _ ≤ ∑ r ∈ A, ((s - τ) + if r ∈ F then τ - a else 0) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hrF : r ∈ F
        · rw [ite_eq_left hrF]
          linarith [hmU r]
        · rw [ite_eq_right hrF, add_zero]
          by_cases hμ : 0 < μ r
          · have hleast : τ ≤ lam r := le_of_not_gt fun h =>
              hrF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ, h⟩)
            linarith [(labelPacking (NeZero.pos e) hP hs hL hμ).1]
          · linarith
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          hfiltered, Finset.sum_const, nsmul_eq_mul]
  have hA_R : (A.card : ℝ) ≤ e := by
    have h := Finset.card_le_univ A
    rw [ZMod.card] at h
    exact_mod_cast h
  have hF_R : (F.card : ℝ) ≤ 2 / 9 * e := by
    have h1 : (9 : ℝ) ≤ e := by exact_mod_cast he₉
    have h2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast hFcard
    linarith
  have hcap : P s ≤ (s - τ) + 2 / 9 * (τ - a) := by
    have hA' := mul_le_mul_of_nonneg_right hA_R (sub_nonneg.mpr hτs)
    have hF' := mul_le_mul_of_nonneg_right hF_R (sub_nonneg.mpr hτa)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos e))
    calc
      _ ≤ _ := hsum
      _ ≤ _ := add_le_add hA' hF'
      _ = _ := by ring
  rcases le_total s (2 * a) with h | h
  · rw [show τ = s from min_eq_left h] at hcap
    linarith
  · rw [show τ = 2 * a from min_eq_right h] at hcap
    linarith

/-- A least scale at least one seventh forces the Row 16 ramp on the late cutoff band. -/
theorem large_self_pair_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60) (ha : 1 / 7 ≤ a) (has : a ≤ s) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  let t := min s ((1 + a) / 4)
  have hat : a ≤ t := le_min has (by linarith)
  have hts : t ≤ s := min_le_left _ _
  have ht : 4 * t ≤ 1 + a := by linarith [min_le_right s ((1 + a) / 4)]
  have ht₂ : t - a ≤ a := by linarith
  have hW : windowMass P a t = P t := by
    unfold windowMass
    rw [Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ ht₂, sub_zero]
  by_cases hex : a / 4 < P t
  · apply selfPair_tail_bound hP h60 hs₀ hs₁ ha has hat ht
    rw [hW]
    linarith
  have hPt : P t ≤ a / 4 := le_of_not_gt hex
  have hPs := Shared.profile_sub_le hP.toIsProfile hts
  have hPa := Shared.profile_sub_le hP.toIsProfile has
  rw [Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ le_rfl, sub_zero] at hPa
  by_cases hlarge : (2 * s - 1 / 6) / 7 ≤ a / 4
  · linarith
  rcases le_total s ((1 + a) / 4) with h | h
  · rw [show t = s from min_eq_left h] at hPt
    linarith
  · rw [show t = (1 + a) / 4 from min_eq_right h] at hPs hPt
    linarith

end Erdos361.Row16
