module

public import Erdos361.UpperBound.Rows.Row6.O1
import Erdos361.Certificates.Row6O1.Interval0
import Erdos361.Certificates.Row6O1.Interval1
import Erdos361.Certificates.Row6O1.Interval2
import Erdos361.Certificates.Row6O1.Interval3
public import Erdos361.UpperBound.Rows.Row6.O1Donor
import Erdos361.UpperBound.Rows.Row6.O1Eight
import Erdos361.UpperBound.Rows.Row6.O1GapRows
import Erdos361.UpperBound.Rows.Row6.O1Growth
import Erdos361.UpperBound.Rows.Row6.O1GrowthDouble
import Erdos361.UpperBound.Rows.Row6.O1Small
import Erdos361.UpperBound.Rows.Row6.O1Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import all Erdos361.UpperBound.Rows.Row6.O1Cover
import Erdos361.Exact.FinalParityEdge
import Erdos361.Exact.FinalParitySound
import Erdos361.Exact.FinalParityCommon
import Erdos361.Exact.FinalParityGaps
import Erdos361.Exact.FinalMidPhaseO1
import Erdos361.Exact.FinalPair

/-! # Low-product donors on the last O1 interval -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Certificates Certificates.Row6O1 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The branch corresponding to an existing donor is selected from its checked interval. -/
private theorem o1_lev_interval_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (D : O1Donor U S P a) (hdk : D.d * D.k ≤ 7) {lo hi p0 : NQ} {small eight : Case}
    {levs : List Case} (hiv : intervalOK lo hi p0 small eight levs = true)
    (hmar : ∀ c ∈ levs, c ∈ casesO1)
    (hrows : levs.all acceptsLevRows = true) (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ hi.val)
    (hp0 : (p0.val : ℝ) ≤ P (37 / 84 - 4 * a)) : False := by
  have ha : 0 < a := by linarith
  have ha' : 1 / 25 ≤ a := by linarith
  have hd : D.d < 8 := by nlinarith [D.k_pos]
  have hstep := D.smallStep hd
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcaps : Row6Mid.ShortCaps U S P :=
    fun _ _ hy _ => Reciprocal.final_windowPairCap hP hclass hm ha' hy
  have h4 := Reciprocal.final_o1_nosat hP hclass hm ha₁ ha₂
  obtain ⟨g, t, htype, hlev⟩ := D.levType hP hclass ha.le hdk
  obtain ⟨⟨-, -, hall⟩, htypes⟩ := intervalOK_cases hiv
  obtain ⟨c, hc, hct⟩ := htypes _ htype
  obtain ⟨hok, hclo, hchi, hcp0⟩ := hall c (by simp [hc])
  have hcl := hclo.trans hlo
  have hch := hhi.trans hchi
  have hcp' : (c.p0.val : ℝ) = p0.val := by exact_mod_cast hcp0
  have hcp : (c.p0.val : ℝ) ≤ P (37 / 84 - 4 * a) := hcp'.trans_le hp0
  have hkind : c.kind = .lev D.d D.k g t ∨ c.kind = .empty D.d D.k g t := by
    cases h : c.kind <;> simp_all [Kind.type]
  have hcons := o1_lev_cons D hkind hcl hch hcp hlev
  rcases hkind with hkind | hkind
  swap
  · exact False.elim (o1_lev_empty_false hkind hok hcons)
  have hcRows := List.all_eq_true.mp hrows c hc
  simp only [acceptsLevRows, hkind] at hcRows
  have hedge : c.kind.type = some (2, 1, 1, 10) ∨ c.kind.type = some (2, 2, 1, 10) →
      0 < 3 / 28 - 5 / 4 * a - P (37 / 84 - 4 * a) := by
    rw [hct]
    simp only [Option.some.injEq, Prod.mk.injEq]
    rintro (⟨hd, hk, rfl, rfl⟩ | ⟨hd, hk, rfl, rfl⟩)
    · exact Reciprocal.final_parity_edge hP hclass hm D ha₂ hd (Or.inl hk) hlev
    · exact Reciprocal.final_parity_edge hP hclass hm D ha₂ hd (Or.inr hk) hlev
  have hmargin := List.all_eq_true.mp parityMargins c (hmar c hc)
  refine hm.not_lt (c.sound_strict hok hcl hch hcons rfl hmargin hedge fun r hr hst hg => ?_)
  have hmem := List.all_eq_true.mp hcRows r hr
  obtain ⟨q, r⟩ := r
  cases r <;> simp only [levRow, Bool.false_eq_true] at hmem
  · exact o1_site hP _ _ _
  · exact o1_zero hP _ _
  · exact o1_pos hP _ _
  · exact o1_translate hP ha _ hg
  · exact o1_reflect hP ha _ hg
  · exact o1_sumgrowth hP ha _ hst hg
  · exact o1_sumreflect hP ha _ hst hg
  · rw [hkind]
    exact o1_density_lev hP ha D hg
  · obtain ⟨rfl, ⟨rfl, hk⟩ | ⟨rfl, hd, hk⟩⟩ := of_decide_eq_true hmem
    · rw [hkind]
      exact o1_growth_two_row hP D hk
    · rw [hkind]
      exact o1_growth_three_row hP D hd hk
  · exact o1_wmon hP ha _ hg
  · exact o1_gap_eq hP ha (by linarith) hcaps hm.ge _ (of_decide_eq_true hmem) hg
  · exact o1_pair_eq hP hclass hm ha' ha₂ _ hst hg
  · exact o1_T4 hP ha' ha₂ h4 _ hg
  · simp [hkind, Row.static] at hst
    exact o1_pure hP h420 ha₁ ha₂ hstep _ hst.1 hg
  · simp [hkind, Row.static] at hst
    exact o1_soft hP h420 ha₁ ha₂ hstep _ hst.1 hg
  · exact o1_g31 hP hclass ha' _ hst hg

theorem o1_low_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (D : O1Donor U S P a) (hdk : D.d * D.k < 8)
    (hsmall : ¬ P (37 / 84 - 4 * a) ≤
      if a ≤ 79 / 1000 then 1 / 250 else if a ≤ 2 / 25 then 7 / 2000
      else if a ≤ 81 / 1000 then 3 / 1000 else 1 / 500) : False := by
  let hcase {lo hi p0 : NQ} {small eight : Case} {levs : List Case} :=
    @o1_lev_interval_eq U S P a hP hclass hm ha₁ ha₂ D (by omega) lo hi p0 small eight levs
  have h := lt_of_not_ge hsmall
  split_ifs at h with h₁ h₂ h₃
  · exact hcase interval_0_ok
      (by intro c hc; simp only [casesO1, List.mem_append]; tauto) (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)
  · exact hcase interval_1_ok
      (by intro c hc; simp only [casesO1, List.mem_append]; tauto) (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)
  · exact hcase interval_2_ok
      (by intro c hc; simp only [casesO1, List.mem_append]; tauto) (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)
  · exact hcase interval_3_ok
      (by intro c hc; simp only [casesO1, List.mem_append]; tauto) (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)

end Erdos361.Row6
