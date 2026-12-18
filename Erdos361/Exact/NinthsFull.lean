module

public import Erdos361.Exact.NinthsData
import all Erdos361.Exact.SevenEndDonorProjection
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full first band at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A surplus for a triple at period one ninth forces a bounded quotient.
The full first interval supplies its missing target label in the top slot. -/
private theorem ninths_projection (D : NinthsData U S P a) {y : ℕ → ℕ}
    (hy : IsActualPeriod U S y (1 / 9)) (hu : a < 1 / 9) (hf : P (1 / 9) = 1 / 9 - a)
    (t : Fin 3 → ℝ) (htop : t 0 = 4 / 9) (ht : ∀ i, 0 ≤ t i) (hb : ∑ i, t i ≤ 1 + 1 / 9) :
    ∑ i, windowMass P (1 / 9) (t i) ≤ 1 / 9 := by
  classical
  by_contra! hgt
  have hP := D.hP
  obtain ⟨T, _, hlim, hbudget, _, hTZ⟩ := inwardTrim U S P y (1 / 9) (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by norm_num) ht hb
  let M (n : ℕ) := ∑ i, (rowResidues (S n) (y n) (T i n)).card
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (∑ i, windowMass P (1 / 9) (t i))) := by
    simp only [M, Nat.cast_sum, Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hTZ i
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr hgt)
  have hmiss : ∀ᶠ n : ℕ in U, ∃ e ∈ Set.Iic ⌈1 / δ⌉₊,
      0 < e ∧ (n : ZMod e) ∉ rowResidues (S n) e (T 0 n) := by
    filter_upwards [(hM.sub hy.tendsto).eventually (lt_mem_nhds hδ'),
      hy.tendsto.eventually (lt_mem_nhds hy.pos),
      hy.tendsto.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 9 < 1)),
      hy.mem, hP.omits, hbudget, hP.le_atTop (eventually_gt_atTop 0)]
      with n hg hy₀ hy₁ hyS hnS hbud hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hypos : 0 < y n := by
      exact_mod_cast (show (0 : ℝ) < y n by simpa using (lt_div_iff₀ hn').mp hy₀)
    obtain ⟨e, he, hm, hsize⟩ := seven_end_quotient hypos hyS hnS (by decide : 2 ≤ 3)
      (fun i => T i n) 0 hbud
    refine ⟨e, ?_, he, hm⟩
    change δ < (M n : ℝ) / n - (y n : ℝ) / n at hg
    rw [← sub_div, lt_div_iff₀ hn'] at hg
    have hsize' : (M n : ℝ) * e ≤ (e + 1 : ℝ) * y n := by
      exact_mod_cast (show M n * e ≤ (e + 1) * y n from hsize)
    have hbound : (e : ℝ) * δ ≤ 1 := by
      apply le_of_mul_le_mul_right _ hn'
      linarith only [mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg e), hsize',
        (div_lt_iff₀ hn').mp hy₁]
    exact Nat.cast_le.mp (((le_div_iff₀ hδ).mpr hbound).trans (Nat.le_ceil _))
  obtain ⟨e, _, he⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
    (Set.finite_Iic ⌈1 / δ⌉₊)).mp hmiss
  obtain ⟨_, he₀, _⟩ := he.exists
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hgap : 1 / 9 - a - P (1 / 9) + P a < (1 / 9 - a) / e := by
    rw [hf, profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_self, zero_add]
    exact div_pos (sub_pos.mpr hu) (by exact_mod_cast he₀)
  obtain ⟨z, ζ, hz, hζ, _, hζu⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop D.ha) (tendsto_floor_mul_div hP.le_atTop (D.ha.trans hu.le))
    hu (fun n => (n : ZMod e)) hgap
  have hzT := hζ.eventually_lt (hlim 0) (by rw [htop]; linarith)
  obtain ⟨n, ⟨_, hne⟩, ⟨hzS, hze⟩, hlt, hn⟩ :=
    (he.and (hz.and (hzT.and (hP.le_atTop (eventually_gt_atTop 0))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : z n ≤ T 0 n := by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hlt).le
  rw [← hze] at hne
  exact hne (natCast_mem_rowResidues hzS hle)

/-- Two triples and the reversed pair at the top of the first band
force the minimum down to at most one tenth. -/
theorem ninths_full (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 2 / 21 ≤ a) (hu : a < 1 / 9) (hf : P (1 / 9) = 1 / 9 - a) :
    P (1 / 9) - P (1 / 10) = 1 / 90 := by
  have hP := D.hP
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  obtain ⟨y, b, hab, hbu, hpb, hy, _, hmem⟩ :=
    exists_prefixTop hP (by norm_num : (0 : ℝ) ≤ 1 / 9) (by linarith)
  have hb : b = 1 / 9 := by linarith [profile_sub_le hP.toIsProfile hab]
  subst b
  have hy' : IsActualPeriod U S y (1 / 9) :=
    ⟨hmem.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, hy, by linarith⟩
  have h₁ := ninths_projection D hy' hu hf ![4 / 9, 4 / 9, 2 / 9] rfl
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
  have h₂ := ninths_projection D hy' hu hf ![4 / 9, 3 / 9, 3 / 9] rfl
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])
  have h₃ := hc hy' (3 / 9) (2 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Fin.sum_univ_three, windowMass] at h₁ h₂ h₃
  have hle : a ≤ 1 / 10 := by linarith [D.hm]
  linarith [profile_sub_le hP.toIsProfile hle,
    profile_sub_le hP.toIsProfile (by norm_num : (1 : ℝ) / 10 ≤ 1 / 9)]

end Erdos361.Reciprocal
