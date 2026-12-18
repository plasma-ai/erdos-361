module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Reciprocal.Lower
public import Erdos361.UpperBound.General.Labels
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting missing multiples of seven

Above the core, each multiple missing from the avoiding set is charged
either to a missing site of the submonoid or to a member outside the core.
We use the larger endpoint to allow a moving cutoff.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem seven_count {M E : ℕ} {A B : Finset ℕ} {S : AddSubmonoid ℕ}
    (hA : A ⊆ Finset.Icc 1 M) (hB : B ⊆ A ∧ ∀ x ∈ B, x ∈ S) :
    7 * (multiplesInInterval M 7 \ A).card + 7 * (labelMembers S E 7 0).card + 7 * B.card ≤
      max M E + 7 * semigroupPrefixCard S (max M E) := by
  let D := multiplesInInterval M 7 \ A
  let F := labelMembers S E 7 0
  let Y := (Finset.Icc 1 (max M E)).filter (· ∈ S)
  have hmulti : D ∪ F ⊆ multiplesInInterval (max M E) 7 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hd | hf
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hd).1
      obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi₀, by omega⟩, rfl⟩
    · obtain ⟨hx₀, hx₁, _, hz⟩ := mem_labelMembers.mp hf
      have hv := (ZMod.natCast_eq_zero_iff x 7).mp hz
      exact Finset.mem_image.mpr ⟨x / 7, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hx₀ hv) (by decide), by omega⟩, Nat.mul_div_cancel' hv⟩
  have hinter : D ∩ F ⊆ Y \ B := by
    intro x hx
    obtain ⟨hd, hf⟩ := Finset.mem_inter.mp hx
    obtain ⟨hx₀, hx₁, hxS, _⟩ := mem_labelMembers.mp hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx₀, by omega⟩, hxS⟩, fun hb => (Finset.mem_sdiff.mp hd).2 (hB.1 hb)⟩
  have hBY : B ⊆ Y := by
    intro x hx
    obtain ⟨hx₀, hx₁⟩ := Finset.mem_Icc.mp (hA (hB.1 hx))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx₀, by omega⟩, hB.2 x hx⟩
  have h₁ := (Finset.card_le_card hmulti).trans_eq
    (multiplesInInterval_card _ (by decide : 0 < 7))
  have h₂ := Finset.card_le_card hinter
  rw [Finset.card_sdiff_of_subset hBY] at h₂
  have := Finset.card_le_card hBY
  have := Finset.card_union_add_card_inter D F
  change 7 * D.card + 7 * F.card + 7 * B.card ≤ max M E + 7 * Y.card
  omega

/-- If the missing multiples exceed the budget, the limiting monoid has
a strict deficit of label zero at the limiting endpoint. -/
theorem seven_transfer {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c m : ℝ} {f : ℕ → ℝ}
    (hP : StandingProfile U S P a) (hm : P c ≤ m) (hc : 0 ≤ c)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c))
    (hf : Tendsto f U (𝓝 m))
    (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Finset.Icc 1 (M n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hbad : ∀ᶠ n in U, n < 1000000 * ((multiplesInInterval (M n) 7 \ A n).card + 100)) :
    ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S c 7 μ lam → μ 0 < c := by
  intro μ lam hL
  let E (n : ℕ) := ⌊c * n⌋₊
  let T (n : ℕ) := max (M n) (E n)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hc))
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 c) := by
    refine (show max c c = c by simp) ▸ ?_
    apply (hM.max hE).congr
    intro n
    simp only [T, Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg (α := ℝ) n)]
  have hY := Shared.profileAlongCutoffs U S P hP.toIsProfile T _ hT
  have h₀ := (tendsto_const_div_atTop_nhds_zero_nat (700 : ℝ)).mono_left hP.le_atTop
  have hbound : 7 / 1000000 + μ 0 + 7 * (m - 0) ≤
      c + 7 * P c + 0 := by
    apply le_of_tendsto_of_tendsto
      (((hL.mass 0).const_add (7 / 1000000)).add ((hf.sub hloss).const_mul 7))
      ((hT.add (hY.const_mul 7)).add h₀)
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hsize, hA, hB, hbad]
      with n hn hs ha hb hh
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : 7 * ((multiplesInInterval (M n) 7 \ A n).card : ℝ) +
        7 * (labelMembers (S n) (E n) 7 0).card + 7 * (B n).card ≤
        (T n : ℝ) + 7 * semigroupPrefixCard (S n) (T n) := by
      exact_mod_cast seven_count (E := E n) ha hb
    have hbad' : (n : ℝ) < 1000000 * (((multiplesInInterval (M n) 7 \ A n).card : ℝ) + 100) := by
      exact_mod_cast hh
    have hs' := (le_div_iff₀ hn').mp hs
    change 7 / 1000000 + ((7 : ℕ) * ((labelMembers (S n) (E n) 7 0).card : ℝ)) / n +
        7 * (f n - (((A n).card : ℝ) - (B n).card) / n) ≤
      (T n : ℝ) / n + 7 * ((semigroupPrefixCard (S n) (T n) : ℝ) / n) + 700 / n
    norm_num
    rw [← mul_le_mul_iff_left₀ hn']
    simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
    linarith
  linarith

end Erdos361.Reciprocal
