module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Reciprocal.Lower
public import Erdos361.UpperBound.General.Labels
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering the multiples of a fixed modulus

Count the missing multiples and the zero label through the larger
of the actual cutoff and the profile cutoff. Their intersection
lies in the part of the submonoid outside the retained core.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem final_label_loss {p M E : ℕ} {A B : Finset ℕ} {S : AddSubmonoid ℕ}
    (hp : 0 < p) (hA : A ⊆ Icc 1 M) (hB : B ⊆ A ∧ ∀ x ∈ B, x ∈ S) :
    p * ((multiplesInInterval M p \ A).card + (labelMembers S E p 0).card + B.card) ≤
      max M E + p * semigroupPrefixCard S (max M E) := by
  classical
  let D := multiplesInInterval M p \ A
  let F := labelMembers S E p 0
  let Y := (Icc 1 (max M E)).filter (· ∈ S)
  have hmulti : D ∪ F ⊆ multiplesInInterval (max M E) p := by
    intro x hx
    rcases mem_union.mp hx with hd | hf
    · exact image_mono _ (Icc_subset_Icc_right (Nat.div_le_div_right (le_max_left M E)))
        (mem_sdiff.mp hd).1
    · obtain ⟨hx₀, hx₁, _, hz⟩ := mem_labelMembers.mp hf
      have hv := (ZMod.natCast_eq_zero_iff x p).mp hz
      exact mem_image.mpr ⟨x / p, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx₀ hv) hp,
        Nat.div_le_div_right (hx₁.trans (le_max_right M E))⟩, Nat.mul_div_cancel' hv⟩
  have hinter : D ∩ F ⊆ Y \ B := by
    intro x hx
    obtain ⟨hd, hf⟩ := mem_inter.mp hx
    obtain ⟨hx₀, hx₁, hxS, _⟩ := mem_labelMembers.mp hf
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hx₀, by omega⟩, hxS⟩,
      fun hb => (mem_sdiff.mp hd).2 (hB.1 hb)⟩
  have hBY : B ⊆ Y := fun x hx => mem_filter.mpr
    ⟨Icc_subset_Icc_right (le_max_left M E) (hA (hB.1 hx)), hB.2 x hx⟩
  have h₁ := (card_le_card hmulti).trans_eq (multiplesInInterval_card _ hp)
  have h₂ := card_le_card hinter
  rw [card_sdiff_of_subset hBY] at h₂
  have := card_le_card hBY
  have := card_union_add_card_inter D F
  have h : D.card + F.card + B.card ≤ max M E / p + Y.card := by omega
  apply (Nat.mul_le_mul_left p h).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

/-- A full zero label leaves only a sublinear number of missing multiples
in the original competitive prefix, including for a moving cutoff. -/
theorem final_label_transfer {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c m : ℝ} {f : ℕ → ℝ}
    (hP : StandingProfile U S P a) (hm : P c = m) (hc : 0 ≤ c)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c))
    (hf : Tendsto f U (𝓝 m)) (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Icc 1 (M n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    {p : ℕ} [NeZero p] {μ lam : ZMod p → ℝ}
    (hL : LabelProfile U S c p μ lam) (he : μ 0 = c) :
    Tendsto (fun n => ((multiplesInInterval (M n) p \ A n).card : ℝ) / n) U (𝓝 0) := by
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
  have hlim := ((hT.sub (hL.mass 0)).add
    (((hY.sub hf).add hloss).const_mul (p : ℝ))).div_const (p : ℝ)
  simp only [hm, he, sub_self, zero_add, mul_zero, zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hsize, hA, hB, hP.le_atTop (eventually_gt_atTop 0)] with n hs ha hb hn
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Nat.cast_le (α := ℝ) |>.mpr (final_label_loss (E := E n) hp ha hb)
  simp only [Nat.cast_add, Nat.cast_mul] at h
  rw [le_div_iff₀ hp', mul_comm _ (p : ℝ), ← mul_le_mul_iff_left₀ hn']
  simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
  linarith only [h, mul_le_mul_of_nonneg_left ((le_div_iff₀ hn').mp hs) hp'.le]

end Erdos361.Reciprocal
