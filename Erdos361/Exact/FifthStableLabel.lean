module

public import Erdos361.Exact.FinalLabelTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering a full residue class above a positive threshold

A missing site and a member of the limiting class use the same
residue. Their union fits between the smaller lower endpoint and
the larger cutoff. Their overlap is lost from the retained core.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem fifth_label_loss {p M E q w : ℕ} {A B X : Finset ℕ}
    {S : AddSubmonoid ℕ} {r : ZMod p} (hp : 0 < p) (hA : A ⊆ Icc 1 M)
    (hB : B ⊆ A ∧ ∀ x ∈ B, x ∈ S)
    (hw : w ∈ labelMembers S E p r ∧ ∀ x ∈ labelMembers S E p r, w ≤ x)
    (hX : ∀ x ∈ X, q ≤ x ∧ x ≤ M ∧ (x : ZMod p) = r) :
    p * ((X \ A).card + (labelMembers S E p r).card + B.card) + min q w ≤
      max M E + p + p * semigroupPrefixCard S (max M E) := by
  classical
  let D := X \ A
  let F := labelMembers S E p r
  let Y := (Icc 1 (max M E)).filter (· ∈ S)
  have hlabel (x : ℕ) (hx : x ∈ D ∪ F) :
      min q w ≤ x ∧ x ≤ max M E ∧ (x : ZMod p) = r := by
    rcases mem_union.mp hx with hd | hf
    · obtain ⟨hl, hu, hr⟩ := hX x (mem_sdiff.mp hd).1
      exact ⟨(min_le_left _ _).trans hl, hu.trans (le_max_left _ _), hr⟩
    · obtain ⟨_, hu, _, hr⟩ := mem_labelMembers.mp hf
      exact ⟨(min_le_right _ _).trans (hw.2 x hf), hu.trans (le_max_right _ _), hr⟩
  have hinter : D ∩ F ⊆ Y \ B := by
    intro x hx
    obtain ⟨hd, hf⟩ := mem_inter.mp hx
    obtain ⟨hx₀, hx₁, hxS, _⟩ := mem_labelMembers.mp hf
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hx₀, by omega⟩, hxS⟩,
      fun hb => (mem_sdiff.mp hd).2 (hB.1 hb)⟩
  have hBY : B ⊆ Y := fun x hx => mem_filter.mpr
    ⟨Icc_subset_Icc_right (le_max_left M E) (hA (hB.1 hx)), hB.2 x hx⟩
  have h₁ := card_mul_le_of_same_label hp _ r hlabel
  have h₂ := card_le_card hinter
  rw [card_sdiff_of_subset hBY] at h₂
  have := card_le_card hBY
  have := card_union_add_card_inter D F
  have he := (mem_labelMembers.mp hw.1).2.1
  have h : D.card + F.card + B.card ≤ (D ∪ F).card + Y.card := by omega
  have hc := Nat.mul_le_mul_left p h
  rw [Nat.mul_add p (D ∪ F).card] at hc
  change p * (D.card + F.card + B.card) + min q w ≤ max M E + p + p * Y.card
  omega

/-- Full width above the limiting threshold leaves only a sublinear
number of holes in any part of the corresponding progression. -/
theorem fifth_label_transfer {U : Ultrafilter ℕ} {M q : ℕ → ℕ} {A B X : ℕ → Finset ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s l m : ℝ} {f : ℕ → ℝ}
    (hP : StandingProfile U S P a) (hm : P s = m) (hs : 0 ≤ s)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 s))
    (hf : Tendsto f U (𝓝 m)) (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Icc 1 (M n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hq : Tendsto (fun n => (q n : ℝ) / n) U (𝓝 l))
    {p : ℕ} [NeZero p] {μ lam : ZMod p → ℝ} {r : ZMod p}
    (hL : LabelProfile U S s p μ lam) (hl : l < s) (he : μ r = s - l) (ht : l ≤ lam r)
    (hX : ∀ᶠ n in U, ∀ x ∈ X n, q n ≤ x ∧ x ≤ M n ∧ (x : ZMod p) = r) :
    Tendsto (fun n => ((X n \ A n).card : ℝ) / n) U (𝓝 0) := by
  obtain ⟨w, hw, hwlim⟩ := hL.least r (by linarith)
  let E (n : ℕ) := ⌊s * n⌋₊
  let T (n : ℕ) := max (M n) (E n)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) := by
    refine (show max s s = s by simp) ▸ ?_
    apply (hM.max hE).congr
    intro n
    simp only [T, Nat.cast_max, ← max_div_div_right (Nat.cast_nonneg (α := ℝ) n)]
  have hlow : Tendsto (fun n => ((min (q n) (w n) : ℕ) : ℝ) / n) U (𝓝 l) := by
    have ht' := hq.min hwlim
    rw [min_eq_left ht] at ht'
    apply ht'.congr
    intro n
    simp only [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg (α := ℝ) n)]
  have hY := Shared.profileAlongCutoffs U S P hP.toIsProfile T _ hT
  have hp₀ := (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ)).mono_left hP.le_atTop
  have hlim := ((((hT.sub hlow).sub (hL.mass r)).add hp₀).add
    (((hY.sub hf).add hloss).const_mul (p : ℝ))).div_const (p : ℝ)
  simp only [hm, he, sub_self, zero_add, mul_zero, zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hsize, hA, hB, hw, hX, hP.le_atTop (eventually_gt_atTop 0)]
    with n hs ha hb hw' hx hn
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Nat.cast_le (α := ℝ) |>.mpr (fifth_label_loss hp ha hb hw' hx)
  simp only [Nat.cast_add, Nat.cast_mul] at h
  rw [le_div_iff₀ hp', mul_comm _ (p : ℝ), ← mul_le_mul_iff_left₀ hn']
  simp only [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
  linarith only [h, mul_le_mul_of_nonneg_left ((le_div_iff₀ hn').mp hs) hp'.le]

end Erdos361.Reciprocal
