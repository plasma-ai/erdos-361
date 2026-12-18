module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Algebra.GCDMonoid.Finset

public section

namespace Erdos361.Reciprocal

/-- Divide a positive set by its gcd and adjoin zero, keeping track of its size and diameter. -/
theorem exists_gcd_normalization {A : Finset ℕ} {E : ℕ}
    (hsub : A ⊆ Finset.Icc 1 E) (hcard : 2 ≤ A.card) :
    ∃ (d L : ℕ) (B : Finset ℕ), 0 < d ∧ A.card ≤ E / d ∧ A.card ≤ d * L ∧
      d * L ≤ E ∧ 0 ∈ B ∧ L ∈ B ∧ B ⊆ Finset.Icc 0 L ∧ B.gcd id = 1 ∧
      B.card = A.card + 1 ∧ (∀ x ∈ B, x ≠ 0 → d * x ∈ A) := by
  have hnonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  let m := A.max' hnonempty
  have hm : m ∈ A := Finset.max'_mem A hnonempty
  obtain ⟨hmpos, hmE⟩ := Finset.mem_Icc.mp (hsub hm)
  have hmne : m ≠ 0 := by omega
  let d := A.gcd id
  have hd : 0 < d := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨m, hm, hmne⟩)
  let L := m / d
  let B₀ := A.image (· / d)
  have hexact (x : ℕ) (hx : x ∈ A) : d * (x / d) = x :=
    Nat.mul_div_cancel' (Finset.gcd_dvd (f := id) hx)
  have hB₀bounds (x : ℕ) (hx : x ∈ B₀) : 1 ≤ x ∧ x ≤ L := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, Nat.div_le_div_right (Finset.le_max' A y hy)⟩
    have hypos := (Finset.mem_Icc.mp (hsub hy)).1
    apply Nat.one_le_iff_ne_zero.mpr
    intro hzero
    have heq := hexact y hy
    rw [hzero, Nat.mul_zero] at heq
    omega
  have hcardB₀ : B₀.card = A.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    calc
      x = d * (x / d) := (hexact x hx).symm
      _ = d * (y / d) := congrArg (d * ·) hxy
      _ = y := hexact y hy
  have hcardL : A.card ≤ L := by
    rw [← hcardB₀]
    exact (Finset.card_le_card (show B₀ ⊆ Finset.Icc 1 L from
      fun x hx => Finset.mem_Icc.mpr (hB₀bounds x hx))).trans (by simp)
  have hB₀gcd : B₀.gcd id = 1 :=
    (Finset.gcd_eq_gcd_image (s := A) (f := (· / d))).symm.trans
      (Finset.gcd_div_id_eq_one hm hmne)
  have hB₀zero : 0 ∉ B₀ := by
    intro h
    have := (hB₀bounds 0 h).1
    omega
  have hdiameter : d * L ≤ E := (hexact m hm).le.trans hmE
  refine ⟨d, L, insert 0 B₀, hd, hcardL.trans (Nat.div_le_div_right hmE),
    hcardL.trans (Nat.le_mul_of_pos_left L hd), hdiameter, by simp,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (· / d) hm), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le L⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le x, (hB₀bounds x hx).2⟩
  · simp [hB₀gcd]
  · rw [Finset.card_insert_of_notMem hB₀zero, hcardB₀]
  · intro x hx hxzero
    have hx₀ := (Finset.mem_insert.mp hx).resolve_left hxzero
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx₀
    simpa only [hexact y hy] using hy

end Erdos361.Reciprocal
