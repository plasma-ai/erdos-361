module

public import Erdos361.UpperBound.Shared.Basic
import all Erdos361.Exact.RigidTwoPacking
import Erdos361.UpperBound.Anchors.A1.TwoMixed
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith

/-! # Two labels modulo eight below one fifth -/

@[expose] public section

open scoped Classical

namespace Erdos361.Reciprocal

/-- Four copies of the first nonmultiple leave an omitted multiple
above the prefix. For the second label, shift the target by copies
of the least member until it lies between three and four cutoffs. -/
theorem fifth_profile_two_eight {S : AddSubmonoid ℕ} {n N x X : ℕ}
    (hn : n ∉ S) (hN : 5 * N < n) (hx : 0 < x) (hxS : x ∈ S) (hdx : 8 ∣ x)
    (hxX : x ≤ X) (hX : X ≤ N) (hhalf : N < 2 * X) (hXS : X ∈ S)
    (h8 : ¬ 8 ∣ X) (hhit : 4 * X ≡ n [MOD 8])
    (hclass : ∀ z ∈ S, 0 < z → z ≤ N → ¬ 8 ∣ z → X ≤ z ∧ z ≡ X [MOD 8]) :
    64 * semigroupPrefixCard S N ≤ 7 * N + 112 := by
  let W := (Finset.Icc 1 N).filter fun z => z ∈ S ∧ 8 ∣ z
  have hy : n - 4 * X ∉ S := by
    intro h
    have h4 : 4 * X ∈ S := by simpa only [smul_eq_mul] using S.nsmul_mem hXS 4
    exact hn (Nat.sub_add_cancel (by omega : 4 * X ≤ n) ▸ S.add_mem h h4)
  have hw : 2 * W.card ≤ N / 8 := half_multiples_of_later_omission (by decide)
    ((Nat.modEq_iff_dvd' (by omega : 4 * X ≤ n)).mp hhit) (by omega) hy
  let k := (n - 3 * N) / x
  let r := n - k * x
  have hk : k * x ≤ n - 3 * N := Nat.div_mul_le_self _ _
  have hk' : n - 3 * N < (k + 1) * x :=
    (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul k x] at hk'
  have hr : 3 * N ≤ r := by unfold r; omega
  have hr' : r ≤ 3 * N + X := by unfold r; omega
  have hrS : r ∉ S := by
    intro h
    have hm : k * x ∈ S := by simpa only [smul_eq_mul] using S.nsmul_mem hxS k
    have := S.add_mem h hm
    unfold r at this
    apply hn
    rwa [Nat.sub_add_cancel (by omega : k * x ≤ n)] at this
  have hrX : r ≡ 4 * X [MOD 8] := by
    have hmod : r ≡ n [MOD 8] := (Nat.modEq_iff_dvd' (by unfold r; omega : r ≤ n)).mpr
      (by rw [show n - r = k * x by unfold r; omega]; exact dvd_mul_of_dvd_right hdx k)
    exact hmod.trans hhit.symm
  have hr2 : 2 ∣ r := by
    have hmod := hrX.of_dvd (by decide : 2 ∣ 8)
    exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) X)))
  have heq : (r : ZMod 8) = 4 * X := by
    simpa using (ZMod.natCast_eq_natCast_iff r (4 * X) 8).mpr hrX
  have hcount := A1.eight_label_count (T₀ := N) (T₁ := X - 1) hrS hr2 heq (by omega)
    (fun z hz hz₀ hzt he => by
      have hm := (ZMod.natCast_eq_natCast_iff z X 8).mp he
      have hne : ¬ 8 ∣ z := fun h => h8
        (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
      have := (hclass z hz hz₀ (by omega) hne).1
      omega)
  let V := labelMembers S N 8 (X : ZMod 8)
  have hv : 64 * V.card ≤ 3 * N + 112 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one] at hcount
    have h₁ : 3 * (N : ℝ) ≤ r := by exact_mod_cast hr
    have h₂ : (r : ℝ) ≤ 3 * N + X := by exact_mod_cast hr'
    have h₃ : (N : ℝ) < 2 * X := by exact_mod_cast hhalf
    have h₄ : (X : ℝ) ≤ N := by exact_mod_cast hX
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 4 * N - r + 8)] at hcount
    have h : (64 : ℝ) * V.card ≤ 3 * N + 112 := by
      unfold V
      rcases le_total 0 ((r : ℝ) / 2 - N - (X - 1) + 7) with h | h
      · rw [max_eq_right h] at hcount
        linarith
      · rw [max_eq_left h] at hcount
        linarith
    exact_mod_cast h
  have hsub : ((Finset.Icc 1 N).filter (· ∈ S)) ⊆ W ∪ V := by
    intro z hz
    obtain ⟨hI, hz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₀, hzN⟩ := Finset.mem_Icc.mp hI
    by_cases h : 8 ∣ z
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hz, h⟩)
    exact Finset.mem_union_right _ (Shared.mem_labelMembers.mpr
      ⟨⟨hz₀, hzN⟩, hz, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hclass z hz hz₀ hzN h).2⟩)
  have hcard : semigroupPrefixCard S N ≤ W.card + V.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

end Erdos361.Reciprocal
