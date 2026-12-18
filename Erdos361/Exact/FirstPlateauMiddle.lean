module

public import Erdos361.Exact.BandHighMiddleChain
import Mathlib.Data.Finset.Max

/-! # Empty pairs near two fifths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The offsets i and D-i give either a missing site near t or an
empty pair near 2t. The latter pairs stay clear of the midpoint. -/
private theorem first_plateau_offsets {n t D d W : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (ht : t ∈ A) (hn : n = 5 * t + D)
    (hd : 2 * d < D) (hs : D < t) (hw : t + D ≤ W)
    (hl : n / 3 ≤ 2 * t) (hu : 2 * t + D ≤ 9 * n / 20) :
    d ≤ (Icc t W \ A).card +
      ((Icc (n / 3) (9 * n / 20)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let H := (Icc (n / 3) (9 * n / 20)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  let f (x : ℕ) := min (x % t) (D - x % t)
  have hsub : Icc 1 d ⊆ ((Icc t W \ A) ∪ H).image f := by
    intro i hi
    obtain ⟨hi, hid⟩ := mem_Icc.mp hi
    have hf (x : ℕ) (hx : x % t = i ∨ x % t = D - i) : f x = i := by
      unfold f
      omega
    have hleft : (t + i) % t = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hright : (t + (D - i)) % t = D - i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    apply mem_image.mpr
    by_cases hy : t + i ∈ A
    · by_cases hz : t + (D - i) ∈ A
      · by_cases hy' : t + i + t ∈ A
        · have hz' := band_high_three (b := t + (D - i) + t) ha ht hy'
            (by omega) (by omega) (by omega)
          have hr := band_high_three (b := n - (t + (D - i) + t)) ha ht hz
            (by omega) (by omega) (by omega)
          exact ⟨t + (D - i) + t, mem_union_right _ (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz', hr⟩),
            hf _ (Or.inr (by rw [Nat.add_mod_right, hright]))⟩
        · have hr := band_high_three (b := n - (t + i + t)) ha ht hy
            (by omega) (by omega) (by omega)
          exact ⟨t + i + t, mem_union_right _ (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hy', hr⟩),
            hf _ (Or.inl (by rw [Nat.add_mod_right, hleft]))⟩
      · exact ⟨t + (D - i), mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩),
          hf _ (Or.inr hright)⟩
    · exact ⟨t + i, mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hy⟩),
        hf _ (Or.inl hleft)⟩
  have h := ((card_le_card hsub).trans card_image_le).trans (card_union_le _ _)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h

theorem first_plateau_middle {n B : ℕ} {A : Finset ℕ} (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hb : 1000000 * B ≤ n) (ha : Avoids A n)
    (hsep : ∀ x ∈ A, B < x → x ≤ 9 * n / 40 → n / 5 < x + B) :
    (A ∩ Ioc B (9 * n / 40)).card ≤ 9 * n / 40 - n / 5 + 1 +
      ((Icc (n / 3) (9 * n / 20)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let C := A ∩ Ioc B (9 * n / 40)
  change C.card ≤ _
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨ht, htI⟩ := mem_inter.mp (min'_mem C hc)
    have hsub : C ⊆ A ∩ Icc t (9 * n / 40) := fun y hy =>
      mem_inter.mpr ⟨(mem_inter.mp hy).1,
        mem_Icc.mpr ⟨min'_le _ _ hy, (mem_Ioc.mp (mem_inter.mp hy).2).2⟩⟩
    have hc' := card_le_card hsub
    rcases le_or_gt (n / 5) t with h | h
    · have hsize := card_le_card (hsub.trans inter_subset_right)
      rw [Nat.card_Icc] at hsize
      omega
    have hnear : n / 5 < t + B := hsep t ht (mem_Ioc.mp htI).1 (mem_Ioc.mp htI).2
    have hh := first_plateau_offsets (t := t) (D := n - 5 * t) (d := n / 5 - t)
      (W := 9 * n / 40) ha ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hcount := card_sdiff_add_card_inter (Icc t (9 * n / 40)) A
    rw [inter_comm, Nat.card_Icc] at hcount
    omega
  · simp only [not_nonempty_iff_eq_empty.mp hc, card_empty, Nat.zero_le]

end Erdos361.Reciprocal
