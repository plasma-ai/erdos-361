module

public import Erdos361.Exact.NinthsControl
public import Erdos361.Exact.NinthsLower
import Erdos361.Exact.NinthsEleven
import Erdos361.Exact.FinalNine
import all Erdos361.Exact.FinalInterval
import Erdos361.Exact.OuterPairs

/-! # Propagating the four-ninths classification toward the midpoint -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The reflected floor at five ninths gives a single prefix that
works in both columns. Above it each new site costs at most one,
so the growing triangular correction still beats all three rivals. -/
private theorem ninths_prefix_low {n T N : ℕ} {A : Finset ℕ} (hd : 210 ∣ n)
    (hn : 10 ^ 20 ≤ n) (hT : T = n - 5 * n / 9 - 1) (hl : T ≤ N) (hu : 2 * N + 6 ≤ n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hc : ∀ C ⊆ Icc 1 T, Avoids C n → T - n / 3 ≤ C.card → NinthsDense n T C) :
    A.card ≤ N - n / 3 + 1 + triangularInverse (n - 2 * N) := by
  let C := A ∩ Icc 1 T
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have htail : A.card ≤ C.card + (N - T) := by
    rw [← Nat.card_Ioc]
    refine (card_le_card ?_).trans (card_union_le C (Ioc T N))
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (hA hx)
    rcases le_or_gt x T with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨h₁, h⟩⟩)
    exact mem_union_right _ (mem_Ioc.mpr ⟨h, h₂⟩)
  have hg : 3 ≤ triangularInverse (n - 2 * N) := by
    have ht := (triangularInverse_spec (n - 2 * N)).2
    by_contra! h
    rcases show triangularInverse (n - 2 * N) = 0 ∨ triangularInverse (n - 2 * N) = 1 ∨
        triangularInverse (n - 2 * N) = 2 by omega with h | h | h <;> rw [h] at ht <;> omega
  by_contra! hs
  have hsize : T - n / 3 ≤ C.card := by omega
  have ht : n ≤ 4 * T := by omega
  have ht' : 20 * T ≤ 9 * n := by omega
  have h2 : 2 ∣ n := by omega
  rcases hc C inter_subset_right hav hsize with hi | hb | ⟨h4, hf⟩ | ⟨h11, he⟩
  · have hsub : (Ioc (n / 3) T \ A).card ≤ (Ioc (n / 3) T \ C).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
    have h := final_interval_bound (N := T) (by omega) (by omega) (by omega)
      hl (by omega) hA ha (by omega)
    omega
  · have h := final_nine_upper (A := C) (N := T) (D := n / 100000) hd inter_subset_right hav
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have h := four_upper (A := C) h2 h4 ht ht' inter_subset_right hav hf
    clear h4
    omega
  · have h := ninths_eleven_low (A := C) hd hn h11 hT inter_subset_right hav hsize he
    omega

/-- An upper bound at five ninths holds for every shorter reflected
cutoff by inclusion. -/
private theorem ninths_prefix_high {n T : ℕ} {A : Finset ℕ} (hd : 210 ∣ n)
    (hn : 10 ^ 20 ≤ n) (hT : T = n - 5 * n / 9 - 1)
    (hA : A ⊆ Icc 1 (n - T - 1)) (ha : Avoids A n)
    (hc : ∀ C ⊆ Icc 1 T, Avoids C n → T - n / 3 ≤ C.card → NinthsDense n T C) :
    A.card ≤ n / 6 + 1 := by
  by_contra! hs
  have hp := outer_pairs (by omega) hA ha
  have hav : Avoids (A ∩ Icc 1 T) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hsize : T - n / 3 ≤ (A ∩ Icc 1 T).card := by omega
  have hsub (X : Finset ℕ) : (X \ A).card ≤ (X \ (A ∩ Icc 1 T)).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
  have ht : n ≤ 4 * T := by omega
  have ht' : 20 * T ≤ 9 * n := by omega
  have h2 : 2 ∣ n := by omega
  rcases hc _ inter_subset_right hav hsize with hi | hb | ⟨h4, hf⟩ | ⟨h11, he⟩
  · exact hs.not_ge (final_interval_upper_high (by omega) (by omega) (by omega) hA ha
      (by have := hsub (Ioc (n / 3) T); omega))
  · exact hs.not_ge (final_nine_high_upper (D := n / 100000) hd hA ha
      (by omega) (by omega) (by omega) (by have := hsub (Ioc (n / 10) (n / 9)); omega))
  · have h := four_upper_high h2 h4 ht ht' hA ha hf
    clear h4
    omega
  · exact hs.not_ge (ninths_eleven_high hd hn h11 hT hA ha hsize he)

/-- One classification at T suffices for every integer cutoff N
between T and the last three sites below the midpoint. -/
theorem ninths_of_dense {n T N : ℕ} (hd : 210 ∣ n)
    (hn : 10 ^ 20 ≤ n) (hT : T = n - 5 * n / 9 - 1) (hl : T ≤ N) (hu : 2 * N + 6 ≤ n)
    (hc : ∀ C ⊆ Icc 1 T, Avoids C n → T - n / 3 ≤ C.card → NinthsDense n T C) :
    intervalMaximumSize N n = N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      intervalMaximumSize (n - N - 1) n = n / 6 + 1 := by
  obtain ⟨h₁, h₂⟩ := ninths_lower (N := N) hd hn (by omega) (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) h₁
    exact fun _ hA ha => ninths_prefix_low hd hn hT hl hu hA ha hc
  · refine le_antisymm (intervalMaximumSize_le ?_) h₂
    intro A hA ha
    exact ninths_prefix_high hd hn hT (hA.trans (Icc_subset_Icc le_rfl (by omega))) ha hc

end Erdos361.Reciprocal
