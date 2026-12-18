module

public import Erdos361.Exact.NinthsLower
import Erdos361.Exact.NinthsStable
import Erdos361.Exact.FinalInterval
import Erdos361.Exact.FinalNine
import Erdos361.Exact.OuterPairs

/-! # Exact counts across four ninths on multiples of 4620 -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- Restrict to the shorter prefix before counting the bands.
The remaining sites can increase the count by at most their number. -/
private theorem ninths_bands {n N : ℕ} {A : Finset ℕ} (hd : 210 ∣ n) (hn : 10 ^ 20 ≤ n)
    (hl : 31 * n / 70 ≤ N) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 10 * (Ioc (n / 10) (n / 9) \ A).card ≤ n) :
    A.card ≤ N - n / 3 + 3 := by
  let T := 31 * n / 70
  let C := A ∩ Icc 1 T
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have he : Ioc (n / 10) (n / 9) \ C ⊆ Ioc (n / 10) (n / 9) \ A := by
    intro x hx
    obtain ⟨hx, hxc⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hx, fun hxa => hxc (mem_inter.mpr ⟨hxa, ?_⟩)⟩
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr ⟨by omega, by unfold T; omega⟩
  have hcard := card_le_card he
  have hc := final_nine_upper (A := C) (N := T) (D := n / 100000) hd inter_subset_right hav
    (by unfold T; omega) (by unfold T; omega) (by omega) (by omega) (by omega)
  have hs : A ⊆ C ∪ Ioc T N := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp (hA hx)
    rcases le_or_gt x T with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨hx₁, h⟩⟩)
    exact mem_union_right _ (mem_Ioc.mpr ⟨h, hx₂⟩)
  have h := (card_le_card hs).trans (card_union_le C (Ioc T N))
  rw [Nat.card_Ioc] at h
  unfold T at *
  omega

/-- The interval beats the bands below the midpoint once there is
room for two initial terms. Both upper counts allow the same bound
at the reflected cutoff. -/
theorem ninths_exact :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n → ∀ N : ℕ, 31 * n / 70 ≤ N → 2 * N + 3 ≤ n →
      intervalMaximumSize N n = N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      intervalMaximumSize (n - N - 1) n = n / 6 + 1 := by
  filter_upwards [ninths_stable (10 ^ 10), eventually_ge_atTop (10 ^ 20)] with n h hn
  intro hd N hl hu
  specialize h hd N hl (by omega)
  obtain ⟨h₁, h₂⟩ := ninths_lower (by omega) hn hl (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) h₁
    intro A hA ha
    by_contra! hs
    rcases h A hA ha (by omega) with hb | hi
    · have hc := ninths_bands (by omega) hn hl hA ha hb
      have ht := (triangularInverse_spec (n - 2 * N)).2
      have : triangularInverse (n - 2 * N) = 0 ∨ triangularInverse (n - 2 * N) = 1 := by omega
      rcases this with he | he <;> rw [he] at ht <;> omega
    exact hs.not_ge (final_interval_upper (by omega) (by omega) (by omega) hA ha (by omega))
  · refine le_antisymm (intervalMaximumSize_le ?_) h₂
    intro A hA ha
    by_contra! hs
    have hp := outer_pairs (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    have hsub (X : Finset ℕ) : (X \ A).card ≤ (X \ (A ∩ Icc 1 N)).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
    rcases h _ inter_subset_right hav (by omega) with hb | hi
    · exact hs.not_ge (final_nine_high_upper (D := n / 100000) (by omega) hA ha
        (by omega) (by omega) (by omega) (by have := hsub (Ioc (n / 10) (n / 9)); omega))
    exact hs.not_ge (final_interval_upper_high (by omega) (by omega) (by omega) hA ha
      (by have := hsub (Ioc (n / 3) N); omega))

end Erdos361.Reciprocal
