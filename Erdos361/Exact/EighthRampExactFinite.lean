module

public import Erdos361.Exact.ElevenSideExactBounds
public import Erdos361.Exact.EighthRampTransfer
import Erdos361.Exact.ElevenSideLower
import Erdos361.Exact.EighthRampUpper
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper

/-!
# Both cutoffs on the order-eleven ramp above three eighths

The strict progression count leaves at most a bounded rounding
loss. For the reflected cutoff, pairing above N leaves a prefix
meeting the same density requirement as the shorter cutoff.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The three-site and four-site gains are attainable throughout the ramp. -/
theorem eighth_ramp_lower {n N : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 1000 ≤ n) (hl : 375 * n ≤ 1000 * N) (hu : 1000 * N ≤ 390 * n) :
    finalRampCount 11 3 N n + 3 ≤ intervalMaximumSize N n ∧
      finalRampCount 11 6 (n - N - 1) n + 4 ≤ intervalMaximumSize (n - N - 1) n :=
  ⟨eleven_side_lower (l := 3) hd h11 hn (by decide) (by omega),
    eleven_side_lower (l := 6) hd h11 hn (by decide) (by omega)⟩

/-- A competing prefix meets the transfer threshold. If it contains
enough multiples of eleven, it cannot improve on the construction. -/
theorem eighth_ramp_three {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (_hn : 1000 ≤ n) (hl : 375 * n ≤ 1000 * N) (hu : 1000 * N ≤ 390 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hs : finalRampCount 11 3 N n + 3 ≤ A.card) :
    4 * N ≤ 11 * ((A ∩ Icc 1 N).card + 100) + 6 * (n / 10) ∧
      (10 ^ 12 * ((multiplesInInterval N 11 \ (A ∩ Icc 1 N)).card + 1) ≤ n / 10 →
        A.card ≤ finalRampCount 11 3 N n + 3) := by
  rw [inter_eq_left.mpr hA]
  have hr := (eleven_side_rounding (n := n) (l := 3) (M := N) (k := 6)
    (by omega) (by decide)).2
  refine ⟨by omega, ?_⟩
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  rw [show 10 * v / 10 = v by omega]
  exact eighth_ramp_upper_three h11 (by omega) (by omega) hA ha

/-- The reflected column uses the same transfer on its prefix through N. -/
theorem eighth_ramp_six {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 1000 ≤ n) (hl : 375 * n ≤ 1000 * N) (hu : 1000 * N ≤ 390 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hs : finalRampCount 11 6 (n - N - 1) n + 4 ≤ A.card) :
    4 * N ≤ 11 * ((A ∩ Icc 1 N).card + 100) + 6 * (n / 10) ∧
      (10 ^ 12 * ((multiplesInInterval N 11 \ (A ∩ Icc 1 N)).card + 1) ≤ n / 10 →
        A.card ≤ finalRampCount 11 6 (n - N - 1) n + 4) := by
  have hp := outer_pairs (N := N) (by omega) hA ha
  have hr := (eleven_side_rounding (n := n) (l := 6) (M := n - N - 1) (k := 21)
    (by omega) (by decide)).2
  refine ⟨by omega, ?_⟩
  intro hh
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  have hsub := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval N 11))
    (show A ∩ Icc 1 N ⊆ A from inter_subset_left))
  apply eighth_ramp_upper_six h11 (by omega) (by omega) hA ha
  omega

/-- A full zero class settles both counts without an endpoint alternative. -/
theorem eighth_ramp_finite {n N : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n)
    (hn : 1000 ≤ n) (hl : 375 * n ≤ 1000 * N) (hu : 1000 * N ≤ 390 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → 4 * N ≤ 11 * (A.card + 100) + 6 * (n / 10) →
      10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1) ≤ n / 10) :
    intervalMaximumSize N n = finalRampCount 11 3 N n + 3 ∧
      intervalMaximumSize (n - N - 1) n = finalRampCount 11 6 (n - N - 1) n + 4 := by
  have hh (A : Finset ℕ) (ha : Avoids A n)
      (hs : 4 * N ≤ 11 * ((A ∩ Icc 1 N).card + 100) + 6 * (n / 10)) :
      10 ^ 12 * ((multiplesInInterval N 11 \ (A ∩ Icc 1 N)).card + 1) ≤ n / 10 :=
    hc _ inter_subset_right (fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))) hs
  obtain ⟨hlow, hhigh⟩ := eighth_ramp_lower hd h11 hn hl hu
  refine ⟨le_antisymm ?_ hlow, le_antisymm ?_ hhigh⟩
  · obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
    rw [← he] at hlow ⊢
    obtain ⟨hs, h⟩ := eighth_ramp_three hd h11 hn hl hu hA ha hlow
    exact h (hh A ha hs)
  · obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
    rw [← he] at hhigh ⊢
    obtain ⟨hs, h⟩ := eighth_ramp_six hd h11 hn hl hu hA ha hhigh
    exact h (hh A ha hs)

end Erdos361.Reciprocal
