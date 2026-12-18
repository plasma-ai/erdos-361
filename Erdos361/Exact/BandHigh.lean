module

public import Erdos361.Exact.BandCountExact
import Erdos361.Exact.BandHighLower
import Erdos361.Exact.BandHighUpper
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Positivity

/-!
# Complementary counts from stability of the prefix

The count of complementary pairs forces every competing set to have
a prefix large enough for the same hole bound as at the lower cutoff.
Both results use the margin above (k+2)/(k+1)².
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- If every competitive prefix has few holes, the complementary count
is exact for all residues of the target modulo k+1. -/
theorem band_high_rounded_of_stability {k n N u h T : ℕ}
    (hk : 3 ≤ k) (hu : u = n / (k + 1)) (heven : n = 2 * h)
    (hT : T = u + if n % (k + 1) = 0 ∨ (Odd (k + 1) ∧ n % (k + 1) ≤ 2) then 0 else 1)
    (ht : 2 ≤ T) (hN : T < N) (hkN : k * N ≤ n)
    (hstable : ∀ C ⊆ Finset.Icc 1 N, Avoids C n → N - u ≤ C.card →
      (k + 1) ^ 5 * ((Finset.Ioc u N \ C).card + 1) + u + (n - k * N) ≤ N) :
    intervalMaximumSize (n - N - 1) n = h - T + 1 := by
  have hn : n = (k + 1) * u + n % (k + 1) := by
    rw [hu, Nat.add_comm, Nat.mod_add_div]
  have hbound : n ≤ (k + 1) * T ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * T + 2) := by
    split at hT
    · simp only [hT, Nat.add_zero]
      rename_i hc
      rcases hc with h | ⟨⟨s, hs⟩, h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    · rw [hT, Nat.mul_succ]
      have hmod : n % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
      omega
  refine le_antisymm (intervalMaximumSize_le ?_)
    (band_high_lower_general hk heven hN hkN ht hbound)
  intro A hA ha
  let C := A ∩ Finset.Icc 1 N
  by_cases hsize : N - u ≤ C.card
  · have hav : Avoids C n := fun D hD =>
      ha D (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hD).trans Finset.inter_subset_left))
    have hroom := hstable C Finset.inter_subset_right hav hsize
    have hle : (Finset.Ioc u N \ A).card ≤ (Finset.Ioc u N \ C).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
        Finset.inter_subset_left)
    apply band_high_upper hk hu heven hkN hT hA ha
    have := Nat.mul_le_mul_left ((k + 1) ^ 5) (Nat.add_le_add_right hle 1)
    omega
  · have hthree := (Nat.mul_le_mul_right N hk).trans hkN
    have hpairs := outer_pairs (N := N) (by omega) hA ha
    unfold C at hsize
    split at hT <;> omega

/-- For integral n/(k+1) no rounding correction occurs. -/
theorem band_high_eq_of_stability {k n N u h : ℕ} (hk : 3 ≤ k)
    (hn : n = (k + 1) * u) (heven : n = 2 * h) (hN : u < N) (hkN : k * N ≤ n)
    (hstable : ∀ C ⊆ Finset.Icc 1 N, Avoids C n → N - u ≤ C.card →
      (k + 1) ^ 5 * ((Finset.Ioc u N \ C).card + 1) + u + (n - k * N) ≤ N) :
    intervalMaximumSize (n - N - 1) n = h - u + 1 := by
  have hu : u = n / (k + 1) := by rw [hn, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
  have hmod := Nat.mod_eq_zero_of_dvd (show k + 1 ∣ n from ⟨u, hn⟩)
  have ht : 2 ≤ u := by
    have := Nat.mul_le_mul_left k hN
    rw [Nat.succ_mul] at hn
    rw [Nat.mul_succ] at this
    omega
  exact band_high_rounded_of_stability hk hu heven (by simp [hmod]) ht hN hkN hstable

/-- For any family P with vanishing hole density, the complementary
count holds at the exact reflected integer endpoint n - N - 1. -/
theorem band_high_of_stability {k : ℕ} {c : ℝ} {N : ℕ → ℕ} {P : ℕ → Prop}
    (hk : 3 ≤ k) (hc : ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hstable : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P n →
      ∀ C ⊆ Finset.Icc 1 (N n), Avoids C n → N n - n / (k + 1) ≤ C.card →
        ((Finset.Ioc (n / (k + 1)) (N n) \ C).card : ℝ) < ε * n) :
    ∀ᶠ n in atTop, P n → 2 ∣ n → k + 1 ∣ n → k * N n ≤ n →
      intervalMaximumSize (n - N n - 1) n = n / 2 - n / (k + 1) + 1 := by
  obtain ⟨ε, hε, hmargin⟩ := band_margin hc hN
  filter_upwards [hmargin, hstable ε hε, eventually_gt_atTop 0] with n hm hs hn
  intro hP he hd hkN
  have hroom := hm hd hkN 0 (by rw [Nat.cast_zero]; positivity)
  have hpos : 0 < (k + 1) ^ 5 * (0 + 1) := by positivity
  exact band_high_eq_of_stability hk (Nat.mul_div_cancel' hd).symm
    (Nat.mul_div_cancel' he).symm (by omega) hkN fun C hC ha hsize =>
      hm hd hkN _ (hs hP C hC ha hsize)

end Erdos361.Reciprocal
