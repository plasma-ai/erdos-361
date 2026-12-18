module

public import Erdos361.Exact.ElevenRampDefs
import Mathlib.Data.Finset.Max

/-!
# The boundary pair of labels three and seven

Fix the smallest term y of label seven. Reflect that class around
the target and count it alongside the label-three sites above 10v − y.
Every remaining term of label three forces a missing multiple of eleven.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The excess of labels three and seven together is paid for by one
boundary site and the missing multiples through the short prefix. -/
theorem eleven_boundary {v : ℕ} {A : Finset ℕ} (hv : 1000000000000 ≤ v)
    (hA : A ⊆ Finset.Icc 1 (7 * v)) (ha : Avoids A (10 * v))
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + v / 1000)
    (h7 : 1 ≤ (elevenClass A v 7).card) :
    elevenExcess A v (7 * v) 3 + elevenExcess A v (7 * v) 7 ≤
      1 + ((multiplesInInterval (3 * v - 1) 11 \ A).card : ℤ) := by
  let X := elevenClass A v 3
  let Y := elevenClass A v 7
  have hY : Y.Nonempty := Finset.card_pos.mp h7
  let y := Y.min' hY
  have hy : y ∈ Y := Y.min'_mem hY
  obtain ⟨hyA, hym⟩ := Finset.mem_filter.mp hy
  have hymax := (Finset.mem_Icc.mp (hA hyA)).2
  have hymin := hedge y hyA 7 (by decide) hym
  let d := (7 * v - y) / 11
  have hd : 11 * d = 7 * v - y := Nat.mul_div_cancel' hym.dvd'
  have hcount : Y.card ≤ (Finset.Icc 0 d).card := by
    let f (z : ℕ) := (7 * v - z) / 11
    have hf (z : ℕ) (hz : z ∈ Y) : 11 * f z + z = 7 * v := by
      obtain ⟨hzA, hzm⟩ := Finset.mem_filter.mp hz
      unfold f
      rw [Nat.mul_div_cancel' hzm.dvd', Nat.sub_add_cancel (Finset.mem_Icc.mp (hA hzA)).2]
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hle : y ≤ z := Y.min'_le _ hz
      have := hf z hz
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · intro z hz w hw heq
      have := hf z hz
      have := hf w hw
      omega
  let U := X.filter (fun z => 10 * v < y + z)
  have hupper : U.card ≤ (Finset.Ioc d (4 * v / 11)).card := by
    let f (z : ℕ) := (z - 3 * v) / 11
    have hf (z : ℕ) (hz : z ∈ U) : 11 * f z + 3 * v = z := by
      obtain ⟨hzX, hlt⟩ := Finset.mem_filter.mp hz
      have hzm : z ≡ 3 * v [MOD 11] := (Finset.mem_filter.mp hzX).2
      unfold f
      rw [Nat.mul_div_cancel' hzm.symm.dvd', Nat.sub_add_cancel (by omega)]
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hzX, hlt⟩ := Finset.mem_filter.mp hz
      have hzmax := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hzX).1)).2
      have := hf z hz
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro z hz w hw heq
      have := hf z hz
      have := hf w hw
      omega
  have hlower : (X \ U).card ≤ (multiplesInInterval (3 * v - 1) 11 \ A).card := by
    let f (z : ℕ) := 10 * v - (y + z)
    have hf (z : ℕ) (hz : z ∈ X \ U) : f z + (y + z) = 10 * v := by
      obtain ⟨hzX, hzU⟩ := Finset.mem_sdiff.mp hz
      exact Nat.sub_add_cancel (le_of_not_gt fun h => hzU (Finset.mem_filter.mpr ⟨hzX, h⟩))
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hzA, hzm⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
      have hzmin := hedge z hzA 3 (by decide) hzm
      have heq := hf z hz
      have hdiv : 11 ∣ f z := by
        have h := hym.add hzm
        rw [show 7 * v + 3 * v = 10 * v by omega] at h
        exact h.dvd'
      have hpair : ({y, z} : Finset ℕ) ⊆ A :=
        Finset.insert_subset hyA (Finset.singleton_subset_iff.mpr hzA)
      have hsum := ha {y, z} (Finset.mem_powerset.mpr hpair)
      rw [Finset.sum_pair (show y ≠ z by omega)] at hsum
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨f z / 11,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, ?_⟩
      intro hmem
      have hnot : f z ∉ ({y, z} : Finset ℕ) := by simp; omega
      apply ha (insert (f z) {y, z}) (Finset.mem_powerset.mpr (Finset.insert_subset hmem hpair))
      rwa [Finset.sum_insert hnot, Finset.sum_pair (show y ≠ z by omega)]
    · intro z hz w hw heq
      have := hf z hz
      have := hf w hw
      omega
  have hsplit : (X \ U).card + U.card = X.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [Nat.card_Icc] at hcount
  rw [Nat.card_Ioc] at hupper
  unfold elevenExcess
  unfold X Y at *
  omega

end Erdos361.Reciprocal
