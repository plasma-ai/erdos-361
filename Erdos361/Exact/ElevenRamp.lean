module

public import Erdos361.Exact.ElevenRampDefs
import Erdos361.Exact.CriticalMultiples
import Erdos361.Exact.ElevenRampBoundary
import Erdos361.Exact.ElevenRampCount
import Erdos361.Exact.ElevenRampEdge
import Erdos361.Exact.ElevenRampGain
import Erdos361.Exact.ElevenRampOrder
import Erdos361.Exact.ElevenRampPartition
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.Tenths
import Mathlib.Tactic.Linarith

/-!
# The order-eleven ramp at three tenths and seven tenths

If the prefix contains almost every multiple of eleven, a competing
set must have ten small terms of one nonzero label. This bounds the
start of every class. Partition inequalities then limit the total
gain over the seven or three baseline progressions to four terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem eleven_threshold {v : ℕ} {A C : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval (3 * v - 1) 11 \ A).card + 1) ≤ v)
    (hCA : C ⊆ A) (hC : C ⊆ Finset.Icc 1 (3 * v)) (hc : 6 * v / 11 ≤ C.card + 10) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * v [MOD 11] → j * v ≤ y + v / 1000 := by
  have hv : 1000000000000 ≤ v := by omega
  have hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 11 ∣ x) → (∑ x ∈ B, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ B, x) + v / 100000000 ≤ 10 * v → False := by
    intro B hB hd hmod hsum
    have hsub : B ⊆ A \ multiplesInInterval (3 * v - 1) 11 := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hB hx, ?_⟩
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hd x hx ⟨i, hi.symm⟩
    have hcost : 11 * (8 * (2 * ((multiplesInInterval (3 * v - 1) 11 \ A).card + 2 * 8) + 3)) ≤
        v / 100000000 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 100000000)).mpr
      linarith only [hh, Nat.zero_le (multiplesInInterval (3 * v - 1) 11 \ A).card]
    exact forbid_deficit_of_multiples (k := 8) (by decide) ha hsub hmod.dvd'
      (hcost.trans (by omega)) (by omega) (by omega)
  obtain ⟨x, B, hx, hcard, hB, hy⟩ := eleven_order hv hC hc
    (fun T hT => hforbid T (hT.trans hCA))
  exact eleven_edge hv h11 hx hcard (hB.trans hCA) hy hforbid

/-- At three tenths the ramp falls strictly short of the three-band value. -/
theorem eleven_ramp_three {v : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hA : A ⊆ Finset.Icc 1 (3 * v)) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval (3 * v - 1) 11 \ A).card + 1) ≤ v) :
    A.card < (3 * (10 * v) + 280) / 55 := by
  have hv : 1000000000000 ≤ v := by omega
  by_contra! hbad
  have hsize : 6 * v / 11 ≤ A.card + 10 := by omega
  have hedge := eleven_threshold h11 ha hh (Finset.Subset.refl _) hA hsize
  obtain ⟨hc, hcount⟩ := eleven_count_three hv h11 hA hedge hsize
  have hf := eleven_feasible (m := 3) h11 (by decide) hA ha hedge hc
  have hg := eleven_gain_three hf (by simp [elevenExcess])
  have hcompare := (tenths_compare h11).1
  omega

/-- At seven tenths the ramp can tie the three-band value. -/
theorem eleven_ramp_seven {v : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hA : A ⊆ Finset.Icc 1 (7 * v)) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval (3 * v - 1) 11 \ A).card + 1) ≤ v) :
    A.card ≤ (14 * (10 * v) + 85) / 55 := by
  have hv : 1000000000000 ≤ v := by omega
  by_contra! hbad
  have hsize : 28 * v / 11 ≤ A.card + 10 := by omega
  let C := A ∩ Finset.Icc 1 (3 * v - 1)
  have hC : C ⊆ Finset.Icc 1 (3 * v) :=
    Finset.inter_subset_right.trans (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have hprefix : 6 * v / 11 ≤ C.card + 10 := by
    have hp := outer_pairs (N := 3 * v - 1) (by omega)
      (show A ⊆ Finset.Icc 1 (10 * v - (3 * v - 1) - 1) by
        rw [show 10 * v - (3 * v - 1) - 1 = 7 * v by omega]
        exact hA) ha
    unfold C
    omega
  have hedge := eleven_threshold h11 ha hh Finset.inter_subset_left hC hprefix
  obtain ⟨hc, hcount⟩ := eleven_count_seven hv h11 hA hedge hsize
  have hf := eleven_feasible (m := 7) h11 (by decide) hA ha hedge hc
  have hg := eleven_gain_seven (H := (multiplesInInterval (3 * v - 1) 11 \ A).card)
    hf (by simp [elevenExcess]) (by
      intro h
      apply eleven_boundary hv hA ha hedge
      simp only [elevenExcess, Nat.sub_self, Nat.zero_div, Nat.cast_zero, sub_zero] at h
      omega)
  have hcompare := (tenths_compare h11).2.1
  omega

end Erdos361.Reciprocal
