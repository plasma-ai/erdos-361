module

public import Erdos361.Exact.SevenFinite
import all Erdos361.Exact.SevenBounds
import Erdos361.Exact.SevenLabels
import Erdos361.UpperBound.General.Labels
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The two residue classes between one sixth and one fifth

The margin above one sixth leaves room to complete a residue sum
with six groups of multiples of seven. In the most frequent class
the sites above the threshold cannot accommodate all but five terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Six representatives lie near the threshold, even when the
ambient prefix has length only a little above one sixth. -/
private theorem fifth_seven_near {C : Finset ℕ} {n N : ℕ} (j : ℕ)
    (hl : n / 6 + 1000 ≤ N) (hC : C ⊆ Finset.Icc 1 N)
    (hsize : (N + n) / 7 - n / 6 ≤ C.card)
    (hmajor : C.card ≤ (C.filter fun x => 7 ∣ x + j * n).card + 5) :
    6 ≤ ((C.filter fun x => 7 ∣ x + j * n).filter (· ≤ n / 6 + 126)).card := by
  let D := C.filter fun x => 7 ∣ x + j * n
  let T := D.filter fun x => ¬ x ≤ n / 6 + 126
  have hbound := card_mul_le_of_same_label (lo := n / 6 + 126) (hi := N)
    (by decide : 0 < 7) T (-((j * n : ℕ) : ZMod 7)) (by
      intro x hx
      obtain ⟨hxD, hxlo⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxC, hdiv⟩ := Finset.mem_filter.mp hxD
      refine ⟨by omega, (Finset.mem_Icc.mp (hC hxC)).2, ?_⟩
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv)
  have htotal : (D.filter (· ≤ n / 6 + 126)).card + T.card = D.card :=
    D.card_filter_add_card_filter_not (· ≤ n / 6 + 126)
  change C.card ≤ D.card + 5 at hmajor
  change 6 ≤ (D.filter (· ≤ n / 6 + 126)).card
  omega

/-- A competitive prefix with few missing multiples has only the
zero class and the class of minus the target. -/
theorem fifth_seven_bounds {A : Finset ℕ} {n N : ℕ} (h7 : ¬ 7 ∣ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n) (hsize : sevenCount N n ≤ A.card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x) := by
  let C := A \ multiplesInInterval N 7
  have hC : C ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hA
  have hdiv (x : ℕ) (hx : x ∈ C) : ¬ 7 ∣ x := by
    intro h
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (hC hx)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨x / 7, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hpos h) (by decide), Nat.div_le_div_right hle⟩,
      Nat.mul_div_cancel' h⟩)
  have hcount : (N + n) / 7 - n / 6 ≤ C.card := by
    have h : A.card ≤ C.card + (multiplesInInterval N 7).card :=
      Finset.card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N (by decide)] at h
    unfold sevenCount at hsize
    omega
  have hhit (B : Finset ℕ) (hB : B ⊆ C) (hsum : 1000 * (∑ b ∈ B, b) ≤ 999 * n) :
      ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n := by
    intro hd
    apply forbid_deficit_of_multiples (k := 6) (by decide) ha hB <;> omega
  obtain ⟨j, hj, hmajor⟩ := seven_labels h7 hdiv (by
    intro B hB hcard
    have hsum : ∑ b ∈ B, b ≤ 3 * N := by
      apply le_trans _ (Nat.mul_le_mul_right N hcard)
      simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) N
        (fun _ hb => (Finset.mem_Icc.mp (hC (hB hb))).2)
    exact hhit B hB (by omega))
  have hnear := fifth_seven_near j hl hC hcount hmajor
  have h1 := seven_major_one (by omega) hj hnear hhit
  simp only [h1, one_mul] at hnear
  intro x hx
  by_cases hd : 7 ∣ x
  · exact Or.inl hd
  apply Or.inr
  apply seven_residue h7 (by omega) (by omega) hC hdiv hnear hhit x
  refine Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact hd (dvd_mul_right _ _)

end Erdos361.Reciprocal
