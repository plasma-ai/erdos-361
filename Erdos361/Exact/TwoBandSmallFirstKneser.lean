module

public import Erdos361.UpperBound.Outer.Rows
import all Erdos361.Exact.RigidZeroRows
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # A pair of dense rows at the first scales of the two-sevenths plateau -/

@[expose] public section

open OpenMathAgents (sumFinset)
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- Every class of the projected pair is full in the long row.
Count the complement of that row to bound the number of full classes. -/
private theorem two_band_small_first_projection {S : AddSubmonoid ℕ} {x Y T R : ℕ}
    (hx : 0 < x) (htr : T + R ≤ Y) :
    ∃ d : ℕ, 0 < d ∧ d ∣ x ∧
      let W := rowResidues S d T + rowResidues S d R
      (∀ z : ZMod x, (z.cast : ZMod d) ∈ W → z ∈ rowResidues S x Y) ∧
      W.card * x ≤ (rowResidues S x Y).card * d ∧
      ((rowResidues S x T).card + (rowResidues S x R).card) * d ≤ (W.card + 1) * x := by
  have : NeZero x := ⟨hx.ne'⟩
  let A := ![rowResidues S x T, rowResidues S x R]
  have hA (i : Fin 2) : (A i).Nonempty := by
    fin_cases i <;> exact ⟨0, zero_mem_rowResidues _ _ _⟩
  obtain ⟨d, hdx, hd, hpre, hap, -, -, hsize⟩ := kneserZModQuotient x 2 A (by decide) hA
  have : NeZero d := ⟨hd.ne'⟩
  let B (i : Fin 2) := (A i).image (ZMod.cast : ZMod x → ZMod d)
  let W := rowResidues S d T + rowResidues S d R
  have hB : sumFinset B = W := by
    change (0 : Finset (ZMod d)) + (rowResidues S x T).image ZMod.cast +
      (rowResidues S x R).image ZMod.cast = _
    rw [zero_add, image_cast_rowResidues hdx, image_cast_rowResidues hdx]
  have hfull (z : ZMod x) (hz : (z.cast : ZMod d) ∈ W) : z ∈ rowResidues S x Y := by
    apply add_rows htr
    rw [← hB] at hz
    have h := (hpre z).mpr hz
    change z ∈ (0 : Finset (ZMod x)) + rowResidues S x T + rowResidues S x R at h
    rwa [zero_add] at h
  refine ⟨d, hd, hdx, hfull, ?_, ?_⟩
  · let D := rowResidues S x Y
    let π := (ZMod.castHom hdx (ZMod d)).toAddMonoidHom
    have hcomp := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective hdx) Dᶜ
    have himg : Dᶜ.image π ⊆ Wᶜ := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hr) (hfull r h)
    have hle := hcomp.trans (Nat.mul_le_mul_right _ (Finset.card_le_card himg))
    rw [Finset.card_compl, Finset.card_compl, ZMod.card, ZMod.card, Nat.sub_mul,
      Nat.sub_mul, mul_comm d x] at hle
    have hw : W.card ≤ d := by simpa only [ZMod.card] using Finset.card_le_univ W
    have h := Nat.mul_le_mul_left x hw
    rw [mul_comm x W.card] at h
    change W.card * x ≤ D.card * d
    omega
  · have h := sum_card_le_of_aperiodic (by decide : 1 ≤ 2) B
      (fun i => (hA i).image _) hap
    rw [hB, Fin.sum_univ_two] at h
    have hs := Nat.add_le_add (hsize 0) (hsize 1)
    rw [← Nat.add_mul, ← Nat.add_mul] at hs
    exact hs.trans (Nat.mul_le_mul_right x h)

/-- The upper and lower row densities force stabilizer
index eight for a target divisible by 4620. -/
private theorem two_band_small_first_order {d w : ℕ} (hd : 0 < d) (hmiss : ¬ d ∣ 4620)
    (hu : 13 * w < 4 * d) (hl : 6 * d < 17 * (w + 1)) :
    d = 8 := by
  have h : d < 23 := by omega
  interval_cases d <;> first | exact (hmiss (by decide)).elim | omega

/-- The sum of the two shorter rows fills the zero class modulo
eight. Translation by the period covers every multiple above Y. -/
theorem two_band_small_first_kneser {S : AddSubmonoid ℕ} {x Y n T R : ℕ}
    (hx : 0 < x) (hmem : x ∈ S) (hn : n ∉ S) (hd : 4620 ∣ n) (hy : 3 * Y ≤ n)
    (htr : T + R ≤ Y) (hupper : 13 * (rowResidues S x Y).card < 4 * x)
    (hlower : 17 * ((rowResidues S x T).card + (rowResidues S x R).card) > 6 * x) :
    8 ∣ x ∧ ∀ y : ℕ, Y ≤ y → (y : ZMod 8) = 0 → y ∈ S := by
  obtain ⟨d, hd₀, hdx, hfull, hsize, hrank⟩ := two_band_small_first_projection hx htr
  let W := rowResidues S d T + rowResidues S d R
  have hz : (0 : ZMod d) ∈ W := Finset.mem_add.mpr
    ⟨0, zero_mem_rowResidues _ _ _, 0, zero_mem_rowResidues _ _ _, zero_add _⟩
  have htail (y : ℕ) (hy' : Y ≤ y) (hw : (y : ZMod d) ∈ W) : y ∈ S := by
    obtain ⟨z, hz, hzS, heq⟩ := mem_rowResidues_iff.mp
      (hfull y (by rwa [ZMod.cast_natCast hdx]))
    exact Row3.mem_of_natCast_eq hmem hzS heq.symm (by omega)
  have hdn : ¬ d ∣ n := fun h => hn (htail n (by omega)
    (by rwa [(ZMod.natCast_eq_zero_iff n d).mpr h]))
  have hu : 13 * W.card < 4 * d := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    calc
      13 * W.card * x = 13 * (W.card * x) := Nat.mul_assoc _ _ _
      _ ≤ 13 * ((rowResidues S x Y).card * d) := Nat.mul_le_mul_left _ hsize
      _ < 4 * d * x := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm 4]
        exact Nat.mul_lt_mul_of_pos_right hupper hd₀
  have hl : 6 * d < 17 * (W.card + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    rw [Nat.mul_right_comm 6, Nat.mul_assoc 17]
    exact (Nat.mul_lt_mul_of_pos_right hlower hd₀).trans_le
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hrank)
  obtain rfl := two_band_small_first_order hd₀ (fun h => hdn (h.trans hd)) hu hl
  exact ⟨hdx, fun y hy h => htail y hy (h.symm ▸ hz)⟩

end Erdos361.Reciprocal
