module

public import Erdos361.ArcGrid
public import Erdos361.ArcGridTrim
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# The finite list of modular equations

The grid cell with index `j` is the open interval between `j/D` and
`(j+1)/D` in normalized coordinates. A listed tuple of cells brackets
the target 1 between the sums of its lower and upper endpoints.
-/

@[expose] public section

namespace Erdos361

/-- The integer point `x`, normalized by `n`, is strictly inside the cell. -/
def InGridCell {D : ℕ} (n : ℕ) (j : Fin D) (x : ℕ) : Prop :=
  j.val * n < D * x ∧ D * x < (j.val + 1) * n

/-- The tuple of grid cells can contain a tuple summing to the target. -/
def ListedArcs {D k : ℕ} (j : Fin k → Fin D) : Prop :=
  (∑ i, (j i).val) ≤ D ∧ D ≤ (∑ i, (j i).val) + k

theorem exists_gridCell {D n x : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hx : x < n) (hoff : ¬ n ∣ D * x) : ∃ j : Fin D, InGridCell n j x := by
  have hj : D * x / n < D := (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left hx hD)
  refine ⟨⟨D * x / n, hj⟩, lt_of_le_of_ne (Nat.div_mul_le_self _ _) ?_, ?_⟩
  · intro heq
    exact hoff ⟨_, heq.symm.trans (Nat.mul_comm _ _)⟩
  · simpa [Nat.mul_comm n] using Nat.lt_mul_div_succ (D * x) hn

/-- Within fewer than `D` open cells, a modular zero in a listed tuple has
ordinary sum exactly `n`. Every tuple of ordinary sum `n` is listed. -/
theorem sum_eq_iff_listed_modular_zero {D n k : ℕ} {j : Fin k → Fin D} {x : Fin k → ℕ}
    (hn : 0 < n) (hk : k < D) (hcell : ∀ i, InGridCell n (j i) (x i)) :
    (∑ i, x i) = n ↔ ListedArcs j ∧ (∑ i, (x i : ZMod n)) = 0 := by
  let s := ∑ i, (j i).val
  let t := ∑ i, x i
  have hlo : s * n ≤ D * t := by
    simpa [s, t, Finset.sum_mul, Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hcell i).1.le)
  have hhi : D * t ≤ (s + k) * n := by
    simpa [s, t, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hcell i).2.le)
  have hcast : (∑ i, (x i : ZMod n)) = (t : ZMod n) := (Nat.cast_sum _ _).symm
  rw [hcast, ZMod.natCast_eq_zero_iff]
  change t = n ↔ (s ≤ D ∧ D ≤ s + k) ∧ n ∣ t
  constructor
  · rintro rfl
    exact ⟨⟨Nat.le_of_mul_le_mul_right hlo hn, Nat.le_of_mul_le_mul_right hhi hn⟩, dvd_rfl⟩
  · rintro ⟨⟨hslo, hshi⟩, hdiv⟩
    have hs : 0 < s := by omega
    have ht : t ≠ 0 := by
      intro hz
      rw [hz, Nat.mul_zero] at hlo
      exact (Nat.not_lt_of_ge hlo) (Nat.mul_pos hs hn)
    have htwo : D * t < D * (2 * n) := calc
      D * t ≤ (s + k) * n := hhi
      _ < (D + D) * n := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_of_le_of_lt hslo hk) hn
      _ = D * (2 * n) := by ring
    exact Nat.eq_of_dvd_of_lt_two_mul ht hdiv (Nat.lt_of_mul_lt_mul_left htwo)

/-- There is no injective solution to any listed modular equation of arity at
most `K` whose entries all belong to `A`. Both the list of labels and the
list of arities are finite. -/
def NoListedTuple (D n K : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ≤ K, ∀ (j : Fin k → Fin D), ListedArcs j →
    ∀ x : Fin k → ℕ, Function.Injective x → (∀ i, x i ∈ A ∧ InGridCell n (j i) (x i)) →
    (∑ i, (x i : ZMod n)) ≠ 0

/-- On a trimmed, endpoint-free set, avoidance is equivalent to excluding
injective zero-sum tuples from the finite lists of cells of bounded length. -/
theorem avoids_iff_no_listed_tuple {a : ℚ} {D n : ℕ} {A : Finset ℕ}
    (ha : 0 < a) (hn : 0 < n) (hfine : ⌊1 / a⌋₊ < D)
    (hA : ∀ x ∈ A, ⌊a * n⌋₊ < x ∧ x < n ∧ ¬ n ∣ D * x) :
    Avoids A n ↔ NoListedTuple D n ⌊1 / a⌋₊ A := by
  classical
  constructor
  · intro hav k hk j hj x hinj hx hzero
    have hsum := (sum_eq_iff_listed_modular_zero hn (lt_of_le_of_lt hk hfine)
      (fun i => (hx i).2)).mpr ⟨hj, hzero⟩
    let B := Finset.univ.image x
    have hB : B ⊆ A := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hx i).1
    apply hav B (Finset.mem_powerset.mpr hB)
    exact (Finset.sum_image (f := id) hinj.injOn).trans hsum
  · intro h B hB hsum
    have hsub := Finset.mem_powerset.mp hB
    have hk := card_le_of_fractional_cutoff ha hn (fun b hb => (hA b (hsub hb)).1) hsum
    let x (i : Fin B.card) : ℕ := (B.equivFin.symm i).val
    have hinj : Function.Injective x := Subtype.val_injective.comp B.equivFin.symm.injective
    have hx (i : Fin B.card) : x i ∈ A := hsub (B.equivFin.symm i).property
    have hsum' : (∑ i, x i) = n := calc
      _ = ∑ b : B, (b : ℕ) := B.equivFin.symm.sum_comp Subtype.val
      _ = ∑ b ∈ B, b := (Finset.sum_subtype B (fun _ => Iff.rfl) id).symm
      _ = n := hsum
    choose j hj using fun i => exists_gridCell (Nat.zero_lt_of_lt hfine) hn
      (hA (x i) (hx i)).2.1 (hA (x i) (hx i)).2.2
    obtain ⟨hlisted, hzero⟩ := (sum_eq_iff_listed_modular_zero hn (lt_of_le_of_lt hk hfine) hj).mp hsum'
    exact h _ hk j hlisted x hinj (fun i => ⟨hx i, hj i⟩) hzero

/-- The normalized point lies in one of the open cells between grid marks
`l` and `r`. -/
def InSelectedArc (D n l r x : ℕ) : Prop :=
  ∃ j : Fin D, l ≤ j.val ∧ j.val < r ∧ InGridCell n j x

/-- With both rational cutoffs marked, the selected cells contain exactly
the points in the trimmed interval that avoid all the grid endpoints. -/
theorem inSelectedArc_iff {D n l r x : ℕ} {a c : ℚ} (hD : 0 < D) (hn : 0 < n)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hl : (l : ℚ) = a * D) (hr : (r : ℚ) = c * D) :
    InSelectedArc D n l r x ↔ ⌊a * n⌋₊ < x ∧ x ≤ ⌊c * n⌋₊ ∧ ¬ n ∣ D * x := by
  have hDr : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have lower : l * n < D * x ↔ a * n < (x : ℚ) := by
    rw [← Nat.cast_lt (α := ℚ), Nat.cast_mul, Nat.cast_mul, hl, mul_right_comm, mul_comm (D : ℚ)]
    exact mul_lt_mul_iff_of_pos_right hDr
  have upper : D * x ≤ r * n ↔ (x : ℚ) ≤ c * n := by
    rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, Nat.cast_mul, hr, mul_right_comm c, mul_comm (D : ℚ)]
    exact mul_le_mul_iff_of_pos_right hDr
  constructor
  · rintro ⟨j, hlj, hjr, hxlo, hxhi⟩
    have hlow := lower.mp ((Nat.mul_le_mul_right n hlj).trans_lt hxlo)
    have hpositive : 0 < x := by
      by_contra! h
      have : x = 0 := by omega
      simp [this] at hxlo
    refine ⟨(Nat.floor_lt' hpositive.ne').mpr hlow,
      Nat.le_floor (upper.mp (hxhi.le.trans (Nat.mul_le_mul_right n hjr))), ?_⟩
    rintro ⟨k, heq⟩
    rw [heq, mul_comm n k] at hxlo hxhi
    have hjk := Nat.lt_of_mul_lt_mul_right hxlo
    have hkj := Nat.lt_of_mul_lt_mul_right hxhi
    omega
  · rintro ⟨hlo, hhi, hoff⟩
    have hlx := lower.mpr ((Nat.floor_lt' (by omega : x ≠ 0)).mp hlo)
    have hxr : (x : ℚ) ≤ c * n := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (mul_nonneg hc0 hnq.le))
    have hxn : x < n := Nat.cast_lt.mp (hxr.trans_lt (by simpa using mul_lt_mul_of_pos_right hc1 hnq))
    obtain ⟨j, hj⟩ := exists_gridCell hD hn hxn hoff
    refine ⟨j, ?_, ?_, hj⟩
    · by_contra! hjl
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right n hjl)) (hlx.trans hj.2)
    · by_contra! hrj
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right n hrj)) (hj.1.trans_le (upper.mpr hxr))

/-- A single rational grid works for every target. Selected-arc sets avoid the
target precisely when the bounded modular tuple tests pass. Some such set
lies within the trimming and endpoint loss of the extremum. -/
theorem exists_arc_reduction {a c : ℚ} (ha : 0 < a) (hac : a < c) (hc : c < 1) :
    ∃ D l r : ℕ, 2 * ⌊1 / a⌋₊ < D ∧ 2 ∣ D ∧ (l : ℚ) = a * D ∧ (r : ℚ) = c * D ∧
    ∀ n : ℕ, 0 < n →
      (∀ A : Finset ℕ, (∀ x ∈ A, InSelectedArc D n l r x) →
        (Avoids A n ↔ NoListedTuple D n ⌊1 / a⌋₊ A)) ∧
      ∃ A : Finset ℕ, (∀ x ∈ A, InSelectedArc D n l r x) ∧ Avoids A n ∧
        maximumSize c n ≤ A.card + ⌊a * n⌋₊ + D := by
  have hc0 := (ha.trans hac).le
  obtain ⟨D, l, r, hfine, heven, hl, hr⟩ := exists_arc_grid ha.le hc0 ⌊1 / a⌋₊
  have hD : 0 < D := by omega
  refine ⟨D, l, r, hfine, heven, hl, hr, ?_⟩
  intro n hn
  have hmem := fun x => inSelectedArc_iff (x := x) hD hn hc0 hc hl hr
  constructor
  · intro A hA
    apply avoids_iff_no_listed_tuple ha hn (by omega)
    intro x hx
    obtain ⟨hlo, hhi, hoff⟩ := (hmem x).mp (hA x hx)
    have hlt : ⌊c * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr hn : (0 : ℚ) < n))
    exact ⟨hlo, hhi.trans_lt hlt, hoff⟩
  · obtain ⟨A, hsub, hav, hoff, hsize⟩ := exists_grid_trimmed_avoiding a hc hD hn
    refine ⟨A, ?_, hav, hsize⟩
    intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub hx)
    exact (hmem x).mpr ⟨hlo, hhi, hoff x hx⟩

/-- Maximum size of a selected-arc set passing the finite modular tests. -/
noncomputable def arcMaximum (D n l r K : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).powerset.filter fun A =>
    (∀ x ∈ A, InSelectedArc D n l r x) ∧ NoListedTuple D n K A).sup Finset.card

/-- On one fixed grid the finite modular optimization approximates the original
maximum, with at most the loss of the first cut and the grid endpoints. -/
theorem exists_arc_maximum_bounds {a c : ℚ} (ha : 0 < a) (hac : a < c) (hc : c < 1) :
    ∃ D l r : ℕ, 2 * ⌊1 / a⌋₊ < D ∧ 2 ∣ D ∧ (l : ℚ) = a * D ∧ (r : ℚ) = c * D ∧
      ∀ n : ℕ, 0 < n → arcMaximum D n l r ⌊1 / a⌋₊ ≤ maximumSize c n ∧
        maximumSize c n ≤ arcMaximum D n l r ⌊1 / a⌋₊ + ⌊a * n⌋₊ + D := by
  classical
  obtain ⟨D, l, r, hfine, heven, hl, hr, hgrid⟩ := exists_arc_reduction ha hac hc
  refine ⟨D, l, r, hfine, heven, hl, hr, ?_⟩
  intro n hn
  obtain ⟨htest, A, hA, hav, hsize⟩ := hgrid n hn
  have hmem := fun x => inSelectedArc_iff (x := x) (by omega : 0 < D) hn (ha.trans hac).le hc hl hr
  constructor
  · unfold arcMaximum
    apply Finset.sup_le
    intro B hB
    obtain ⟨_, hsel, hpass⟩ := Finset.mem_filter.mp hB
    apply Finset.le_sup (f := Finset.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (htest B hsel).mpr hpass⟩
    intro x hx
    obtain ⟨hlo, hhi, _⟩ := (hmem x).mp (hsel x hx)
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  · have hlt : ⌊c * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr hn : (0 : ℚ) < n))
    have hsub : A ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.mpr (((hmem x).mp (hA x hx)).2.1.trans_lt hlt)
    have hcard : A.card ≤ arcMaximum D n l r ⌊1 / a⌋₊ := by
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hA, (htest A hA).mp hav⟩
    omega

end Erdos361
