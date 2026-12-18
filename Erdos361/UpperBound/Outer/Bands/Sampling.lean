module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Outer.Bands.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical row masses on the numerical mesh at the join

When the clipped physical cutoff ends before the join, extra numerical rows carry zero
mass. An occupied terminal row counts positive members in a single interval of width at
most the numerical strip width. -/

@[expose] public section

namespace Erdos361

/-- The normalized mass of a row of the exact Apéry partition, with zero for the extra
numerical rows at a larger cutoff. -/
noncomputable def bandRowMass (S : AddSubmonoid ℕ) (n x E i : ℕ) : ℝ :=
  if i < E / x then ((rowResidues S x (E - i * x)).card : ℝ) / n else 0

/-- The physical row count is no greater than the row count at the band join. -/
theorem div_le_bandJoin_floor {k n x E : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) : E / x ≤ ⌊bandJoin k / ((x : ℝ) / n)⌋₊ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hjoin : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hcast : (E : ℝ) ≤ bandJoin k * n := (Nat.cast_le.mpr hE).trans (Nat.floor_le (by positivity))
  have hxE : ((E / x : ℕ) : ℝ) * x ≤ E := by exact_mod_cast Nat.div_mul_le_self E x
  apply Nat.le_floor
  rw [le_div_iff₀ (div_pos hxR hnR), mul_div_assoc', div_le_iff₀ hnR]
  exact hxE.trans hcast

/-- The row masses at the numerical join sum to the actual normalized clipped count. -/
theorem sum_bandRowMass_eq {S : AddSubmonoid ℕ} {k n x E : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hE : E ≤ ⌊bandJoin k * n⌋₊) :
    ∑ i ∈ Finset.range ⌊bandJoin k / ((x : ℝ) / n)⌋₊, bandRowMass S n x E i =
      (semigroupPrefixCard S E : ℝ) / n := by
  rw [semigroupPrefixCard_eq_sum_rowResidues hxS hx hmin E, Nat.cast_sum, Finset.sum_div]
  calc
    _ = ∑ i ∈ Finset.range (E / x), bandRowMass S n x E i := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (div_le_bandJoin_floor hn hx hE))
      intro i _ hi
      rw [bandRowMass, ite_eq_right (fun h => hi (Finset.mem_range.mpr h))]
    _ = _ := Finset.sum_congr rfl fun i hi => by
      rw [bandRowMass, ite_eq_left (Finset.mem_range.mp hi)]

/-- A sample at the numerical join supplies a valid strict budget for the corresponding
occupied physical row through the clipped cutoff. -/
theorem scalarArity_mul_physicalHeight_lt {k n x E i : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hi : i < E / x) :
    scalarArity ((x : ℝ) / n) (bandJoin k - i * ((x : ℝ) / n)) * (E - i * x) < n + x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  let a := (x : ℝ) / n
  let t := bandJoin k - i * a
  let Y := E - i * x
  have hiE : (i + 1) * x ≤ E :=
    (Nat.mul_le_mul_right x (Nat.succ_le_of_lt hi)).trans (Nat.div_mul_le_self E x)
  have hix : i * x ≤ E := by rw [Nat.add_mul, Nat.one_mul] at hiE; omega
  have hY : x ≤ Y := by rw [Nat.add_mul, Nat.one_mul] at hiE; omega
  have hjoin : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hcast : (E : ℝ) ≤ bandJoin k * n := (Nat.cast_le.mpr hE).trans (Nat.floor_le (by positivity))
  have hYt : (Y : ℝ) ≤ t * n := by
    dsimp [Y, t, a]
    rw [Nat.cast_sub hix, Nat.cast_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hnR.ne']
    linarith
  have ht : 0 < t := by
    have hY' : (0 : ℝ) < Y := hxR.trans_le (by exact_mod_cast hY)
    exact pos_of_mul_pos_left (hY'.trans_le hYt) hnR.le
  have hq : 0 < (1 + a) / t := div_pos (by dsimp [a]; positivity) ht
  have hceil : 0 < ⌈(1 + a) / t⌉₊ := Nat.ceil_pos.mpr hq
  have hh : (scalarArity a t : ℝ) < (1 + a) / t := Nat.lt_ceil.mp (by
    unfold scalarArity
    omega)
  have hh' := (lt_div_iff₀ ht).mp hh
  have hprod := mul_lt_mul_of_pos_right hh' hnR
  have hbudget : (scalarArity a t : ℝ) * Y < n + x := by
    have ha : a * n = x := div_mul_cancel₀ _ hnR.ne'
    calc (scalarArity a t : ℝ) * Y ≤ (scalarArity a t : ℝ) * (t * n) :=
          mul_le_mul_of_nonneg_left hYt (Nat.cast_nonneg _)
      _ = (scalarArity a t : ℝ) * t * n := (mul_assoc ..).symm
      _ < n + x := by rwa [add_mul, one_mul, ha] at hprod
  exact_mod_cast hbudget

/-- A row with height in the first period above the least member counts precisely the
positive members through that height. -/
theorem rowResidues_card_eq_prefix_of_lt_twice {S : AddSubmonoid ℕ} {x Y : ℕ}
    (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hlo : x ≤ Y) (hhi : Y < 2 * x) :
    (rowResidues S x Y).card = semigroupPrefixCard S Y := by
  have hdiv : Y / x = 1 := by
    have hlo' := (Nat.le_div_iff_mul_le hx).mpr (show 1 * x ≤ Y by simpa using hlo)
    have hhi' := (Nat.div_lt_iff_lt_mul hx).mpr hhi
    omega
  rw [semigroupPrefixCard_eq_sum_rowResidues hxS hx hmin Y, hdiv, Finset.sum_range_one, Nat.zero_mul,
    Nat.sub_zero]

/-- If the numerical terminal row is occupied, it occupies a single physical strip. -/
theorem bandRowMass_last_le_site {S : AddSubmonoid ℕ} {k n x E : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    bandRowMass S n x E (M - 1) ≤ bandJoin k - M * a + 1 / (n : ℝ) := by
  intro a M
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have ha : 0 < a := div_pos hxR hnR
  have hjoin : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hstrip : 0 ≤ bandJoin k - M * a := by
    linarith [(le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hjoin ha.le))]
  by_cases hrow : M - 1 < E / x
  swap
  · rw [bandRowMass, ite_eq_right hrow]
    exact add_nonneg hstrip (by positivity)
  rw [bandRowMass, ite_eq_left hrow, div_le_iff₀ hnR]
  have hM : E / x = M := by
    have h := div_le_bandJoin_floor hn hx hE
    change E / x ≤ M at h
    omega
  have hM0 : 0 < M := by omega
  let Y := E - (M - 1) * x
  have hprod : M * x ≤ E := hM ▸ Nat.div_mul_le_self E x
  have hprod' : E < (M + 1) * x := (Nat.div_lt_iff_lt_mul hx).mp (by omega)
  have hd : M * x = (M - 1) * x + x := by
    calc M * x = (M - 1 + 1) * x := by rw [Nat.sub_add_cancel hM0]
      _ = (M - 1) * x + x := by rw [Nat.add_mul, Nat.one_mul]
  have hix : (M - 1) * x ≤ E := by omega
  have hxY : x ≤ Y := by omega
  have hY2 : Y < 2 * x := by
    rw [Nat.add_mul, Nat.one_mul, hd] at hprod'
    omega
  change ((rowResidues S x Y).card : ℝ) ≤ _
  rw [rowResidues_card_eq_prefix_of_lt_twice hx hxS hmin hxY hY2]
  have hcount : semigroupPrefixCard S Y ≤ Y - x + 1 := by
    classical
    have hsub : ((Finset.Icc 1 Y).filter (· ∈ S)) ⊆ Finset.Icc x Y := by
      intro y hy
      obtain ⟨hyI, hyS⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy0, hyY⟩ := Finset.mem_Icc.mp hyI
      exact Finset.mem_Icc.mpr ⟨hmin y hyS hy0, hyY⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
  have hcountR := (Nat.cast_le (α := ℝ)).mpr hcount
  rw [Nat.cast_add, Nat.cast_sub hxY, Nat.cast_one] at hcountR
  have hcast : (E : ℝ) ≤ bandJoin k * n := (Nat.cast_le.mpr hE).trans (Nat.floor_le (by positivity))
  have hcastY : (Y : ℝ) = E - ((M : ℝ) - 1) * x := by
    dsimp [Y]
    rw [Nat.cast_sub hix, Nat.cast_mul, Nat.cast_sub hM0, Nat.cast_one]
  have hscale : ((M : ℝ) * a) * n = M * x := by
    rw [mul_assoc]
    dsimp [a]
    rw [div_mul_cancel₀ _ hnR.ne']
  rw [add_mul, sub_mul, hscale, div_mul_cancel₀ _ hnR.ne']
  nlinarith

/-- A numerical row bound at the join gives the band-base bound for the original
cutoff, with the clipping error of one member. -/
theorem semigroupPrefixCard_le_of_bandRowMass {S : AddSubmonoid ℕ} {k n x : ℕ} {s C : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hmass : ∑ i ∈ Finset.range ⌊bandJoin k / ((x : ℝ) / n)⌋₊,
      bandRowMass S n x ⌊min s (bandJoin k) * n⌋₊ i ≤ bandBaseline k + C / n) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * bandBase k s + C + 1 := by
  have hE : ⌊min s (bandJoin k) * n⌋₊ ≤ ⌊bandJoin k * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_bandRowMass_eq hn hx hxS hmin hE, div_le_iff₀ hnR, add_mul,
    div_mul_cancel₀ _ hnR.ne'] at hmass
  exact semigroupPrefixCard_le_of_join_clip S (by simpa [mul_comm] using hmass)

end Erdos361
