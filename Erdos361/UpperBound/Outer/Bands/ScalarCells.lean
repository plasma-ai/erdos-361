module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar cells with affine terminal caps -/

@[expose] public section

namespace Erdos361

/-- A terminal cap has a coefficient for the sample spacing and one for the last strip. -/
structure ScalarCap where
  /-- The coefficient multiplying the spacing. -/
  rise : ℝ
  /-- The coefficient multiplying the physical strip width. -/
  fall : ℝ

/-- Evaluate the two coefficients at a spacing and a physical width. -/
noncomputable def ScalarCap.value (c : ScalarCap) (a w : ℝ) : ℝ := a * c.rise + w * c.fall

/-- All applicable terminal bounds in the small-index, large-index and diverging-index cases. -/
noncomputable def scalarCellCaps (P L : ℕ → ℝ) (cap strip : ℝ) (h : ℕ) :
    List (List ScalarCap) :=
  let common := [⟨0, 1⟩, ⟨0, strip⟩, ⟨cap, 0⟩]
  [common ++ [⟨P h / 2, 0⟩, ⟨0, P h⟩], common ++ [⟨0, L h⟩], common ++ [⟨1 / (h : ℝ), 0⟩]]

/-- A convex combination of two affine bounds, with weight `z` on the first cap. -/
noncomputable def ScalarCap.mix (p q : ScalarCap) (z : ℝ) : ScalarCap :=
  ⟨z * p.rise + (1 - z) * q.rise, z * p.fall + (1 - z) * q.fall⟩

/-- A cell is closed if each terminal alternative has two valid caps whose convex combination
bounds the entire score at the two endpoints. -/
def ScalarCellCloses (top B l u coeff : ℝ) (M : ℕ) (cases : List (List ScalarCap)) : Prop :=
  ∀ caps ∈ cases, ∃ p ∈ caps, ∃ q ∈ caps, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
    l * coeff + (p.mix q z).value l (top - M * l) < B ∧
    u * coeff + (p.mix q z).value u (top - M * u) < B

/-- If both caps bound the same quantity, then their convex combination also bounds it. -/
theorem ScalarCap.le_mix {p q : ScalarCap} {a w v z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hp : v ≤ p.value a w) (hq : v ≤ q.value a w) : v ≤ (p.mix q z).value a w := by
  have h1 := mul_le_mul_of_nonneg_left hp hz
  have h2 := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hz')
  unfold ScalarCap.value ScalarCap.mix at *
  nlinarith

/-- An affine bound holding at both endpoints holds throughout the closed cell. -/
theorem ScalarCap.lt_of_endpoints {c : ScalarCap} {l a u coeff top B : ℝ} {M : ℕ}
    (hla : l ≤ a) (hau : a ≤ u) (hl : l * coeff + c.value l (top - M * l) < B)
    (hu : u * coeff + c.value u (top - M * u) < B) :
    a * coeff + c.value a (top - M * a) < B := by
  rcases le_or_gt 0 (coeff + c.rise - M * c.fall) with h | h
  · have hmono := mul_le_mul_of_nonneg_right hau h
    unfold ScalarCap.value at *
    nlinarith
  · have hmono := mul_le_mul_of_nonpos_right hla h.le
    unfold ScalarCap.value at *
    nlinarith

/-- One terminal alternative supplies every cap in its list. -/
theorem exists_scalarCellCaps {P L : ℕ → ℝ} {cap strip a w v : ℝ} {h : ℕ}
    (hv : v ≤ scalarLast P L cap strip a w h) :
    ∃ caps ∈ scalarCellCaps P L cap strip h, ∀ c ∈ caps, v ≤ c.value a w := by
  have hw : v ≤ w := hv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hstrip : v ≤ w * strip := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htop : v ≤ a * cap := hv.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcases := hv.trans ((min_le_left _ _).trans (min_le_right _ _))
  let common : List ScalarCap := [⟨0, 1⟩, ⟨0, strip⟩, ⟨cap, 0⟩]
  have hc (c : ScalarCap) (hmem : c ∈ common) : v ≤ c.value a w := by
    simp only [common, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> simpa [ScalarCap.value]
  rcases le_max_iff.mp hcases with hp | hx
  · refine ⟨common ++ [⟨P h / 2, 0⟩, ⟨0, P h⟩], by simp [scalarCellCaps, common], ?_⟩
    intro c hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hc c hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simpa [ScalarCap.value, ← mul_div_assoc] using hp.trans (min_le_left _ _)
      · simpa [ScalarCap.value] using hp.trans (min_le_right _ _)
  · rcases le_max_iff.mp hx with hl | hh
    · refine ⟨common ++ [⟨0, L h⟩], by simp [scalarCellCaps, common], ?_⟩
      intro c hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hc c hmem
      · obtain rfl := List.mem_singleton.mp hmem
        simpa [ScalarCap.value] using hl
    · refine ⟨common ++ [⟨1 / (h : ℝ), 0⟩], by simp [scalarCellCaps, common], ?_⟩
      intro c hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hc c hmem
      · obtain rfl := List.mem_singleton.mp hmem
        change v ≤ a * (1 / (h : ℝ)) + w * 0
        rw [mul_zero, add_zero, mul_one_div]
        exact hh

/-- The nonterminal coefficient sum at the left endpoint of a cell. -/
noncomputable def scalarCellCoeff (top l cap : ℝ) (M : ℕ) (P L : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M - 1), scalarDensity P L cap (scalarArity l (top - (i : ℝ) * l))

/-- A closed scalar cell bounds every scalar row model whose scale and row count lie in
the cell. Freezing the arity at the left endpoint weakens each of the row bounds. -/
theorem sum_scalarRows_lt_of_cell {k : ℕ} {l a u cap strip B : ℝ} {P L : ℕ → ℝ}
    {mass : ℕ → ℝ} (hk : 2 ≤ k) (hl : 0 ≤ l) (ha : 0 < a) (hla : l ≤ a) (hau : a ≤ u)
    (hP : Antitone P) (hL : Antitone L) (hm : ScalarRowModel k a P L cap strip mass)
    (hM : 0 < ⌊bandJoin k / a⌋₊)
    (hclose : let top := bandJoin k
      let M := ⌊top / a⌋₊
      let h := scalarArity l (top - ((M - 1 : ℕ) : ℝ) * l)
      ScalarCellCloses top B l u (scalarCellCoeff top l cap M P L) M
        (scalarCellCaps P L cap strip h)) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i < B := by
  let top := bandJoin k
  let M := ⌊top / a⌋₊
  let w := top - M * a
  let f := fun x : ℝ => fun i : ℕ => scalarArity x (top - (i : ℝ) * x)
  let coeff := scalarCellCoeff top l cap M P L
  change 0 < M at hM
  have htop : 0 ≤ top := by unfold top bandJoin bandBaseline; positivity
  have hMx : (M : ℝ) * a ≤ top := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg htop ha.le))
  have hw : 0 ≤ w := sub_nonneg.mpr hMx
  have hf (i : ℕ) (hi : i < M) : f l i ≤ f a i := by
    have hiR : (i : ℝ) < M := by exact_mod_cast hi
    have hpos : 0 < top - (i : ℝ) * a := by linarith [mul_lt_mul_of_pos_right hiR ha]
    exact scalarArity_mono hl hla hpos (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have hbefore : ∑ i ∈ Finset.range (M - 1), mass i ≤ a * coeff := by
    dsimp only [coeff, scalarCellCoeff]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hfl := hf i (by omega)
    have hd : scalarDensity P L cap (f a i) ≤ scalarDensity P L cap (f l i) :=
      min_le_min_right _ (max_le_max (div_le_div_of_nonneg_right (hP hfl) (by norm_num)) (hL hfl))
    exact (hm.1 i hi').trans (mul_le_mul_of_nonneg_left hd ha.le)
  let i := M - 1
  have hi : i < M := by omega
  have hfl := hf i hi
  have hrecip : 1 / (f a i : ℝ) ≤ 1 / (f l i : ℝ) := by
    have hsmall : 0 < f l i := by
      have hheight : 0 < top - (i : ℝ) * l := by
        have hiR : (i : ℝ) < M := by exact_mod_cast hi
        nlinarith [mul_lt_mul_of_pos_right hiR ha, Nat.cast_nonneg (α := ℝ) i]
      have ht1 : top - (i : ℝ) * l < 1 := by
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hklt : 1 / (k : ℝ) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
        have ht : top < 1 := (bandJoin_mem (by omega)).2.trans_lt hklt
        linarith [mul_nonneg (Nat.cast_nonneg i) hl]
      have hf0 : (1 : ℝ) < (1 + l) / (top - (i : ℝ) * l) := by
        rw [lt_div_iff₀ hheight]
        linarith
      have hceil : 1 < ⌈(1 + l) / (top - (i : ℝ) * l)⌉₊ := Nat.lt_ceil.mpr (by simpa using hf0)
      change 0 < ⌈(1 + l) / (top - (i : ℝ) * l)⌉₊ - 1
      omega
    exact one_div_le_one_div_of_le (by exact_mod_cast hsmall) (by exact_mod_cast hfl)
  have hlast : mass i ≤ scalarLast P L cap strip a w (f l i) := by
    refine (hm.2 hM).trans ?_
    unfold scalarLast
    exact min_le_min_right _ (min_le_min_left _ (max_le_max
      (min_le_min (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP hfl) ha.le)
        (by norm_num)) (mul_le_mul_of_nonneg_left (hP hfl) hw))
      (max_le_max (mul_le_mul_of_nonneg_left (hL hfl) hw)
        (by
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrecip ha.le))))
  obtain ⟨caps, hcaps, hcap⟩ := exists_scalarCellCaps hlast
  obtain ⟨p, hp, q, hq, z, hz, hz', hb₀, hb₁⟩ := hclose caps hcaps
  have hlast' := ScalarCap.le_mix hz hz' (hcap p hp) (hcap q hq)
  have hb := ScalarCap.lt_of_endpoints hla hau hb₀ hb₁
  change ∑ j ∈ Finset.range M, mass j < B
  rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
  linarith

end Erdos361
