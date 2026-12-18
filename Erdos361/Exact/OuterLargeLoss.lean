module

public import Erdos361.Exact.OuterLargeData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The endpoint loss at the first compatible arity

For bands six through nine the span gives a strict bound on the Lev
parameter. The first compatible arity can equal twice the incremented
parameter, but then the span inequality is strict. This suffices for
the same loss comparison as in all larger bands.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b s : ℝ} {k d κ j : ℕ}

theorem OuterLargeGeometry.step (G : OuterLargeGeometry U S P a s k d κ j b)
    (D : OuterProfileData U S P a s k) :
    bandBase k s ≤ d * P s ∧ (d : ℝ) * P s ≤ b - a := by
  have hm : 0 < P s :=
    (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le
      ((le_max_left _ _).trans D.hm)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast G.hd
  have hκ : (1 : ℝ) ≤ κ := by exact_mod_cast G.hκ
  exact ⟨D.hm.trans (le_mul_of_one_le_left hm.le hd),
    (le_mul_of_one_le_left (by positivity) hκ).trans G.hlo⟩

/-- Below band ten the least element leaves room for fewer than
`⌊(k+1)/2⌋` steps of the normalized mass. -/
theorem OuterLargeGeometry.low (G : OuterLargeGeometry U S P a s k d κ j b)
    (D : OuterProfileData U S P a s k)
    (ha : ((k : ℝ) + 3 - ((k + 1) / 2 : ℕ)) * bandBaseline k < a) :
    2 * (κ + 1) < j ∨
      (2 * (κ + 1) = j ∧ 1 < κ ∧ b - a < ((κ : ℝ) + 1) * (d * P s)) := by
  let m := (k + 1) / 2
  have hk := D.hk
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by unfold m; omega)
  obtain ⟨hbase, hspan⟩ := G.step D
  have hflat : bandBaseline k ≤ d * P s := (le_max_left _ _).trans hbase
  have hslope : s - 1 / ((k : ℝ) + 1) ≤ d * P s := (le_max_right _ _).trans hbase
  have heq : ((k : ℝ) + 2) * bandBaseline k = 1 / ((k : ℝ) + 1) := by
    unfold bandBaseline
    field_simp
  have hshort : b - a < (m : ℝ) * (d * P s) := by
    change ((k : ℝ) + 3 - m) * bandBaseline k < a at ha
    linarith only [G.hb, hslope, ha, heq, mul_le_mul_of_nonneg_left hflat (sub_nonneg.mpr hm)]
  have hpos : 0 < (d : ℝ) * P s :=
    (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le hflat
  have hκ : κ < m := by
    exact_mod_cast lt_of_mul_lt_mul_right (G.hlo.trans_lt hshort) hpos.le
  have hj : k < j := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hs := (lt_div_iff₀ hk').mp D.hu
    by_contra! h
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast h
    have hsum : a + b + d * P s ≤ 2 * s := by linarith only [G.hb, hspan]
    linarith only [G.hj, hs, mul_le_mul hj' hsum
      (show 0 ≤ a + b + d * P s by linarith only [D.ha, hspan, hpos]) hk'.le]
  by_cases h : 2 * (κ + 1) < j
  · exact Or.inl h
  have hkm : m = κ + 1 := by unfold m at *; omega
  refine Or.inr ⟨by unfold m at *; omega, by omega, ?_⟩
  simpa only [hkm, Nat.cast_add, Nat.cast_one] using hshort

/-- If the span were longer than one full progression, the loss at
either end would be too small to keep the target out of the interval. -/
theorem OuterLargeGeometry.saturated (G : OuterLargeGeometry U S P a s k d κ j b)
    (D : OuterProfileData U S P a s k)
    (harity : 2 * (κ + 1) < j ∨
      (2 * (κ + 1) = j ∧ 1 < κ ∧ b - a < ((κ : ℝ) + 1) * (d * P s)))
    (hq : (j : ℝ) * (a + b - d * P s) ≤ 2) :
    b - a = d * P s ∧ (j : ℝ) * (a + b - d * P s) = 2 := by
  let t := (d : ℝ) * P s
  have hw : t ≤ b - a := (G.step D).2
  have hκ : (1 : ℝ) ≤ κ := by exact_mod_cast G.hκ
  have hj : 2 * (κ + 1) ≤ j := harity.elim le_of_lt fun h => h.1.le
  have hj' : 2 * ((κ : ℝ) + 1) ≤ j := by exact_mod_cast hj
  have hdef : 0 ≤ ((κ : ℝ) - 1) * (((κ : ℝ) + 1) * t - (b - a)) :=
    mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr G.hhi)
  have hroom := mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hw)
  have hgap := G.hgap (by omega)
  unfold outerLargeLoss at hgap
  have hlow : 1 ≤ (j : ℝ) * a + κ * (2 * (b - a) - ((κ : ℝ) + 1) * t) := by
    rcases hgap with h | h
    · exact h
    · unfold t at hdef hroom
      linarith only [h, G.hj, hdef, hroom]
  change (j : ℝ) * (a + b - t) ≤ 2 at hq
  refine ⟨le_antisymm ?_ hw, hq.antisymm ?_⟩
  · by_contra! h
    rcases harity with hstrict | ⟨_, hk, hstrict⟩
    · have hj₀ : 2 * ((κ : ℝ) + 1) < j := by exact_mod_cast hstrict
      have := mul_pos (sub_pos.mpr hj₀) (sub_pos.mpr h)
      linarith only [this, hq, hlow, hdef]
    · have hk' : (1 : ℝ) < κ := by exact_mod_cast hk
      have := mul_pos (sub_pos.mpr hk') (sub_pos.mpr hstrict)
      unfold t at hlow hq hroom
      linarith only [this, hq, hlow, hroom]
  · change 2 ≤ (j : ℝ) * (a + b - t)
    linarith only [hlow, hroom, hdef]

end Erdos361.Reciprocal
