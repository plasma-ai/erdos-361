module

public import Erdos361.UpperBound.Rows.Row20.Joint.Cover
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Pure-eight rows of the all-420 geometric comparison -/

@[expose] public section

namespace Erdos361.Row20.Joint

open Filter Certificates

/-- A pure row obeys its arity budget at the upper sampling cutoff and the
given rate at both scale endpoints. -/
def pureRowOK (arity : ℕ) (rate : NQ) (c : Cell) (r : Row) : Bool :=
  match r.pos, r.neg with
  | [i], [] =>
    NQ.le (NQ.nsmul arity (sampling c)) (NQ.add (NQ.ofNat 1) (NQ.nsmul (arity * i + 1) c.aLo)) &&
    NQ.le (NQ.mul rate c.aLo) r.costLo && NQ.le (NQ.mul rate c.aHi) r.costHi
  | _, _ => false

/-- The pure eightfold rows use rate `31/200`. -/
abbrev pureEightRowOK := pureRowOK 8 (NQ.ofFrac 31 200)

private theorem position_interpolation {c : Cell} {a : ℝ} (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ (c.aHi.val : ℝ)) :
    (1 - c.position a) * (c.aLo.val : ℝ) + c.position a * (c.aHi.val : ℝ) = a := by
  by_cases ht : (c.aHi.val : ℝ) - c.aLo.val = 0
  · have ha : (c.aLo.val : ℝ) = a := by linarith
    simp [Cell.position, ha]
  · have h := div_mul_cancel₀ (a - c.aLo.val : ℝ) ht
    change c.position a * ((c.aHi.val : ℝ) - c.aLo.val) = a - c.aLo.val at h
    linear_combination h

/-- The supplied projected cap proves every checked pure row at the physical
cutoff, including an empty window below zero. -/
theorem pureRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (arity : ℕ) (rate : NQ)
    (hcap : ∀ t : ℝ, 0 ≤ t → (arity : ℝ) * t ≤ 1 + a → windowMass P a t ≤ (rate.val : ℝ) * a)
    {c : Cell} (hs : s ≤ (sampling c).val)
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : pureRowOK arity rate c r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (s - (k : ℝ) * a) ≤
      cost (c.position a) r := by
  let m (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  have hθ := Cell.position_mem hlo hhi
  have hrate : (0 : ℝ) ≤ rate.val := by exact_mod_cast NQ.val_nonneg rate
  unfold pureRowOK at hr
  split at hr
  · rename_i i hpos hneg
    simp only [Bool.and_eq_true] at hr
    obtain ⟨⟨hbudget, hc₀⟩, hc₁⟩ := hr
    have hbud := cast_le hbudget
    norm_num [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, Rat.cast_natCast,
      Nat.cast_mul, Nat.cast_add, Rat.cast_mul, Rat.cast_add] at hbud
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (arity : ℝ) * i + 1 by positivity)
    have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) arity)
    have hbudget' : (arity : ℝ) * (s - (i : ℝ) * a) ≤ 1 + a := by nlinarith only [hbud, hs', hmul]
    have hmass : m i ≤ (rate.val : ℝ) * a := by
      rcases le_total 0 (s - (i : ℝ) * a) with h | h
      · exact hcap _ h hbudget'
      · unfold m windowMass
        rw [Shared.profile_of_nonpos hP.toIsProfile h,
          Shared.profile_of_nonpos hP.toIsProfile ((sub_le_self _ ha).trans h), sub_self]
        positivity
    have hend {e f : NQ} (he : NQ.le (NQ.mul rate e) f = true) :
        (rate.val : ℝ) * e.val ≤ f.val := by
      simpa [NQ.val_mul, Rat.cast_mul] using cast_le he
    have hinter := position_interpolation hlo hhi
    have hcost : (rate.val : ℝ) * a ≤ cost (c.position a) r := by
      calc
        _ = (1 - c.position a) * ((rate.val : ℝ) * c.aLo.val) +
            c.position a * ((rate.val : ℝ) * c.aHi.val) := by
          linear_combination -(rate.val : ℝ) * hinter
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hend hc₀) (sub_nonneg.mpr hθ.2))
          (mul_le_mul_of_nonneg_left (hend hc₁) hθ.1)
    change ∑ k ∈ Finset.range c.bins, coeff r k * m k ≤ _
    have hsum : (∑ k ∈ Finset.range c.bins, coeff r k * m k) =
        if i < c.bins then m i else 0 := by
      simp_rw [show ∀ k : ℕ, coeff r k * m k = if k = i then m i else 0 by
        intro k
        by_cases h : k = i
        · subst k
          simp [coeff, hpos, hneg]
        · simp [coeff, hpos, hneg, h, Ne.symm h]]
      simp [Finset.sum_ite_eq', Finset.mem_range]
    rw [hsum]
    split
    · exact hmass.trans hcost
    · exact (mul_nonneg hrate ha).trans hcost
  · contradiction

/-- The eighth-power cap supplies all checked pure-eight rows. -/
theorem pureEightRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hcap : ∀ t : ℝ, 0 ≤ t → 8 * t ≤ 1 + a → windowMass P a t ≤ 31 / 200 * a)
    {c : Cell} (hs : s ≤ (sampling c).val)
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : pureEightRowOK c r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (s - (k : ℝ) * a) ≤
      cost (c.position a) r :=
  pureRow_sound hP ha 8 (NQ.ofFrac 31 200) (by simpa [NQ.val_ofFrac] using hcap) hs hlo hhi hr

end Erdos361.Row20.Joint
