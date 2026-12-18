module

public import Erdos361.Exact.SevenRampRegions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Affine cover for the order-seven ramp

Compare the scale `a` with successive fractions of the critical mass
`m`. The width tests suffice below `4m/5`. Above it, the two gaps
between strict tests are single points.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {s a : ℝ}

/-- The four affine inequalities correspond to the four terms in
the minimum defining the endpoint. -/
private theorem ramp_width_of {k : ℕ} (h₁ : k * a < 4 * rampMass s)
    (h₂ : 16 * rampMass s + 2 < (9 * (k : ℝ) + 12) * a)
    (h₃ : 16 * rampMass s - 1 < 3 * ((k : ℝ) - 1) * a)
    (h₄ : 2 * rampMass s + 1 < 3 * ((k : ℝ) + 1) * a) : RampWidth s a k := by
  rw [RampWidth, ← lt_sub_iff_add_lt', sub_lt_comm, rampEnd,
    lt_min_iff, lt_min_iff, lt_min_iff]
  unfold rampMass at *
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Take the largest of five, six or seven windows for which the
total width is strictly less than `4m`. -/
private theorem ramp_small_cover (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (ha : 1 / 16 ≤ a) (hb : 5 * a < 4 * rampMass s) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 7 ∧ RampWidth s a k := by
  rcases lt_or_ge (7 * a) (4 * rampMass s) with h | h
  · refine ⟨7, by decide, by decide, ?_⟩
    apply ramp_width_of <;> unfold rampMass at * <;> push_cast <;> linarith
  rcases lt_or_ge (6 * a) (4 * rampMass s) with h' | h'
  · refine ⟨6, by decide, by decide, ?_⟩
    apply ramp_width_of <;> unfold rampMass at * <;> push_cast <;> linarith
  refine ⟨5, by decide, by decide, ?_⟩
  apply ramp_width_of <;> unfold rampMass at * <;> push_cast <;> linarith

/-- Four windows can fall short only when the budget constraint
on the endpoint is active. Then use three reflected windows or
the mixed triple. -/
private theorem ramp_four_cover (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (ha : 4 * rampMass s ≤ 5 * a) (hb : a < rampMass s) :
    RampWidth s a 4 ∨ RampReflection s a 3 ∨ RampCentral s a ∨
      (s = 19 / 44 ∧ a = 1 / 11) := by
  rcases lt_or_ge (16 * rampMass s - 1) (9 * a) with h | h
  · left
    apply ramp_width_of <;> unfold rampMass at * <;> push_cast <;> linarith
  right
  rcases lt_or_ge 1 (6 * rampMass s + 3 * a) with h' | h'
  · right
    left
    unfold RampCentral
    dsimp only
    unfold rampMass at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [← lt_sub_iff_add_lt', max_lt_iff]
    constructor <;> rw [lt_sub_comm, ← lt_sub_iff_add_lt', max_lt_iff] <;>
      constructor <;> linarith
  rcases lt_or_ge (19 / 44) s with hs | hs
  · left
    rw [RampReflection, ← lt_sub_iff_add_lt', max_lt_iff]
    unfold rampMass at *
    push_cast
    refine ⟨by linarith, ?_⟩
    rw [sub_lt_comm, rampEnd, lt_min_iff, lt_min_iff, lt_min_iff]
    push_cast
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  right
  right
  unfold rampMass at ha h
  exact ⟨by linarith, by linarith⟩

/-- The triple test follows from two affine upper bounds on the scale. -/
private theorem ramp_triple_cover (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (ha : rampMass s ≤ a) (hb : 3 * a < 4 * rampMass s)
    (h₁ : 963 * a < 952 * rampMass s + 11) (h₂ : 531 * a < 280 * rampMass s + 35) :
    RampTriple s a := by
  unfold RampTriple
  dsimp only
  unfold rampMass at *
  refine ⟨ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rcases max_cases 0 (4 * s - 1 - 6 * a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num),
      ← lt_div_iff₀' (by norm_num), max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num),
      ← lt_div_iff₀' (by norm_num), max_lt_iff]
    refine ⟨by linarith, ?_⟩
    rcases max_cases 0 (4 * s - 1 - 6 * a) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- At and above the ramp mass, first try three windows and the
two triples. The reflected pair and donor bounds meet at one point. -/
private theorem ramp_three_cover (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (ha : rampMass s ≤ a) (hb : 3 * a < 4 * rampMass s) (hc : a < 1 / 7) :
    RampWidth s a 3 ∨ RampTriple s a ∨ RampReflection s a 2 ∨ RampDonor s a ∨
      (s = 27 / 64 ∧ a = 1 / 8) := by
  rcases lt_or_ge (16 * rampMass s - 1) (6 * a) with h | h
  · left
    apply ramp_width_of <;> unfold rampMass at * <;> push_cast <;> linarith
  right
  by_cases ht : 963 * a < 952 * rampMass s + 11 ∧ 531 * a < 280 * rampMass s + 35
  · exact Or.inl (ramp_triple_cover hl hu ha hb ht.1 ht.2)
  right
  rw [not_and_or, not_lt, not_lt] at ht
  rcases lt_or_ge (8 * rampMass s + 9 * a) 2 with h' | h'
  · left
    rw [RampReflection, ← lt_sub_iff_add_lt', max_lt_iff]
    unfold rampMass at *
    push_cast
    refine ⟨by linarith, ?_⟩
    rw [sub_lt_comm, rampEnd, lt_min_iff, lt_min_iff, lt_min_iff]
    push_cast
    rcases ht with h₁ | h₂ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  right
  rcases lt_or_ge (27 / 64) s with hs | hs
  · left
    unfold RampDonor
    dsimp only
    unfold rampMass at *
    refine ⟨by linarith, hc.le, by linarith, by linarith, ?_⟩
    rcases ht with h₁ | h₂ <;> linarith
  right
  unfold rampMass at h h'
  exact ⟨by linarith, by linarith⟩

/-- At the threshold `3m/2` use the reflection bound on the overlap.
Above it the width of the overlap suffices. -/
private theorem ramp_high_cover (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (ha : 3 * rampMass s / 2 ≤ a) :
    RampEarly s a ∨ RampLate s a ∨ RampHigh s a := by
  rcases le_or_gt s (5 / 12) with hs | hs
  · unfold rampMass at ha
    exact Or.inl ⟨by linarith, hs⟩
  right
  rcases lt_or_ge s (27 / 64) with ht | ht
  · unfold rampMass at ha
    exact Or.inl ⟨by linarith, hs.le, ht⟩
  right
  refine ⟨ha, ?_⟩
  unfold rampMass at *
  rcases ha.eq_or_lt with h | h
  · apply lt_of_le_of_lt (add_le_add le_rfl (min_le_right _ _))
    rw [← lt_sub_iff_add_lt, max_lt_iff]
    constructor <;> rw [lt_sub_comm, div_lt_iff₀ (by norm_num), max_lt_iff] <;>
      constructor <;> linarith
  apply lt_of_le_of_lt (add_le_add le_rfl (min_le_left _ _))
  rw [← lt_sub_iff_add_lt, max_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- For each scale above the small-minimum range, either a strict
profile test applies or both parameters are determined. -/
theorem seven_ramp_cover (hl : 2 / 5 < s) (hu : s < 11 / 24) (ha : 1 / 16 ≤ a) :
    (∃ k : ℕ, 3 ≤ k ∧ k ≤ 7 ∧ RampWidth s a k) ∨
    (∃ k : ℕ, 2 ≤ k ∧ k ≤ 3 ∧ RampReflection s a k) ∨
    RampCentral s a ∨ RampDonor s a ∨ RampDouble s a ∨ RampEarly s a ∨
    RampLate s a ∨ RampHigh s a ∨ RampTriple s a ∨
    (s = 19 / 44 ∧ a = 1 / 11) ∨ (s = 27 / 64 ∧ a = 1 / 8) := by
  by_contra h
  simp only [not_or] at h
  obtain ⟨hw, hr, hc, hd, hb, he, ht, hh, hg, h₁, h₂⟩ := h
  rcases lt_or_ge (5 * a) (4 * rampMass s) with h | h
  · exact hw (ramp_small_cover hl hu ha h)
  rcases lt_or_ge a (rampMass s) with h' | h'
  · rcases ramp_four_cover hl hu h h' with hf | hf | hf | hf
    · exact hw ⟨4, by decide, by decide, hf⟩
    · exact hr ⟨3, by decide, by decide, hf⟩
    · exact hc hf
    · exact h₁ hf
  rcases le_or_gt (3 * rampMass s / 2) a with h₃ | h₃
  · rcases ramp_high_cover hl hu h₃ with hf | hf | hf
    · exact he hf
    · exact ht hf
    · exact hh hf
  rcases le_or_gt (1 / 7) a with h₄ | h₄
  · exact hb ⟨h₄, h₃⟩
  rcases lt_or_ge (3 * a) (4 * rampMass s) with h₅ | h₅
  · rcases ramp_three_cover hl hu h' h₅ h₄ with hf | hf | hf | hf | hf
    · exact hw ⟨3, by decide, by decide, hf⟩
    · exact hg hf
    · exact hr ⟨2, by decide, by decide, hf⟩
    · exact hd hf
    · exact h₂ hf
  unfold rampMass at h₅
  rcases le_or_gt s (5 / 12) with hs | hs
  · exact he ⟨by linarith, hs⟩
  exact ht ⟨by linarith, hs.le, by linarith⟩

end Erdos361.Reciprocal
