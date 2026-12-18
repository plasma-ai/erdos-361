module

public import Erdos361.Exact.ElevenExtendRetained
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Power estimates in the presence of a full terminal interval -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The rank of the projected power leaves at least one fiber
more than half full when the row exceeds the power rate. -/
private theorem eleven_extend_fiber {S : AddSubmonoid ℕ} {y e T h : ℕ}
    {B : Finset (ZMod e)} (hy : 0 < y) (hyS : y ∈ S) (hey : e ∣ y)
    (hB : (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e) = B)
    (hrank : h * B.card ≤ 2 * e) (hsize : y < h * (rowResidues S y T).card) :
    ∃ c : ZMod e, y / e < 2 * (windowFiber S y e T c).card := by
  by_contra! hf
  have hsum : 2 * (rowResidues S y T).card ≤ B.card * (y / e) := by
    rw [← Shared.sum_card_windowFiber hyS hy hey, hB, Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := B) fun c _ => hf c
  have hbound := Nat.mul_le_mul_left h hsum
  rw [← Nat.mul_assoc h B.card] at hbound
  have hbound := hbound.trans (Nat.mul_le_mul_right _ hrank)
  rw [Nat.mul_left_comm, Nat.mul_assoc 2 e, Nat.mul_div_cancel' hey] at hbound
  omega

/-- A violation gives a quotient of order at least eight. Up to
arity nine its projected rank is small enough to force a doubled
label tail, contrary to the full terminal interval. -/
theorem eleven_extend_power {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hl : 0 ≤ t) (ht : t < s) (hu : s ≤ 1 / 3) (htail : P s - P t = s - t)
    {y : ℕ → ℕ} {Y u : ℝ} {h : ℕ} (hy : IsActualPeriod U S y Y)
    (hh : 2 ≤ h) (hh' : h ≤ 9) (hu₀ : 0 ≤ u) (hu₁ : 2 * u - Y ≤ 2 / 3)
    (hb : h * u ≤ 1 + Y) : windowMass P Y u ≤ Y / h := by
  by_contra! hex
  have hh₀ : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  obtain ⟨e, T, _, _, B, he, hne, _, hrank, _, _, _, _, _, _, hT, hR, hfix⟩ :=
    Row3.exists_powerIndexOn hP hy h420 (by decide) (by omega : 1 ≤ h)
      (β := 1 / h) (by rw [mul_one_div_cancel hh₀.ne']) hu₀ hb (by rwa [one_div, inv_mul_eq_div])
  have he8 : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hne (by decide)
  have : NeZero e := ⟨he.ne'⟩
  have hgt : Y < (h : ℝ) * windowMass P Y u := by
    rw [div_lt_iff₀ hh₀, mul_comm] at hex
    exact hex
  have hfiber : ∀ᶠ n : ℕ in U, ∃ c : ZMod e,
      y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card := by
    filter_upwards [hfix, hy.tendsto.eventually_lt (hR.const_mul (h : ℝ)) hgt]
      with n ⟨_, hyn, hynS, hey, hB, _⟩ hsize
    apply eleven_extend_fiber hyn hynS hey hB (h := h) (by omega)
    rw [← mul_div_assoc] at hsize
    by_contra! hle
    exact hsize.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n))
  obtain ⟨c, hc⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hfiber
  have hfull := Anchors.labelTail_of_halfFull_windowFibers (S := S) (α := c) (β := c)
    hP.le_atTop (hfix.mono fun _ hn => ⟨hn.2.1, hn.2.2.1⟩) he hy.tendsto hT hT (by
      filter_upwards [hfix, hc] with n hn hn'
      exact ⟨hn.2.2.2.1, by rwa [← two_mul]⟩)
  apply eleven_extend_no_tail (b := c + c) hP hl ht hu htail
  intro ε hε
  simpa only [add_sub_cancel] using hfull (2 / 3 + ε - (u + u - Y)) (by linarith)

end Erdos361.Reciprocal
