module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed-cutoff reverse bound for short minimum scales -/

@[expose] public section

open Filter

namespace Erdos361.Row20

open Shared

/-- The ordinary `4 / 11` tripled-pair bound used through the whole short-minimum
range, under excess at the geometric join. -/
def ShortTripledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    shortStart ≤ a → a ≤ middleStart → benchmark < P anchor →
    ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11

private theorem shortReverseCharge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) {k : ℕ} (hk : 0 < k)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ right) (hbudget : 3 * (2 * t - ((k : ℝ) - 1) * a) ≤ 1 + a)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11) :
    P t - P (t - (k : ℝ) * a) ≤ (2 * (k : ℝ) / 11) * a := by
  let f (i : ℕ) := windowMass P a (t - (i : ℝ) * a)
  have ht3 : 3 * t ≤ 1 := by norm_num [right] at ht₁; linarith
  have gate (u v : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hv : 0 ≤ v) (hvt : v ≤ t)
      (hb : (3 : ℝ) * (u + v) ≤ 1 + a) :
      windowMass P a u + windowMass P a v ≤ (4 / 11) * a := by
    have h := htripled u v hu (hut.trans ht₁) hv (hvt.trans ht₁) hb
    linarith
  have pairBound (i j : ℕ) (hij : i ≤ j)
      (hb : 3 * ((t - (i : ℝ) * a) + (t - (j : ℝ) * a)) ≤ 1 + a) :
      f i + f j ≤ (4 / 11) * a := by
    have hh := T6.shiftedPairGap hP ha (h := 3) (by decide) hij ht₀ ht3 gate
    have hz : (t - (i : ℝ) * a) + (t - (j : ℝ) * a) - (1 + a) / ((3 : ℕ) : ℝ) ≤ 0 := by linarith
    rw [max_eq_left hz, zero_div, add_zero] at hh
    exact hh
  have hpair (i : ℕ) (hi : i ∈ Finset.range k) : f i + f (k - 1 - i) ≤ (4 / 11) * a := by
    have hi' := Finset.mem_range.mp hi
    have hcast : ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 - i := by
      rw [Nat.cast_sub (show i ≤ k - 1 by omega), Nat.cast_sub hk, Nat.cast_one]
    have hb : 3 * ((t - (i : ℝ) * a) + (t - ((k - 1 - i : ℕ) : ℝ) * a)) ≤ 1 + a := by
      rw [hcast]
      linarith
    rcases le_total i (k - 1 - i) with h | h
    · exact pairBound i (k - 1 - i) h hb
    · rw [add_comm]
      exact pairBound (k - 1 - i) i h (by linarith)
  have hs := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have htelescope : (∑ i ∈ Finset.range k, f i) = P t - P (t - (k : ℝ) * a) :=
    sum_windowMass_range P a t k
  rw [htelescope] at hs
  linarith

/-- A single rule combines site trim, the ordinary tripled-pair charge,
and a zero residual below the least scale. -/
theorem shortSiteRule {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s goal : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hs₀ : 0 ≤ s) (hs₁ : s ≤ right)
    {k : ℕ} (hk : 0 < k) (hbudget : 66 * (s - 1 / 6 - goal) ≤ (21 * (k : ℝ) - 22) * a)
    (hpacking : 11 * (s - goal) ≤ (9 * (k : ℝ) + 11) * a)
    (hupper : (2 * (k : ℝ) / 11) * a ≤ goal)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11) : P s ≤ goal := by
  let reduced := s - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6
  let packing := s - ((k : ℝ) + 1) * a
  let d := max 0 (max reduced packing)
  let t := s - d
  have hd₀ : 0 ≤ d := le_max_left _ _
  have hdB : reduced ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hdP : packing ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdS : d ≤ s := max_le hs₀ (max_le (by
    dsimp [reduced]
    linarith [mul_nonneg (show 0 ≤ 3 * (k : ℝ) - 2 by linarith) ha.le])
    (by dsimp [packing]; linarith [mul_nonneg (show 0 ≤ (k : ℝ) + 1 by linarith) ha.le]))
  have ht₀ : 0 ≤ t := sub_nonneg.mpr hdS
  have htS : t ≤ s := sub_le_self s hd₀
  have htB : 3 * (2 * t - ((k : ℝ) - 1) * a) ≤ 1 + a := by
    dsimp [t, reduced] at hdB ⊢
    linarith
  have hres : t - (k : ℝ) * a ≤ a := by
    dsimp [t, packing] at hdP ⊢
    linarith
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hres
  have hwin := shortReverseCharge hP ha hk ht₀ (htS.trans hs₁) htB htripled
  rw [hzero, sub_zero] at hwin
  have hstrip := profile_sub_le hP.toIsProfile htS
  have hcharge : d ≤ goal - (2 * (k : ℝ) / 11) * a := by
    apply max_le (by linarith)
    apply max_le
    · dsimp [reduced]
      linarith [hbudget]
    · dsimp [packing]
      linarith [hpacking]
  dsimp [t] at hstrip
  linarith

/-- The site rule specialized to the unit-slope cap through both fixed endpoints. -/
theorem shortFixedRule {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hs₀ : 0 ≤ s) (hs₁ : s ≤ right)
    {k : ℕ} (hk : 0 < k) (hbudget : 26 / 5 ≤ (21 * (k : ℝ) - 22) * a)
    (hpacking : 27 / 10 ≤ (9 * (k : ℝ) + 11) * a)
    (hupper : (2 * (k : ℝ) / 11) * a ≤ s - 27 / 110)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11) : P s ≤ s - 27 / 110 :=
  shortSiteRule hP ha hs₀ hs₁ hk (by linarith) (by linarith) hupper htripled

/-- Eleven ordinary reversed windows suffice at the join throughout the later fixed
short strip and its overlap with the endpoint-only intervals. -/
theorem shortFixedEleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hlo : 26 / 1045 ≤ a) (hhi : a ≤ 3 / 112)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ right → 0 ≤ v → v ≤ right → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 * a / 11) : P anchor ≤ benchmark := by
  have h := shortFixedRule hP (by linarith) (by norm_num [anchor] : 0 ≤ anchor)
    (by norm_num [anchor, right] : anchor ≤ right) (k := 11) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num [anchor]; linarith) htripled
  simpa [show anchor - 27 / 110 = benchmark by norm_num [anchor, benchmark]] using h

/-- At three tenths, adjacent choices of the number of windows overlap throughout
the short range using the ordinary tripled gate and site counting. -/
theorem shortEndpoint_of_tripled (hgate : ShortTripledGate) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : shortStart ≤ a) (ha₁ : a ≤ middleStart) (hex : benchmark < P anchor) : P right ≤ ramp right := by
  have ha : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha₀
  let k := ⌊3 / (10 * a)⌋₊
  have hden : 0 < 10 * a := by linarith
  have hk : 11 ≤ k := by
    apply Nat.le_floor
    apply (le_div_iff₀ hden).mpr
    norm_num [middleStart] at ha₁ ⊢
    linarith
  have hk' : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hka : (k : ℝ) * a ≤ 3 / 10 := by
    have h := (le_div_iff₀ hden).mp (Nat.floor_le (by positivity : 0 ≤ 3 / (10 * a)))
    change (k : ℝ) * (10 * a) ≤ 3 at h
    linarith
  have hnext : 3 / 10 < ((k : ℝ) + 1) * a := by
    have h := (div_lt_iff₀ hden).mp (Nat.lt_floor_add_one (3 / (10 * a)))
    change 3 < ((k : ℝ) + 1) * (10 * a) at h
    linarith
  have hbudget : 26 / 5 ≤ (21 * (k : ℝ) - 22) * a := by
    have h := mul_le_mul_of_nonneg_right (show 52 / 3 * ((k : ℝ) + 1) ≤ 21 * (k : ℝ) - 22 by linarith) ha.le
    nlinarith only [h, hnext]
  have hpacking : 27 / 10 ≤ (9 * (k : ℝ) + 11) * a := by
    nlinarith only [hnext, ha]
  have h := shortFixedRule hP ha (by norm_num [right] : 0 ≤ right) le_rfl
    (by omega : 0 < k) hbudget hpacking (by norm_num [right]; linarith)
    (hgate U S P a hP hS ha₀ ha₁ hex)
  simpa [show right - 27 / 110 = ramp right by norm_num [right, ramp]] using h

end Erdos361.Row20
