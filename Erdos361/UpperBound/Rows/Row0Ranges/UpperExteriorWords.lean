module

public import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorParity
public import Erdos361.UpperBound.Rows.Row25.HighDonors
public import Erdos361.UpperBound.Rows.Row0Ranges.FixedMiddleUpper
import Erdos361.UpperBound.Rows.Row0Ranges.TopCaps
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorG38
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Mixed words containing the short prefix donor -/

@[expose] public section

open Filter

namespace Erdos361.Row0Ranges

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Allocate donor copies in each of the two kinds of slot of a strictly budgeted word. -/
theorem exterior_donor_word (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (ha : 0 < a) {t w : ℝ} {d k : ℕ} {r : ZMod d} (D : Row25.HighDonor U S P a t w d k r)
    (ht : 0 ≤ t) (hp : 0 < P t) (hd : d ∣ 4620) {v u : ℝ} {h j b c : ℕ}
    (hv : (b : ℝ) * t ≤ v) (hu : (c : ℝ) * t ≤ u) (hh : 2 ≤ h + j)
    (hfit : (h : ℝ) * v + (j : ℝ) * u < 1 + a) (hcopy : 2 * k + 1 ≤ h * b + j * c) :
    (h : ℝ) * windowMass P a v + (j : ℝ) * windowMass P a u ≤ a := by
  let heights : Fin (h + j) → ℝ := Fin.append (fun _ => v) (fun _ => u)
  let copies : Fin (h + j) → ℕ := Fin.append (fun _ => b) (fun _ => c)
  have halloc (i : Fin (h + j)) : (copies i : ℝ) * t ≤ heights i := by
    refine Fin.addCases (motive := fun i => (copies i : ℝ) * t ≤ heights i)
      (fun _ => ?_) (fun _ => ?_) i
    · simpa [copies, heights] using hv
    · simpa [copies, heights] using hu
  have hle := Row25.HighDonor.word_le hP
    (hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn) ha D ht hp hd hh
    (fun i => (mul_nonneg (Nat.cast_nonneg (copies i)) ht).trans (halloc i))
    (by simpa [heights, Fin.sum_univ_add, nsmul_eq_mul] using hfit) copies halloc
    (by simpa [copies, Fin.sum_univ_add, nsmul_eq_mul] using hcopy)
  simpa [heights, Fin.sum_univ_add, nsmul_eq_mul] using hle

/-- A full slot accommodates two copies of the bottom donor. Every other slot through
that donor accommodates one. Seven allocated copies suffice for every parameter up to three. -/
private theorem fixedMiddle_donor_pair (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hlo : 1 / 16 ≤ a) (hhi : a ≤ 19 / 240)
    {d k : ℕ} {r : ZMod d} {w : ℝ} (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w d k r)
    (hp : 0 < P (7 / 30 - 2 * a)) (hd : d ∣ 4620) (hk : k ≤ 3) (i j h q : ℕ)
    (hi : i ≤ 2) (hj : j ≤ 2) (hslots : 2 ≤ h + q)
    (hcount : 7 ≤ h * (if i = 0 then 2 else 1) + q * (if j = 0 then 2 else 1))
    (hbudget : (h : ℝ) * (7 / 30 - (i : ℝ) * a) + q * (7 / 30 - (j : ℝ) * a) < 1 + a) :
    (h : ℝ) * windowMass P a (7 / 30 - (i : ℝ) * a) +
      q * windowMass P a (7 / 30 - (j : ℝ) * a) ≤ a := by
  have halloc (v : ℕ) (hv : v ≤ 2) :
      ((if v = 0 then 2 else 1 : ℕ) : ℝ) * (7 / 30 - 2 * a) ≤ 7 / 30 - (v : ℝ) * a := by
    interval_cases v <;> norm_num <;> linarith
  exact exterior_donor_word hP hdiv (by linarith) D (by linarith) hp hd
    (halloc i hi) (halloc j hj) hslots hbudget (by omega)

/-- The words needed on both sides of the equality cell have strict budgets above 19/270. -/
theorem fixedMiddle_three_words (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 19 / 270 < a) (hhi : a ≤ 19 / 240) {d k : ℕ} {r : ZMod d} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w d k r)
    (hp : 0 < P (7 / 30 - 2 * a)) (hd : d ∣ 4620) (hk : k ≤ 3) :
    windowMass P a (7 / 30) + 5 * windowMass P a (7 / 30 - a) ≤ a ∧
    3 * windowMass P a (7 / 30) + 2 * windowMass P a (7 / 30 - a) ≤ a ∧
    3 * windowMass P a (7 / 30) + 4 * windowMass P a (7 / 30 - 2 * a) ≤ a := by
  have word := fixedMiddle_donor_pair hP hdiv (by linarith) hhi D hp hd hk
  refine ⟨?_, ?_, ?_⟩
  · simpa using word 0 1 1 5 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
  · simpa using word 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
  · simpa using word 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)

/-- Three budgets suffice on each of the two lower cells and on the approach to the tie. -/
theorem fixedMiddle_smallParameter_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 1 / 16 ≤ a) (hhi : a ≤ 13 / 180) {d k : ℕ} {r : ZMod d} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w d k r)
    (hp : 0 < P (7 / 30 - 2 * a)) (hd : d ∣ 4620) (hk : k ≤ 3) : P (7 / 30) ≤ 1 / 30 := by
  have word := fixedMiddle_donor_pair hP hdiv hlo (by linarith) D hp hd hk
  have hsum := windowTelescoping hP (7 / 30) 3 (by norm_num; linarith)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num at hsum
  rcases le_or_gt a (49 / 720) with h₀ | h₀
  · have h₁ := word 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
    have h₂ := word 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
    have h₃ := word 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
    norm_num at h₁ h₂ h₃
    linarith only [hsum, h₁, h₂, h₃, h₀]
  rcases le_or_gt a (11 / 156) with hmid | hmid
  · have h₁ := word 0 1 1 5 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
    have h₂ := word 0 2 2 6 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
    have h₃ := word 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by norm_num; linarith)
    norm_num at h₁ h₂ h₃
    linarith only [hsum, h₁, h₂, h₃, hmid]
  · obtain ⟨h₁, h₂, h₃⟩ := fixedMiddle_three_words hP hdiv (by linarith) (by linarith) D hp hd hk
    linarith only [hsum, h₁, h₂, h₃, hhi]

/-- The short prefix of a donor of step two lies in one parity class. -/
theorem fixedMiddle_stepTwo_vacancy (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 13 / 180 ≤ a) (hhi : a ≤ 19 / 240) {k : ℕ} {r : ZMod 2} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w 2 k r) :
    windowMass P a (7 / 30 - 2 * a) ≤ (1 / 12 - a) / 2 := by
  apply fixedMiddle_class_vacancy hP hdiv hlo hhi (r := r)
  filter_upwards [D.prefix_class] with n hn z hz₀ hzE hzS
  exact hn z (mem_prefixMembers.mpr ⟨⟨hz₀, hzE⟩, hzS⟩)

/-- Step two with parameter at most three closes on both sides of the zero-margin cell. -/
theorem fixedMiddle_stepTwo_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 1 / 16 ≤ a) (hhi : a ≤ 19 / 240) {k : ℕ} {r : ZMod 2} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w 2 k r)
    (hp : 0 < P (7 / 30 - 2 * a)) (hk : k ≤ 3) : P (7 / 30) ≤ 1 / 30 := by
  rcases le_or_gt a (13 / 180) with ha | ha
  · exact fixedMiddle_smallParameter_le hP hdiv hlo ha D hp (by decide) hk
  · obtain ⟨h₁, h₂, h₃⟩ := fixedMiddle_three_words hP hdiv (by linarith) hhi D hp (by decide) hk
    exact fixedMiddle_parity_le hP (by linarith) h₁ h₂ h₃ (fixedMiddle_stepTwo_vacancy hP hdiv ha.le hhi D)

/-- Above the crossover a donor with product at least three pays for the bottom mass
by packing. The first two words pay for both upper windows. -/
theorem fixedMiddle_packed_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 13 / 180 ≤ a) (hhi : a ≤ 19 / 240) {d k : ℕ} {r : ZMod d} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w d k r)
    (hp : 0 < P (7 / 30 - 2 * a)) (hd : d ∣ 4620) (hk : k ≤ 3) (hdk : 3 ≤ d * k) :
    P (7 / 30) ≤ 1 / 30 := by
  obtain ⟨h₁, h₂, _⟩ := fixedMiddle_three_words hP hdiv (by linarith) hhi D hp hd hk
  have hcost : (3 : ℝ) * P (7 / 30 - 2 * a) ≤ w :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hdk : (3 : ℝ) ≤ (d : ℝ) * k) hp.le).trans D.packing
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      P (7 / 30 - 2 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring]
    ring
  linarith only [hsum, h₁, h₂, hcost, D.span_le, hlo]

/-- For a unit donor of parameter one or two, consecutive Lev intervals at the actual
target bound its mass even above the crossover. -/
theorem fixedMiddle_unitSmall_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 13 / 180 ≤ a) (hhi : a ≤ 36 / 463) {k : ℕ} {r : ZMod 1} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w 1 k r)
    (hp : 0 < P (7 / 30 - 2 * a)) (hk : k ≤ 2) : P (7 / 30) ≤ 1 / 30 := by
  have hpack := D.packing
  have hwidth := D.span_upper
  have hhost := D.span_le
  have hk₀ := D.parameter_pos
  have hlast : 1 / ((1 : ℕ) : ℝ) ≤ Row25.high_levLower a w (P (7 / 30 - 2 * a)) 1 k
      (2 * k + 16 * 1) := by
    interval_cases k <;> norm_num [Row25.high_levLower] at hpack ⊢ <;> linarith
  obtain ⟨j, hj, hL, hprev⟩ := D.consecutive hP
    (hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn) (q := 1)
    (first := 2 * k) (step := 1) (last := 16) (by decide) (by decide) le_rfl
    (fun _ => Or.inl (one_dvd _)) hlast
  have hcap : 5 * a / 13 + P (7 / 30 - 2 * a) ≤ 1 / 30 := by
    cases j with
    | zero =>
      interval_cases k <;> norm_num [Row25.high_levLower] at hL hpack hwidth <;>
        linarith only [hL, hpack, hwidth, hhost, hlo, hhi, hp.le]
    | succ i =>
      have hi : i ≤ 15 := by omega
      have hR := hprev i rfl
      interval_cases k <;> interval_cases i <;>
        norm_num [Row25.high_levLower, Row25.high_levUpper] at hL hR hpack hwidth <;>
        linarith only [hL, hR, hpack, hwidth, hhost, hlo, hhi, hp.le]
  obtain ⟨h₁, h₂, _⟩ := fixedMiddle_three_words hP hdiv (by linarith) (by linarith) D hp
    (by decide) (by omega)
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      P (7 / 30 - 2 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring]
    ring
  linarith only [h₁, h₂, hcap, hsum]

/-- Packing alone suffices for the parameter-seven unit donor. The intact mixed word
also pays for one quarter of the bottom prefix on the lower scales. -/
theorem fixedMiddle_seven_le (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hlo : 1 / 16 ≤ a)
    (hhi : a ≤ 36 / 463) {r : ZMod 1} {w : ℝ}
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w 1 7 r) : P (7 / 30) ≤ 1 / 30 := by
  by_contra! hex
  have hdiv := hS.mono fun _ hn => hn.1
  have hpack := D.packing.trans D.span_le
  norm_num at hpack
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      P (7 / 30 - 2 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring]
    ring
  rcases le_or_gt a (1 / 15) with ha | ha
  · have hmid := fixedMiddle_middle_cap hP hdiv hex hlo hhi (l := 1 / 16) (c := 146 / 135)
      (by norm_num) (by norm_num; linarith) (by decide +kernel)
    have hmix := g38_strict_mixed hP hdiv hex (by linarith) (by linarith)
      (t := 7 / 30 - 2 * a) (by linarith) (by linarith) (by linarith)
    have hp : windowMass P a (7 / 30 - 2 * a) = P (7 / 30 - 2 * a) := by
      rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
        (7 / 30 - 2 * a - a) (by linarith), sub_zero]
    rw [hp] at hmix
    norm_num at hmid
    linarith
  · have hmid := fixedMiddle_middle_cap hP hdiv hex hlo hhi (l := 1 / 15) (c := 16 / 15)
      (by norm_num) (by norm_num; linarith) (by decide +kernel)
    have htop := topCap_quarter hP hS (by linarith) (by linarith) hex
    norm_num at hmid
    linarith

/-- Only positive donors of difference step one still need a FixedMiddle comparison. -/
structure FixedMiddleRemainder : Prop where
  unit : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a w : ℝ}
    {k : ℕ} {r : ZMod 1}, StandingProfile U S P a →
    (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) → 1 / 16 ≤ a → a ≤ 36 / 463 →
    0 < P (7 / 30 - 2 * a) → k ≤ 7 →
    Row25.HighDonor U S P a (7 / 30 - 2 * a) w 1 k r →
    4 ≤ k → k ≤ 6 → P (7 / 30) ≤ 1 / 30

/-- Split the actual short prefix once, preserving its donor type for every window row. -/
theorem fixedMiddle_of_remainder (R : FixedMiddleRemainder) : Range (1 / 16) (19 / 240) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hlo hhi hex
  apply hex.not_ge
  rcases le_or_gt a (36 / 463) with hupper | hupper
  swap
  · exact fixedMiddle_upper_scaled.profile_le hP hS hupper.le hhi
  have hdiv := hS.mono fun _ hn => hn.1
  have ht : a ≤ 7 / 30 - 2 * a := by linarith
  rcases Row25.high_donor hP (by linarith) ht (W := max 0 (7 / 30 - 3 * a))
      (le_max_of_le_right (by linarith)) with hsmall | ⟨w, d, k, r, hp, hdk, D⟩
  · exact fixedMiddle_small_le hP hS hlo hupper hsmall
  have hd₀ := D.step_pos
  have hk₀ := D.parameter_pos
  by_cases hk : k ≤ 3
  swap
  · have hd₁ : d = 1 := by
      by_contra! hn
      have hprod := Nat.mul_le_mul (show 2 ≤ d by omega) (show 4 ≤ k by omega)
      omega
    subst d
    have hk₇ : k ≤ 7 := by simpa using hdk
    rcases lt_or_eq_of_le hk₇ with hsmall | rfl
    · exact R.unit hP hS hlo hupper hp hk₇ D (by omega) (by omega)
    · exact fixedMiddle_seven_le hP hS hlo hupper D
  have hd₇ := (Nat.le_mul_of_pos_right d hk₀).trans hdk
  have hd : d ∣ 4620 := by interval_cases d <;> decide
  rcases le_or_gt a (13 / 180) with ha | ha
  · exact fixedMiddle_smallParameter_le hP hdiv hlo ha D hp hd hk
  by_cases hpack : 3 ≤ d * k
  · exact fixedMiddle_packed_le hP hdiv ha.le hhi D hp hd hk hpack
  by_cases hd₂ : d = 2
  · subst d
    exact fixedMiddle_stepTwo_le hP hdiv hlo hhi D hp hk
  have hd₁ : d = 1 := by have := Nat.le_mul_of_pos_right d hk₀; omega
  subst d
  exact fixedMiddle_unitSmall_le hP hdiv ha.le hupper D hp (by simpa using Nat.le_of_lt_succ (lt_of_not_ge hpack))

end Erdos361.Row0Ranges
