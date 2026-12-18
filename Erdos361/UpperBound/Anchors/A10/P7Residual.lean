module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The retained short donor at three tenths -/

@[expose] public section

open Filter

namespace Erdos361.A10

/-- A strict span bound bounds the product of the two positive Lev parameters. -/
private theorem step_parameter_lt {d k h : ℕ} {a b p : ℝ} (hp : 0 ≤ p)
    (hpack : (d : ℝ) * k * p ≤ b - a) (hspan : b - a < h * p) : d * k < h := by
  by_contra! hlarge
  have hlarge' : (h : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hlarge
  exact (lt_irrefl _) (hspan.trans_le ((mul_le_mul_of_nonneg_right hlarge' hp).trans hpack))

/-- At the bottom of the P7 range, the four nontrivial translated types straddle the target.
The unit type is bounded by two consecutive arities. -/
private theorem p7_lower_donor_gate {a b p : ℝ} {d k : ℕ}
    (ha : 17 / 200 ≤ a) (ha' : a ≤ 1 / 11) (hb : b ≤ 3 / 10 - 2 * a)
    (hp : (3 / 10 - 3 * a) / 4 < p) (hd : 0 < d) (hk : 0 < k)
    (hpack : (d : ℝ) * k * p ≤ b - a)
    (hno : ∀ h : ℕ, 2 * k ≤ h → d ∣ h → ¬
      ((h : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * p < 1 ∧
        1 < (h : ℝ) * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * p)) :
    p + a / 2 ≤ 3 / 55 := by
  have hdk : d * k < 4 := step_parameter_lt (by linarith) hpack (by norm_num; linarith)
  have hd' : d ≤ 3 := by have := Nat.le_mul_of_pos_right d hk; omega
  have hk' : k ≤ 3 := by have := Nat.le_mul_of_pos_left k hd; omega
  have hcases : (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) ∨ (d = 1 ∧ k = 3) ∨
      (d = 2 ∧ k = 1) ∨ (d = 3 ∧ k = 1) := by
    interval_cases d <;> interval_cases k <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num at hpack
    have hright : 8 * b + 2 * a + 2 * p ≤ 1 := by
      by_contra! h
      apply hno 10 (by decide) (by decide)
      constructor <;> norm_num <;> linarith
    have hleft : 1 ≤ 9 * a + 2 * b - 2 * p := by
      by_contra! h
      apply hno 11 (by decide) (by decide)
      constructor <;> norm_num <;> linarith
    linarith
  · norm_num at hpack
    exfalso
    apply hno 10 (by decide) (by decide)
    constructor <;> norm_num <;> linarith
  · norm_num at hpack
    exfalso
    apply hno 10 (by decide) (by decide)
    constructor <;> norm_num <;> linarith
  · norm_num at hpack
    exfalso
    apply hno 10 (by decide) (by decide)
    constructor <;> norm_num <;> linarith
  · norm_num at hpack
    exfalso
    apply hno 9 (by decide) (by decide)
    constructor <;> norm_num <;> linarith

/-- Above scale `1/11`, the three remaining translated types all straddle in arity ten
if the retained mass exceeds `1/10-a`. -/
private theorem p7_upper_donor_gate {a b p : ℝ} {d k : ℕ}
    (ha : a ≤ 1 / 10) (hb : b ≤ 3 / 10 - 2 * a)
    (hp : 1 / 10 - a < p) (hd : 0 < d) (hk : 0 < k)
    (hpack : (d : ℝ) * k * p ≤ b - a)
    (hno : ∀ h : ℕ, 2 * k ≤ h → d ∣ h → ¬
      ((h : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * p < 1 ∧
        1 < (h : ℝ) * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * p)) :
    False := by
  have hdk : d * k < 3 := step_parameter_lt (by linarith) hpack (by norm_num; linarith)
  have hd' : d ≤ 2 := by have := Nat.le_mul_of_pos_right d hk; omega
  have hk' : k ≤ 2 := by have := Nat.le_mul_of_pos_left k hd; omega
  interval_cases d <;> interval_cases k <;> try omega
  all_goals
    norm_num at hpack
    apply hno 10 (by decide) (by decide)
    constructor <;> norm_num <;> linarith

/-- The prefix remaining after the two P7 windows contributes at most the difference
between the target bound and half a period. -/
theorem p7_residual_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n)
    (ha : 17 / 200 ≤ a) (ha' : a ≤ 3 / 20) :
    P (3 / 10 - 2 * a) + a / 2 ≤ max (3 / 55) (a / 2) := by
  let t : ℝ := 3 / 10 - 2 * a
  have ht : 0 ≤ t := by dsimp [t]; linarith
  change P t + a / 2 ≤ _
  by_cases hlarge : 1 / 10 ≤ a
  · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale t (by dsimp [t]; linarith),
      zero_add]
    exact le_max_right _ _
  have hno (D : PrefixDonor U S P a t) (hd : D.d ≤ 6) (h : ℕ) (hh : 2 * D.k ≤ h)
      (hdh : D.d ∣ h) : ¬ (D.left h < 1 ∧ 1 < D.right h) :=
    D.no_straddle_of_dvd hP hh hdh (h60.mono fun _ hn => (A9.dvd_sixty D.d_pos hd).trans hn)
  apply le_max_of_le_left
  by_cases hsmall : a ≤ 1 / 11
  · by_cases hp : P t ≤ (3 / 10 - 3 * a) / 4
    · linarith
    have hp' := lt_of_not_ge hp
    obtain ⟨D⟩ := exists_prefixDonor hP ht (by linarith)
    have hd₄ : D.d * D.k < 4 :=
      step_parameter_lt (by linarith) D.span (by have := D.b_le; dsimp [t] at this; norm_num; linarith)
    have hd := Nat.le_mul_of_pos_right D.d D.k_pos
    exact p7_lower_donor_gate ha hsmall D.b_le hp' D.d_pos D.k_pos D.span (hno D (by omega))
  · have hp : P t ≤ 1 / 10 - a := by
      by_contra! hp
      obtain ⟨D⟩ := exists_prefixDonor hP ht (by linarith)
      have hd₃ : D.d * D.k < 3 :=
        step_parameter_lt (by linarith) D.span (by have := D.b_le; dsimp [t] at this; norm_num; linarith)
      have hd := Nat.le_mul_of_pos_right D.d D.k_pos
      exact p7_upper_donor_gate (by linarith) D.b_le hp D.d_pos D.k_pos D.span
        (hno D (by omega))
    linarith

end Erdos361.A10
