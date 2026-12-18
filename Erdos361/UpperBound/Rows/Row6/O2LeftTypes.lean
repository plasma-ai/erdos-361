module

public import Erdos361.UpperBound.Anchors.A10.Donor
public import Erdos361.UpperBound.Rows.Row6.O2SoftFloor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The donor types on the left O2 band

The soft floor forces `p > 1/84`. The width cap excludes every Lev product from `6` onward.
For the ten remaining types the compatible powers `8`, `9` and `10` suffice. The surviving
classes have step `1`, parameters `4` or `5`, and span strictly above `1 + 4a - 3s`. -/

@[expose] public section

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Positive factor pairs of product at most five. -/
private theorem smallProduct_cases {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (h : d * k ≤ 5) :
    (d, k) ∈ ([(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1)] :
      List (ℕ × ℕ)) := by
  have hd₅ : d ≤ 5 := by nlinarith
  have hk₅ : k ≤ 5 := by nlinarith
  interval_cases d <;> interval_cases k <;> simp_all

/-- Each positive step at most five divides the target class. -/
private theorem left_smallStep_dvd {d : ℕ} (hd : 0 < d) (h : d ≤ 5) : d ∣ 4620 := by
  interval_cases d <;> norm_num

/-- The left O2 donor under excess is step one of parameter four or five, on the upper span
piece. Its ninth or tenth block already starts at or above the target. -/
theorem o2_left_lev_types (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21) (D : A10.PrefixDonor U S P a (37 / 84 - 3 * a))
    (hspan_hi : D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P (37 / 84 - 3 * a))
    (hstep : ∀ c : ℝ, D.b < c → O1SmallStep U S c) (hexcess : 3 / 28 < P (37 / 84)) :
    D.d = 1 ∧ 1 + 4 * a - 3 * (37 / 84) < D.b - a ∧
      ((D.k = 4 ∧ 1 ≤ D.left 9) ∨ (D.k = 5 ∧ 1 ≤ D.left 10)) := by
  have hfloor := hexcess.trans_le (o2_profile_le_soft_donor hP hclass ha₁ ha₂ D.b_ge D.b_le hstep)
  have hc : 0 ≤ (4 * (37 / 84) - 8 * a - 1) / 8 := by linarith
  have hpenalty : max 0 ((D.b - a - (1 + 4 * a - 3 * (37 / 84))) / 8) ≤
      (4 * (37 / 84) - 8 * a - 1) / 8 := max_le hc (by linarith [D.b_le])
  have hp : 1 / 84 < P (37 / 84 - 3 * a) := by linarith
  have hspan := D.span
  have hdk : D.d * D.k ≤ 5 := by
    by_contra! h
    have hd' : (6 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast h
    have h := (mul_le_mul_of_nonneg_right hd' (show 0 ≤ P (37 / 84 - 3 * a) by linarith)).trans hspan
    linarith [D.b_le]
  have hd₅ : D.d ≤ 5 := by nlinarith [D.k_pos]
  have hdclass : ∀ᶠ n : ℕ in U, D.d ∣ n := hclass.mono fun _ hn => (left_smallStep_dvd D.d_pos hd₅).trans hn
  have hblock {h : ℕ} (hh : 2 * D.k ≤ h) (hdh : D.d ∣ h) : D.right h ≤ 1 ∨ 1 ≤ D.left h := by
    by_contra! h
    exact D.no_straddle_of_dvd hP hh hdh hdclass ⟨h.2, h.1⟩
  have hcase := smallProduct_cases D.d_pos D.k_pos hdk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcase
  rcases hcase with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ |
    ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  all_goals
    rw [hd, hk] at hspan hspan_hi
    norm_num at hspan hspan_hi
  · exfalso
    have h₈ := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₁₀ := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈ h₁₀
    have hR := h₈.resolve_right (by linarith [D.b_le])
    have hL := h₁₀.resolve_left (by linarith)
    linarith
  · exfalso
    have h₉ := hblock (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₁₀ := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₉ h₁₀
    have hR := h₉.resolve_right (by linarith [D.b_le])
    have hL := h₁₀.resolve_left (by linarith)
    linarith
  · exfalso
    have h₈ := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₉ := hblock (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈ h₉
    have hR := h₈.resolve_right (by linarith [D.b_le])
    have hL := h₉.resolve_left (by linarith)
    rcases le_or_gt (D.b - a) (1 + 4 * a - 3 * (37 / 84)) with hw | hw
    · rw [max_eq_left (by linarith)] at hfloor
      linarith
    · rw [max_eq_right (by linarith)] at hfloor
      linarith
  · have h₉ := hblock (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have hR : ¬ D.right 9 ≤ 1 := by
      norm_num [A10.PrefixDonor.right, hd, hk]
      linarith
    refine ⟨hd, ?_, Or.inl ⟨hk, h₉.resolve_left hR⟩⟩
    by_contra! hw
    rw [max_eq_left (by linarith)] at hfloor
    have h₈ := hblock (h := 8) (by norm_num [hk]) (by norm_num [hd])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈
    rcases h₈ with h | h <;> linarith
  · have h₁₀ := hblock (h := 10) (by norm_num [hk]) (by norm_num [hd])
    have hR : ¬ D.right 10 ≤ 1 := by
      norm_num [A10.PrefixDonor.right, hd, hk]
      linarith
    refine ⟨hd, ?_, Or.inr ⟨hk, h₁₀.resolve_left hR⟩⟩
    by_contra! hw
    rw [max_eq_left (by linarith)] at hfloor
    linarith
  · exfalso
    have h₈ := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    have h₁₀ := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₈ h₁₀
    have hR := h₈.resolve_right (by linarith [D.b_le])
    have hL := h₁₀.resolve_left (by linarith)
    linarith
  · exfalso
    have h := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]
  · exfalso
    have h := hblock (h := 9) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]
  · exfalso
    have h := hblock (h := 8) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]
  · exfalso
    have h := hblock (h := 10) (by rw [hk]; norm_num) (by rw [hd]; norm_num)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h
    rcases h with h | h <;> linarith [D.b_le]

end Erdos361.Row6
