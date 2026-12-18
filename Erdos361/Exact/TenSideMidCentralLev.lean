module

public import Erdos361.Exact.TenSideMidData
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The donor below the order-ten switch

The lower bound on the prefix after four windows leaves only
the unit bracket between sixteen and seventeen copies.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The greatest donor member, its interval of possible limits,
and the open Lev intervals for the unit bracket. -/
structure TenCentralBracket (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a b : ℝ) (y : ℕ → ℕ) : Prop where
  top : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)
  mem : ∀ᶠ n in U, leastPositive (S n) ∈ S n ∧ y n ∈ S n
  gap : ∀ᶠ n in U, ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 - 4 * a) * n⌋₊ → z ≤ y n
  lev : ∀ h : ℕ, 2 ≤ h → ∀ lo hi : ℝ,
    h * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a) < lo →
    hi < h * a + (h - 2) * (b - a) + 2 * P (67 / 220 - 4 * a) →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n
  mass : 3 / 55 - 7 * a / 8 ≤ P (67 / 220 - 4 * a)
  low : a + P (67 / 220 - 4 * a) ≤ b
  high : b ≤ 67 / 220 - 4 * a
  u16 : 16 * a + 14 * (b - a) + 2 * P (67 / 220 - 4 * a) ≤ 1
  l17 : 1 ≤ 17 * a + 2 * (b - a) - 2 * P (67 / 220 - 4 * a)

/-- At every step and index other than the unit pair, either the
fifteenfold or the sixteenfold interval straddles the target. -/
private theorem central_arities {a b p : ℝ} {d j : ℕ}
    (ha : 1099 / 20000 ≤ a) (hb : a ≤ 67 / 1100)
    (hp : 3 / 55 - 7 * a / 8 - max 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) ≤ p)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hdj : d * j ≤ 5)
    (hl : d * j * p ≤ b - a) (hu : b - a ≤ d * (j + 1) * p) (ht : b ≤ 67 / 220 - 4 * a)
    (hmiss : ∀ h : ℕ, 2 * j ≤ h → d ∣ h →
      1 ≤ h * a + 2 * j * (b - a) - j * (j + 1) * d * p ∨
      h * a + (h - 2 * (j : ℝ)) * (b - a) + j * (j + 1) * d * p ≤ 1) :
    d = 1 ∧ j = 1 ∧ 3 / 55 - 7 * a / 8 ≤ p ∧
      16 * a + 14 * (b - a) + 2 * p ≤ 1 ∧ 1 ≤ 17 * a + 2 * (b - a) - 2 * p := by
  have hd₅ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₅ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hmass : 3 / 55 - 7 * a / 8 ≤ p ∨
      3 / 55 - 7 * a / 8 - ((6 * (67 / 220) - 1 - 15 * a) / 4) ≤ p := by
    rcases le_total a (91 / 1650) with h | h
    · right
      rwa [max_eq_right (by linarith)] at hp
    · left
      rw [max_eq_left (by linarith), sub_zero] at hp
      exact hp
  interval_cases d <;> interval_cases j <;> first | omega | norm_num at hl hu
  · have h₁₆ := hmiss 16 (by decide) (by decide)
    have h₁₇ := hmiss 17 (by decide) (by decide)
    norm_num at h₁₆ h₁₇
    have h17 := h₁₇.resolve_right (by rcases hmass with h | h <;> linarith)
    have h16 := h₁₆.resolve_left (by rcases hmass with h | h <;> linarith)
    rw [max_eq_left (by linarith), sub_zero] at hp
    exact ⟨rfl, rfl, hp, by linarith, by linarith⟩
  all_goals
    exfalso
    first
    | have h := hmiss 16 (by decide) (by decide)
      norm_num at h
      rcases h with h | h <;> rcases hmass with hm | hm <;> linarith
    | have h := hmiss 15 (by decide) (by decide)
      norm_num at h
      rcases h with h | h <;> rcases hmass with hm | hm <;> linarith

/-- The positive donor has step and index one, and forces the
weak lower mass bound needed for every central grid comparison. -/
theorem ten_side_mid_central_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TenSideMidSwitch U S P a) (ha : 1099 / 20000 ≤ a)
    (hb : a ≤ 67 / 1100)
    (hp : 3 / 55 - 7 * a / 8 - max 0 ((6 * (67 / 220) - 1 - 15 * a) / 4) ≤ P (67 / 220 - 4 * a)) :
    ∃ b y, TenCentralBracket U S P a b y := by
  have h₆ : 67 / 220 - 5 * a < 6 * P (67 / 220 - 4 * a) := by
    rcases le_total a (91 / 1650) with h | h
    · rw [max_eq_right (by linarith)] at hp
      linarith
    · rw [max_eq_left (by linarith)] at hp
      linarith
  have hpos : 0 < P (67 / 220 - 4 * a) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, -, ht, -, hl, hu, hy, hev, hfill⟩ :=
    T3.prefixLevBlock D.hP (by linarith) hpos
  have hdj : d * j ≤ 5 := by
    by_contra! h
    have h' : (6 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hpos.le]
  have hd₅ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hdiv : d ∣ 60060 := by interval_cases d <;> decide
  obtain ⟨rfl, rfl, hm, h16, h17⟩ := central_arities ha hb hp hd hj hdj hl hu ht (by
    intro h hh hdh
    by_contra! hbad
    obtain ⟨n, hn, hS, ho⟩ := ((hfill h hh 1 1 hbad.1 hbad.2).and (D.hS.and D.hP.omits)).exists
    exact ho (hn n (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdiv.trans hS.1),
      (ZMod.natCast_eq_zero_iff _ _).mpr hdh, zero_mul]) (by simp) (by simp)))
  norm_num at hl
  refine ⟨b, y, hy, ?_, ?_, ?_, hm, by linarith, ht, h16, h17⟩
  · exact hev.mono fun _ h => ⟨(mem_prefixMembers.mp h.2.2.2.1).2, h.1⟩
  · filter_upwards [hev] with n hn z hz hz₁ hz₂
    exact (Finset.mem_Icc.mp (hn.2.2.2.2 (mem_prefixMembers.mpr ⟨⟨hz₁, hz₂⟩, hz⟩))).2
  · intro h hh lo hi hlo hhi
    filter_upwards [hfill h (by omega) lo hi (by norm_num; linarith) (by norm_num; linarith)]
      with n hn z h₁ h₂
    exact hn z (Subsingleton.elim _ _) h₁ h₂

end Erdos361.Reciprocal
