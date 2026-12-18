module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two fourfold sums below one third

On the full prefix only the second block of step one survives.
The trimmed prefix has first block of step one. Its fourfold sum
can be completed to the target by a member of the terminal interval.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- At a minimum of at least one seventh, the first fourfold interval
forces the minimum to be at most one sixth. -/
theorem eleven_extend_large_first (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 11 / 36 ≤ s) (hts : t < s) (htail : P s - P t = s - t)
    (hm : s - 1 / 4 ≤ P s) (ha : 1 / 7 ≤ a) (hb : a < 1 / 4) :
    4 * a + 6 * P s ≤ 1 := by
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbs, hPb, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith : 0 ≤ s) hp
  have hbs' : b = s := by
    rcases le_total b t with h | h
    · linarith [Shared.profile_monotone hP.toIsProfile h]
    · linarith [Shared.profile_sub_le hP.toIsProfile h]
  subst b
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hdiv : d ∣ 60 ∧ d ∣ 4 := by interval_cases d <;> decide
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = (4 : ℕ) * ρ := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.1.trans hn.1),
      (ZMod.natCast_eq_zero_iff 4 d).mpr hdiv.2, zero_mul]
  by_contra! h
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 2 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  have hlev := hfill 4 (by omega) 1 1
  obtain ⟨n, hn, hr, hmem⟩ := (hP.omits.and (hres.and (hlev (by
    rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num <;> linarith) (by
    rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num <;> linarith)))).exists
  exact hn (hmem n hr (by simp) (by simp))

/-- A shorter prefix of sufficient mass and width below twice its mass
has step one. Four terms can meet the reflected terminal interval. -/
theorem eleven_extend_large_last (hP : StandingProfile U S P a)
    (hl : 11 / 36 ≤ s) (hu : s ≤ 1 / 3) (ha : 1 / 7 ≤ a) (hb : a ≤ 1 / 6)
    (ht : t = (1 + a) / 4) (htail : P s - P t = s - t)
    (hm : (1 - 5 * a) / 8 ≤ P (1 / 2 - s)) : False := by
  have hp : 0 < P (1 / 2 - s) := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbs, _, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith : 0 ≤ 1 / 2 - s) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 2 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₂ hp.le]
  have hd₁ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₁ := (Nat.le_mul_of_pos_left j hd).trans hdj
  obtain rfl : d = 1 := by omega
  obtain rfl : j = 1 := by omega
  norm_num at hpack
  let L := 2 * a + 2 * b - 2 * P (1 / 2 - s)
  obtain ⟨v, hv, hv'⟩ := exists_between (show t < min s (1 - L) by
    unfold L
    exact lt_min (by linarith) (by linarith))
  obtain ⟨u, hu', huv⟩ := exists_between hv
  have hvs := hv'.trans_le (min_le_left _ _)
  have hvl := hv'.trans_le (min_le_right _ _)
  have hp' : P u < P v := by
    linarith [Shared.profile_sub_le hP.toIsProfile hu'.le,
      Shared.profile_sub_le hP.toIsProfile hvs.le]
  obtain ⟨y, Y, hY, hY', hy, hlim⟩ := T3.exists_member_of_lt hP (by linarith) huv.le hp'
  have h := T3.word_le hP (hfill 4 (by decide)) (hy.mono fun _ h => ⟨h, Subsingleton.elim _ _⟩)
    hlim (by linarith)
  norm_num at h
  unfold L at hvl
  rcases h with h | h <;> linarith

end Erdos361.Reciprocal
