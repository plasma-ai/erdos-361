module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row6.FixedEdge
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three windows on the upper order-eleven interval -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The two rank thresholds force order nine and a support of size three. -/
private theorem eleven_three_ranks {e k l : ℕ} (he : 8 ≤ e) (hd : ¬ e ∣ 420)
    (hr : k + 2 * l = e + 1) (hk : 9 * e < 22 * k) (hl : 6 * e < 19 * l) :
    e = 9 ∧ l = 3 := by
  have he' : e < 26 := by omega
  interval_cases e <;> omega

/-- Above the rank range, the untrimmed five-slot word works at a smaller benchmark. -/
private theorem eleven_three_five {r : ℝ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hs : 61 / 140 ≤ s) (hs' : s ≤ 4 / 9)
    (hr : r = (5 * s - 1) / 11) (ha : 11 / 10 * r ≤ a) (ha' : a < 17 / 15 * r)
    (hL : 2 * leastWindow P s a 0 + leastWindow P s a 2 ≤ a)
    (hR : leastWindow P s a 0 + 2 * leastWindow P s a 1 ≤ a) : P s < r := by
  let B := max (15 * a / 17) (99 * r / 100)
  have hB : B < r := max_lt (by linarith) (by linarith)
  have hB₁ : 15 * a / 17 ≤ B := le_max_left _ _
  have hB₂ : 99 * r / 100 ≤ B := le_max_right _ _
  refine lt_of_le_of_lt ?_ hB
  refine Row6.profile_le_of_trimmedFiveSlot hP h420 (by linarith) (g := 0)
    (by linarith) (by linarith) le_rfl (by linarith) (by linarith) hR hL
    (by linarith) (by linarith) ?_
  have h₁ := mul_le_mul_of_nonneg_right ha'.le (show 0 ≤ 4 * s - 13 * B by linarith)
  have h₂ := mul_le_mul_of_nonneg_left
    (show 17 / 15 * (4 * s - 13 * B) ≤ 99 / 100 * s by linarith)
    (show 0 ≤ r by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ s by linarith)
  linarith

/-- The three-window range is strictly below the ramp through the quarter boundary. -/
theorem final_eleven_three (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs : 61 / 140 ≤ s) (hs' : s ≤ 4 / 9)
    (ha : s / 4 ≤ a) (ha' : a < 17 / 15 * ((5 * s - 1) / 11)) :
    P s < (5 * s - 1) / 11 := by
  by_contra! hm
  have ha0 : 0 < a := by linarith
  have h4 : s ≤ 4 * a := by linarith
  have h3 : 3 * a ≤ s := by linarith
  have hbud : 3 * s - 2 * a ≤ 1 + a := by linarith
  obtain ⟨hsum, hp, hQ, hL⟩ := threeWindows hP h420 hcap ha0 h4 h3 (by linarith) hbud
  rcases lt_or_ge a (11 / 10 * ((5 * s - 1) / 11)) with hlo | hhi
  · rw [threeWindowCap, max_eq_right (by linarith)] at hL
    have hR : a < leastWindow P s a 0 + 2 * leastWindow P s a 1 := by linarith
    have hX : 9 / 22 * a < leastWindow P s a 0 := by linarith
    have hY : 6 / 19 * a < leastWindow P s a 1 := by linarith
    obtain ⟨e, b, A, C, he, hd, hb, hbn, h0, hsub, hmiss, hrank, hx, hy, -, -⟩ :=
      threeWindows_saturated hP h420 h420 ha0 h4 h3 hbud hR
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hk : 9 * e < 22 * A.card := by
      have h : ((9 * e : ℕ) : ℝ) < ((22 * A.card : ℕ) : ℝ) := by
        push_cast
        linarith [lt_card_of_window ha0 he0 hX hx]
      exact_mod_cast h
    have hl : 6 * e < 19 * C.card := by
      have h : ((6 * e : ℕ) : ℝ) < ((19 * C.card : ℕ) : ℝ) := by
        push_cast
        linarith [lt_card_of_window ha0 he0 hY hy]
      exact_mod_cast h
    obtain ⟨rfl, hc⟩ := eleven_three_ranks he hd hrank hk hl
    exact threeWindows_not_orderNine h420 hb hbn h0 hsub hmiss hc
  · rw [threeWindowCap, max_eq_left (by linarith), zero_div, add_zero] at hL
    have hT : 2 * windowMass P a s + P (s - 2 * a) ≤ a := by
      rw [← hp]
      simpa [leastWindow, leastWindowTop] using hL
    have hR := Row6.topMid_le_of_gates hP h420 ha0 (s := s) (r := (5 * s - 1) / 11 - 1 / 1000)
      (by linarith) h3 (by linarith) (by linarith) hT (by linarith) (by linarith)
      (fun _ => ⟨by linarith, by linarith⟩)
    apply absurd hm
    apply not_le.mpr
    apply eleven_three_five hP h420 hs hs' rfl hhi ha' hL
    simpa [leastWindow, leastWindowTop] using hR


end Erdos361.Reciprocal
