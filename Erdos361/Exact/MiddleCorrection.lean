module

public import Erdos361.Exact.MiddleTable
import Erdos361.Exact.CentralCorrection
import Erdos361.Exact.OrderFiveAll
import Erdos361.Exact.QuarterBridgeCorrection
import Erdos361.Exact.SevenRampCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-term estimate from three sevenths to one half -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem middle_merge {c : ℝ} {P Q R : ℕ → Prop}
    (h : ∀ n, R n → P n ∨ Q n) (hp : SquareRootBound c P) (hq : SquareRootBound c Q) :
    SquareRootBound c R := by
  obtain ⟨C, hc⟩ := hp
  obtain ⟨D, hd⟩ := hq
  refine ⟨max C D, ?_⟩
  filter_upwards [hc, hd] with n hl hu
  intro hn
  rcases h n hn with h₁ | h₂
  · exact (hl h₁).trans (le_max_left _ _)
  exact (hu h₂).trans (le_max_right _ _)

private theorem middle_merge_both {s : ℝ} {P Q R : ℕ → Prop}
    (hp : SquareRootBound s P ∧ SquareRootBound (1 - s) P)
    (hq : SquareRootBound s Q ∧ SquareRootBound (1 - s) Q)
    (h : ∀ n, R n → P n ∨ Q n) :
    SquareRootBound s R ∧ SquareRootBound (1 - s) R :=
  ⟨middle_merge h hp.1 hq.1, middle_merge h hp.2 hq.2⟩

/-- The two ramp tables cover every target outside the multiples of 210. -/
theorem square_root_off_210 {s : ℝ} (hl : 2 / 5 < s) (hu : s < 11 / 24) :
    SquareRootBound s (fun n => ¬ 210 ∣ n) ∧ SquareRootBound (1 - s) (fun n => ¬ 210 ∣ n) :=
  middle_merge_both (square_root_order_five (by linarith) (by linarith))
    (square_root_seven_ramp hl hu) (by intro n hn; omega)

theorem square_root_middle {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (MiddleCovered s) ∧ SquareRootBound (1 - s) (MiddleCovered s) := by
  rcases le_or_gt (11 / 24) s with h | h
  · have he := square_root_central_closed h hu
    exact middle_merge_both he he (fun _ _ => Or.inl trivial)
  have hr := square_root_off_210 (by linarith : 2 / 5 < s) h
  rcases lt_or_ge s (4 / 9) with hs | hs
  · have hf : SquareRootBound s (fun n => 420 ∣ n) ∧
        SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
      rcases hl.eq_or_lt with rfl | ht
      · rw [show (1 : ℝ) - 3 / 7 = 4 / 7 by norm_num]
        exact square_root_final_sevenths
      exact square_root_final_420 ht hs
    refine middle_merge_both hr hf ?_
    rintro n (hn | hn | ⟨_, hn⟩ | hn)
    · exact Or.inl hn
    · exact Or.inr (by omega)
    · exact Or.inr hn
    exact (h.not_ge hn).elim
  refine middle_merge_both hr (square_root_ninths hs h.le) ?_
  rintro n (hn | hn | ⟨ht, _⟩ | hn)
  · exact Or.inl hn
  · exact Or.inr hn
  · exact (hs.not_gt ht).elim
  exact (h.not_ge hn).elim

theorem square_root_middle_of_profiles {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s ≤ 1 / 2)
    (hq : s < 4 / 9 → QuarterBridgeControl s) (hn : 4 / 9 ≤ s → s < 11 / 24 → NinthsProfile) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  rcases le_or_gt (11 / 24) s with h | h
  · exact square_root_central_closed h hu
  have he := square_root_middle hl hu
  rcases lt_or_ge s (4 / 9) with hs | hs
  · refine middle_merge_both he (square_root_quarter_bridge (by linarith) hs (hq hs)) ?_
    intro n _
    by_cases hd : 210 ∣ n
    · by_cases h4 : 4 ∣ n
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hs, by omega⟩)))
      exact Or.inr ⟨hd, h4⟩
    exact Or.inl (Or.inl hd)
  refine middle_merge_both he (square_root_ninths_of_profile (hn hs h) hs h.le) ?_
  intro n _
  by_cases hd : 210 ∣ n
  · exact Or.inr hd
  exact Or.inl (Or.inl hd)

end Erdos361.Reciprocal
