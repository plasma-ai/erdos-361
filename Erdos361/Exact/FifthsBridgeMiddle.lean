module

public import Erdos361.Exact.FifthsBridgePhase
public import Erdos361.Exact.FifthsBridgePieces
public import Erdos361.Exact.FifthsBridgePoints
public import Erdos361.Exact.FifthsBridgeTenth
public import Erdos361.Exact.FifthsBridgeQuarter
public import Erdos361.Exact.FifthsBridgeLower
public import Erdos361.Exact.FifthsBridgeWords
public import Erdos361.Exact.FifthsBridgeTiny
public import Erdos361.Exact.FifthsBridgeShort
import Mathlib.Tactic.Linarith

/-! # The minimum at the intersection of the two interval masses -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem fifths_bridge_middle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hcase : 3 / 70 < a ∨ ∀ᶠ n in U, 11 ∣ n) (hm : P (59 / 140) = 1 / 10) :
    7 / 60 ≤ a := by
  have hf : 3 / 70 < a ∨ (1 / 24 < a ∧ ∀ᶠ n in U, 4620 ∣ n) := by
    rcases hcase with h | h
    · exact Or.inl h
    have hd : ∀ᶠ n in U, 4620 ∣ n := by
      filter_upwards [h420, h] with n h₁ h₂
      exact (show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd h₁ h₂
    rcases le_or_gt a (1 / 100) with ht | ht
    · exact (fifths_bridge_tiny hP hd hx ha ht hm).elim
    rcases le_or_gt a (1 / 24) with hl | hl
    · exact (fifths_bridge_fixed_truncated hP hd ht hl hm).elim
    exact Or.inr ⟨hl, hd⟩
  have hlow : 1 / 24 ≤ a := by rcases hf with h | h <;> linarith
  have hleast := fifths_bridge_fixed_pair hP h420 hm hf (leastPositive_actualPeriod hP (by linarith))
  by_contra! hhigh
  rcases le_or_gt (1 / 9) a with hU | hU
  · exact hm.not_lt (fifths_bridge_words hP h420 hleast hU hhigh)
  rcases le_or_gt (59 / 560) a with hL | hL
  · exact hm.not_lt (fifths_bridge_lower_windows hP h420 hleast hL hU)
  rcases lt_or_ge (103 / 1015) a with hQ | hQ
  · exact hm.not_lt (fifths_bridge_quarter hP h420 hleast hQ hL)
  have h₄₅ : a ≠ 2 / 45 := fun h => fifths_bridge_points hP hm hleast (Or.inl h)
  have h₃₅ : a ≠ 2 / 35 := fun h => fifths_bridge_points hP hm hleast (Or.inr h)
  have h₁₀ : a ≠ 1 / 10 := by
    rintro rfl
    exact fifths_bridge_tenth hP h420 hm hleast
  have hpiece := fun hr => hm.not_lt (fifths_bridge_pieces hP hleast hlow h₄₅ h₃₅ h₁₀ hr)
  have hphase := fifths_bridge_phase hP h420 hm
  rcases le_total a (223 / 5000) with h₁ | h₁
  · exact hpiece (Or.inl h₁)
  rcases le_total a (23 / 500) with h₂ | h₂
  · exact hphase (Or.inl ⟨h₁, h₂⟩)
  rcases le_total a (999 / 20000) with h₃ | h₃
  · exact hpiece (Or.inr (Or.inl ⟨h₂, h₃⟩))
  rcases le_total a (517 / 10000) with h₄ | h₄
  · exact hphase (Or.inr (Or.inl ⟨h₃, h₄⟩))
  rcases le_total a (333 / 5000) with h₅ | h₅
  · exact hpiece (Or.inr (Or.inr (Or.inl ⟨h₄, h₅⟩)))
  rcases le_total a (143 / 2000) with h₆ | h₆
  · exact hphase (Or.inr (Or.inr (Or.inl ⟨h₅, h₆⟩)))
  rcases lt_or_ge a (2 / 25) with h₇ | h₇
  · exact hpiece (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₆, h₇⟩))))
  rcases le_total a (429 / 5000) with h₈ | h₈
  · exact hphase (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₇, h₈⟩))))
  rcases le_total a (58 / 625) with h₉ | h₉
  · exact hpiece
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₈, h₉⟩)))))
  rcases le_total a (953 / 10000) with h₁₀ | h₁₀
  · exact hphase (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₉, h₁₀⟩))))
  · exact hpiece
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁₀, hQ⟩)))))

end Erdos361.Reciprocal
