module

public import Erdos361.Exact.QuarterBridgeEqual
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# The first Lev type

The sevenfold interval forces the cutoff at most three sevenths.
Below it a symmetric gap in the last window is too wide.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

set_option maxHeartbeats 600000 in
theorem quarter_bridge_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b s : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hlo : 5 / 12 ≤ s) (hhi : s < 4 / 9) (has : 11 * s / 40 ≤ a)
    (haE : a < (9 * s - 2) / 14) (haB : a < (4 - 3 * s) / 20)
    (hm : P s = s / 4)
    (hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a)
    (hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a)
    (hy : IsActualPeriod U S y b) (hPb : P b = P (s - 2 * a))
    (hwLo : P (s - 2 * a) ≤ b - a) (hwHi : b - a ≤ 2 * P (s - 2 * a))
    (hbc : b ≤ s - 2 * a)
    (hfill : ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ, k * a + 2 * (b - a) - 2 * P (s - 2 * a) < lo →
      hi < k * a + (k - 2) * (b - a) + 2 * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    s = 3 / 7 ∧ P (1 / 7) - P (1 / 8) = 1 / 7 - 1 / 8 := by
  have ha : 0 < a := by linarith
  have hp : s / 3 - a ≤ P (s - 2 * a) := by linarith
  have hU7 : 7 * a + 5 * (b - a) + 2 * P (s - 2 * a) ≤ 1 := by
    by_contra! h
    have hhit := hfill 7 (by decide) 1 1 (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨n, hn, hnS⟩ := (hhit.and hP.omits).exists
    exact hnS (hn n (by simp) (by simp))
  have hs : s ≤ 3 / 7 := by linarith
  rcases hs.eq_or_lt with he | hlt
  · subst s
    have hb : b = 1 / 7 := by linarith
    subst b
    exact ⟨rfl, quarter_bridge_equal hP hy has haE (by linarith) (by linarith) hV hU⟩
  exfalso
  have hf (lo hi : ℝ) (hl : (5 : ℕ) * a + 2 * (b - a) - 2 * P (s - 2 * a) < lo)
      (hr : hi < (5 : ℕ) * a + ((5 : ℕ) - (2 : ℝ)) * (b - a) + 2 * P (s - 2 * a)) :
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 1) = (5 : ℕ) * (0 : ZMod 1) →
        lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n :=
    (hfill 5 (by decide) lo hi hl hr).mono fun _ hn z _ => hn z
  have hgap := T3.gap_of_fill hP (h := 1) (by push_cast; linarith) hf
    (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 5 * a - 3 * (b - a) - 2 * P (s - 2 * a) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - 5 * a - 2 * (b - a) + 2 * P (s - 2 * a) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = max (max l (s - a)) (max (1 - 3 * a - u) (1 - 3 * a - s)) :=
    ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (min u s) (min (1 - 3 * a - l) (1 - 3 * a - s + a)) :=
    ⟨_, rfl⟩
  -- Its symmetric part in the top window has width strictly greater than `K = 3a + 4p - s`.
  have hK : α + (3 * a + 4 * P (s - 2 * a) - s) < β := by
    rw [hα, hβ]
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
      refine add_lt_of_lt_sub_right (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)) <;> linarith
  have hα₁ : l ≤ α := hα ▸ le_max_of_le_left (le_max_left _ _)
  have hα₂ : s - a ≤ α := hα ▸ le_max_of_le_left (le_max_right _ _)
  have hα₃ : 1 - 3 * a - u ≤ α := hα ▸ le_max_of_le_right (le_max_left _ _)
  have hα₄ : 1 - 3 * a - s ≤ α := hα ▸ le_max_of_le_right (le_max_right _ _)
  have hβ₁ : β ≤ u := hβ ▸ min_le_of_left_le (min_le_left _ _)
  have hβ₂ : β ≤ s := hβ ▸ min_le_of_left_le (min_le_right _ _)
  have hβ₃ : β ≤ 1 - 3 * a - l := hβ ▸ min_le_of_right_le (min_le_left _ _)
  have hβ₄ : β ≤ 1 - 3 * a - s + a := hβ ▸ min_le_of_right_le (min_le_right _ _)
  have hz := T3.windowMass_le_of_gap 3 hP ha (m := fun _ => 0) (μ := 0) (t := s) (c₁ := l)
    (c₂ := u) (Eventually.of_forall fun n => (S n).zero_mem) (by simp)
    (fun lo hi h₁ h₂ => hgap lo hi (by push_cast; linarith) (by push_cast; linarith))
    (by linarith) (by linarith) (by linarith) hα₂ hβ₂ (by push_cast; linarith)
    (by push_cast; linarith) hα₁ hβ₁ (by push_cast; linarith) (by push_cast; linarith)
  simp only [windowMass] at hz
  linarith

end Erdos361.Reciprocal
