module

public import Erdos361.Exact.FinalControl
import Erdos361.Exact.FinalThirteenDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Which of the five shapes can be competitive at a given cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A limiting alternative includes all the arithmetic conditions
needed by its local counting argument. -/
def FinalShapes (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (s : ℝ) : Prop :=
  ((∀ᶠ n in U, if 11 ∣ n then s ≤ 37 / 84 else s ≤ 61 / 140) ∧
    P (1 / 7) - P (1 / 8) = 1 / 56) ∨
  ((∀ᶠ n in U, 11 ∣ n) ∧ 37 / 84 ≤ s ∧ P (1 / 9) - P (1 / 10) = 1 / 90) ∨
  ((∀ᶠ n in U, 11 ∣ n) ∧ 37 / 84 ≤ s ∧ P s - P (1 / 3) = s - 1 / 3) ∨
  ((∀ᶠ n in U, ¬ 11 ∣ n) ∧ 61 / 140 ≤ s ∧
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s) ∨
  ((∀ᶠ n in U, 11 ∣ n ∧ ¬ 13 ∣ n) ∧ s = 37 / 84 ∧
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {q : ℕ}

private theorem final_shapes_eleven (hc : FinalClassification s q)
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hP : StandingProfile U S P a)
    (hq : ∀ᶠ n in U, q ∣ n) (he : ∀ᶠ n in U, ¬ 11 ∣ n)
    (hm : max (3 / 28) ((5 * s - 1) / 11) ≤ P s) :
    P s = max (3 / 28) ((5 * s - 1) / 11) ∧ FinalShapes U S P s := by
  have hd : ∀ᶠ n in U, 420 ∣ n := hq.mono fun _ hn => hc.dvd.trans hn
  rcases lt_trichotomy s (61 / 140) with hs | rfl | hs
  · rw [max_eq_left (by linarith)] at hm ⊢
    obtain ⟨h, h₁⟩ := final_eleven_left hP hd (hc.eleven hP (hq.and he) hs.le) hl hs hm
    exact ⟨h, Or.inl ⟨he.mono fun _ hn => by simpa [hn] using hs.le, h₁⟩⟩
  · norm_num at hm ⊢
    have h : P (61 / 140) = 3 / 28 := by
      linarith [final_eleven_bound hP hd le_rfl (by norm_num)]
    refine ⟨h, ?_⟩
    rcases hc.eleven hP (hq.and he) le_rfl h with h₁ | h₁
    · exact Or.inl ⟨he.mono fun _ hn => by simp [hn], h₁⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he, le_rfl, h₁⟩)))
  · rw [max_eq_right (by linarith)] at hm ⊢
    obtain ⟨h, h₁⟩ := final_eleven_right hP hd hs hu.le hm
    exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨he, hs.le, hc.ramp hP (hq.and he) hs h h₁⟩)))⟩

private theorem final_shapes_thirteen (hc : FinalClassification s q)
    (hl : 3 / 7 < s) (hu : s < 4 / 9) (hP : StandingProfile U S P a)
    (hq : ∀ᶠ n in U, q ∣ n) (he : ∀ᶠ n in U, 11 ∣ n)
    (hm : max (3 / 28) (s - 1 / 3) ≤ P s) :
    P s = max (3 / 28) (s - 1 / 3) ∧ FinalShapes U S P s := by
  have hd : ∀ᶠ n in U, 420 ∣ n := hq.mono fun _ hn => hc.dvd.trans hn
  have h₀ : ∀ᶠ n in U, 4620 ∣ n := by
    filter_upwards [hd, he] with n hd he
    omega
  have hc' := hc.thirteen hP h₀
  rcases lt_trichotomy s (37 / 84) with hs | rfl | hs
  · rw [max_eq_left (by linarith)] at hm ⊢
    obtain ⟨h, h₁⟩ := final_thirteen_left hP h₀ hc' hl hs hm
    exact ⟨h, Or.inl ⟨he.mono fun _ hn => by simpa [hn] using hs.le, h₁⟩⟩
  · norm_num at hm ⊢
    have h := le_antisymm (final_thirteen_bound hP h₀) hm
    refine ⟨h, ?_⟩
    rcases hc' h with h₁ | h₁ | h₁ | ⟨μ, lam, hL, hz⟩
    · exact Or.inl ⟨he.mono fun _ hn => by simp [hn], h₁⟩
    · exact Or.inr (Or.inl ⟨he, le_rfl, h₁⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨he, le_rfl, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨he.and (final_thirteen_not_dvd hP hL hz), rfl, μ, lam, hL, hz⟩)))
  · rw [max_eq_right (by linarith)] at hm ⊢
    obtain ⟨h, h₁ | h₁⟩ := final_thirteen_right hP h₀ hc' hs hu.le hm
    · exact ⟨h, Or.inr (Or.inl ⟨he, hs.le, h₁⟩)⟩
    · exact ⟨h, Or.inr (Or.inr (Or.inl ⟨he, hs.le, by linarith⟩))⟩

/-- Exact profile mass and all compatible shapes, including both ties. -/
theorem final_shapes (hc : FinalClassification s q) (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hP : StandingProfile U S P a) (hq : ∀ᶠ n in U, q ∣ n)
    {m : ℝ} (he : ∀ᶠ n in U, finalMass s n = m) (hm : m ≤ P s) :
    P s = m ∧ FinalShapes U S P s := by
  by_cases h : ∀ᶠ n in U, 11 ∣ n
  · obtain ⟨n, hn, heq⟩ := (h.and he).exists
    rw [finalMass, ite_eq_left hn] at heq
    subst m
    exact final_shapes_thirteen hc hl hu hP hq h hm
  · have h' := Ultrafilter.eventually_not.mpr h
    obtain ⟨n, hn, heq⟩ := (h'.and he).exists
    rw [finalMass, ite_eq_right hn] at heq
    subst m
    exact final_shapes_eleven hc hl hu hP hq h' hm

end Erdos361.Reciprocal
