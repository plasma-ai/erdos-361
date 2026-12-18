module

public import Erdos361.Certificates.Row23Windows.Values
import Erdos361.Certificates.T7Windows.Sound
import Erdos361.UpperBound.Rows.Row22.WindowInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The window gates and cost throughout a checked rectangle -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

open Row22

def Box.Inside (b : Box) (s a : ℝ) : Prop :=
  (b.sLo.val : ℝ) ≤ s ∧ s ≤ b.sHi.val ∧ (b.aLo.val : ℝ) ≤ a ∧ a ≤ b.aHi.val

private theorem lev_rectangleMix {θ η x₀₀ x₀₁ x₁₀ x₁₁ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    T7.windowLev (rectangleMix θ η x₀₀ x₀₁ x₁₀ x₁₁) ≤
      rectangleMix θ η (T7.windowLev x₀₀) (T7.windowLev x₀₁) (T7.windowLev x₁₀) (T7.windowLev x₁₁) := by
  unfold rectangleMix
  exact (T7.windowLev_mix hθ₀ hθ₁).trans
    (add_le_add (mul_le_mul_of_nonneg_left (T7.windowLev_mix hη₀ hη₁) hθ₀)
      (mul_le_mul_of_nonneg_left (T7.windowLev_mix hη₀ hη₁) (sub_nonneg.mpr hθ₁)))

/-- The four exact comparisons give the physical gates and cost at any point of the cell. -/
theorem rectangle_sound {claim : Claim} {b : Box} {w : Witness} {s a : ℝ}
    (hc : b.Inside s a) (h : cellOK claim b w = true) :
    indexOK claim w = true ∧ Gates claim w s a := by
  simp only [cellOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hindex, h₀₀⟩, h₀₁⟩, h₁₀⟩, h₁₁⟩ := h
  refine ⟨hindex, ?_⟩
  obtain ⟨θ, hθ₀, hθ₁, hs⟩ := T7Windows.exists_mix hc.1 hc.2.1
  obtain ⟨η, hη₀, hη₁, ha⟩ := T7Windows.exists_mix hc.2.2.1 hc.2.2.2
  let s₀ : ℝ := b.sLo.val
  let s₁ : ℝ := b.sHi.val
  let a₀ : ℝ := b.aLo.val
  let a₁ : ℝ := b.aHi.val
  let M := rectangleMix θ η
  let τ := top w s a
  let τ₀₀ := top w s₀ a₀
  let τ₀₁ := top w s₀ a₁
  let τ₁₀ := top w s₁ a₀
  let τ₁₁ := top w s₁ a₁
  have hτ : τ = M τ₀₀ τ₀₁ τ₁₀ τ₁₁ := by
    dsimp only [τ, τ₀₀, τ₀₁, τ₁₀, τ₁₁, M, s₀, s₁, a₀, a₁]
    rw [hs, ha]
    unfold top rectangleMix
    split_ifs <;> ring
  have hG₀₀ : Gates claim w s₀ a₀ := corner_sound h₀₀
  have hG₀₁ : Gates claim w s₀ a₁ := corner_sound h₀₁
  have hG₁₀ : Gates claim w s₁ a₀ := corner_sound h₁₀
  have hG₁₁ : Gates claim w s₁ a₁ := corner_sound h₁₁
  let F (k m n p r x t : ℝ) := k + m * r + n * x + p * t
  have hF (k m n p : ℝ) : F k m n p s a τ =
      M (F k m n p s₀ a₀ τ₀₀) (F k m n p s₀ a₁ τ₀₁)
        (F k m n p s₁ a₀ τ₁₀) (F k m n p s₁ a₁ τ₁₁) := by
    dsimp only [F]
    rw [hτ, hs, ha]
    simp only [M, rectangleMix, s₀, s₁, a₀, a₁]
    ring
  have hgate (k m n p : ℝ) (h₀₀ : F k m n p s₀ a₀ τ₀₀ ≤ 0) (h₀₁ : F k m n p s₀ a₁ τ₀₁ ≤ 0)
      (h₁₀ : F k m n p s₁ a₀ τ₁₀ ≤ 0) (h₁₁ : F k m n p s₁ a₁ τ₁₁ ≤ 0) : F k m n p s a τ ≤ 0 := by
    rw [hF]
    simpa only [M, rectangleMix, mul_zero, add_zero] using rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ h₀₀ h₀₁ h₁₀ h₁₁
  have hbound : cost claim w s a τ ≤ (5 * s - 1) / 11 := by
    have hrate : rate claim w * a =
        M (rate claim w * a₀) (rate claim w * a₁) (rate claim w * a₀) (rate claim w * a₁) := by
      simpa only [F, zero_mul, zero_add, add_zero] using hF 0 0 (rate claim w) 0
    have hshell : shell w s a τ ≤
        M (shell w s₀ a₀ τ₀₀) (shell w s₀ a₁ τ₀₁) (shell w s₁ a₀ τ₁₀) (shell w s₁ a₁ τ₁₁) := by
      cases hw : w.layout
      · simp [shell, hw, M, rectangleMix]
      · simp only [shell, hw]
        have h₁ : s - τ = M (s₀ - τ₀₀) (s₀ - τ₀₁) (s₁ - τ₁₀) (s₁ - τ₁₁) := by
          convert hF 0 1 0 (-1) using 1 <;> simp [F, M, rectangleMix, sub_eq_add_neg]
        rw [h₁]
        exact max_zero_rectangleMix hθ₀ hθ₁ hη₀ hη₁
      · simp only [shell, hw]
        have h₁ : a / 2 = M (a₀ / 2) (a₁ / 2) (a₀ / 2) (a₁ / 2) := by
          convert hF 0 0 (1 / 2) 0 using 1 <;> simp only [F, zero_mul, zero_add, add_zero, M, rectangleMix] <;> ring
        exact h₁.le
    let height (x t : ℝ) := t - ((w.last : ℝ) + 1) * x
    have hpre : prefixCost w a (height a τ) ≤
        M (prefixCost w a₀ (height a₀ τ₀₀)) (prefixCost w a₁ (height a₁ τ₀₁))
          (prefixCost w a₀ (height a₀ τ₁₀)) (prefixCost w a₁ (height a₁ τ₁₁)) := by
      unfold prefixCost
      split_ifs
      · have h₁ : height a τ - a = M (height a₀ τ₀₀ - a₀) (height a₁ τ₀₁ - a₁)
            (height a₀ τ₁₀ - a₀) (height a₁ τ₁₁ - a₁) := by
          convert hF 0 0 (-((w.last : ℝ) + 2)) 1 using 1 <;> simp only [height, F, M, rectangleMix] <;> ring
        rw [h₁]
        exact max_zero_rectangleMix hθ₀ hθ₁ hη₀ hη₁
      · have h₁ : height a τ = M (height a₀ τ₀₀) (height a₁ τ₀₁) (height a₀ τ₁₀) (height a₁ τ₁₁) := by
          convert hF 0 0 (-((w.last : ℝ) + 1)) 1 using 1 <;> simp only [height, F, M, rectangleMix] <;> ring
        rw [h₁]
        exact lev_rectangleMix hθ₀ hθ₁ hη₀ hη₁
    calc
      cost claim w s a τ ≤
          M (shell w s₀ a₀ τ₀₀) (shell w s₀ a₁ τ₀₁) (shell w s₁ a₀ τ₁₀) (shell w s₁ a₁ τ₁₁) +
            rate claim w * a +
            M (prefixCost w a₀ (height a₀ τ₀₀)) (prefixCost w a₁ (height a₁ τ₀₁))
              (prefixCost w a₀ (height a₀ τ₁₀)) (prefixCost w a₁ (height a₁ τ₁₁)) :=
        add_le_add (add_le_add hshell le_rfl) hpre
      _ = M (cost claim w s₀ a₀ τ₀₀) (cost claim w s₀ a₁ τ₀₁)
          (cost claim w s₁ a₀ τ₁₀) (cost claim w s₁ a₁ τ₁₁) := by
        rw [hrate]
        simp only [M, rectangleMix, cost, height]
        ring
      _ ≤ M ((5 * s₀ - 1) / 11) ((5 * s₀ - 1) / 11) ((5 * s₁ - 1) / 11) ((5 * s₁ - 1) / 11) :=
        rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ hG₀₀.cost hG₀₁.cost hG₁₀.cost hG₁₁.cost
      _ = _ := by simp only [M, rectangleMix, s₀, s₁]; rw [hs]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, hbound⟩
  · have h := hgate 0 0 (w.last : ℝ) (-1)
      (by dsimp [F, τ₀₀]; linarith only [hG₀₀.bottom])
      (by dsimp [F, τ₀₁]; linarith only [hG₀₁.bottom])
      (by dsimp [F, τ₁₀]; linarith only [hG₁₀.bottom])
      (by dsimp [F, τ₁₁]; linarith only [hG₁₁.bottom])
    dsimp only [F, τ] at h
    linarith only [h]
  · have h := hgate 0 (-1) (-1) 1
      (by dsimp [F, τ₀₀]; linarith only [hG₀₀.scope])
      (by dsimp [F, τ₀₁]; linarith only [hG₀₁.scope])
      (by dsimp [F, τ₁₀]; linarith only [hG₁₀.scope])
      (by dsimp [F, τ₁₁]; linarith only [hG₁₁.scope])
    dsimp only [F, τ] at h
    linarith only [h]
  · have h := hgate (-1) 0 (-(2 * (w.last : ℝ) + 1)) 4
      (by dsimp [F, τ₀₀]; nlinarith only [hG₀₀.budget])
      (by dsimp [F, τ₀₁]; nlinarith only [hG₀₁.budget])
      (by dsimp [F, τ₁₀]; nlinarith only [hG₁₀.budget])
      (by dsimp [F, τ₁₁]; nlinarith only [hG₁₁.budget])
    dsimp only [F, τ] at h
    nlinarith only [h]
  · intro hc
    have h := hgate (-23 / 50) 0 (-((w.last : ℝ) + 3 / 2)) 2
      (by dsimp [F, τ₀₀]; nlinarith only [hG₀₀.tail hc])
      (by dsimp [F, τ₀₁]; nlinarith only [hG₀₁.tail hc])
      (by dsimp [F, τ₁₀]; nlinarith only [hG₁₀.tail hc])
      (by dsimp [F, τ₁₁]; nlinarith only [hG₁₁.tail hc])
    dsimp only [F, τ] at h
    nlinarith only [h]
  · intro hw
    have h := hgate 0 1 (-1) (-1)
      (by dsimp [F, τ₀₀]; linarith only [hG₀₀.shell hw])
      (by dsimp [F, τ₀₁]; linarith only [hG₀₁.shell hw])
      (by dsimp [F, τ₁₀]; linarith only [hG₁₀.shell hw])
      (by dsimp [F, τ₁₁]; linarith only [hG₁₁.shell hw])
    dsimp only [F, τ] at h
    linarith only [h]

end Erdos361.Certificates.Row23Windows
