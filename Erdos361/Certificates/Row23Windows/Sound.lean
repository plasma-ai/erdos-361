module

public import Erdos361.Certificates.Row23Windows.Interpolation
public import Erdos361.UpperBound.Rows.Row23.TruncatedCap
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row22.WindowRows
import Erdos361.UpperBound.Rows.Row23.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checked rectangles give the two Row 23 window bounds -/

@[expose] public section

open Filter

namespace Erdos361.Certificates.Row23Windows

open Shared

/-- A checked rectangle certifies the ramp bound at every point in its scope. -/
def Box.Holds (b : Box) (claim : Claim) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → b.Inside s a →
    21 / 50 ≤ s → s ≤ 71 / 168 → 0 < a → a ≤ 3 / 70 →
    (claim = .seven → 17 / 2000 ≤ a) → P s ≤ (5 * s - 1) / 11

private theorem cell_sound {claim : Claim} {b : Box} {w : Witness} (h : cellOK claim b w = true) :
    b.Holds claim := by
  intro U S P s a hP hclass hc hs₀ hs₁ ha ha₁ ha₀
  by_contra! hex
  obtain ⟨hindex, hg⟩ := rectangle_sound hc h
  have h420 := hclass.mono fun _ hn => hn.1
  let τ := top w s a
  have hpre : P (τ - ((w.last : ℝ) + 1) * a) ≤ prefixCost w a (τ - ((w.last : ℝ) + 1) * a) := by
    unfold prefixCost
    split_ifs
    · exact Row22.windowPrefix_le_site hP
    · exact Row23.profile_le_windowLev hP h420 hs₀ hs₁ hex
  have hshell : Row22.windowShell P s τ ≤ shell w s a τ := by
    cases hw : w.layout
    · simp [τ, top, hw, shell, Row22.windowShell]
    · simp only [shell, hw]
      exact (Row22.windowShell_bounds hP).2
    · simp only [shell, hw]
      have h := Row22.windowShell_le_windowMass hP ha.le (hg.shell hw)
      exact h.trans (Row22.window_le_half hP (leastPositive_actualPeriod hP ha) (by linarith only [hs₁, ha]))
  have hpay : P s ≤ cost claim w s a τ := by
    cases claim
    · by_cases hw : w.layout = .unshifted
      · have ht : top w s a = s := by simp [top, hw]
        have hj : 1 ≤ w.last := by simpa [indexOK, hw, Nat.ble_eq] using hindex
        have hbot : 0 ≤ s - (w.last : ℝ) * a := by simpa only [ht] using hg.bottom
        have hbud : 2 * (2 * s - (w.last : ℝ) * a) ≤ 1 + a := by simpa only [ht] using hg.budget
        have h := Row23.profile_le_unshiftedFive w.last hj hP h420 hs₀ hs₁ hex ha ha₁ hbot hbud
          (by linarith only [hbud])
        rw [show (6 / 11 - 7 / 13 : ℝ) = 1 / 143 by norm_num] at h
        simp only [τ, ht] at hpre
        simp only [cost, τ, ht, rate, hw, ite_eq_left, shell, zero_add]
        nlinarith only [h, hpre]
      · have h := Row23.profile_le_staggeredFive w.last hP h420 hs₀ hs₁ hex ha ha₁ hg.bottom hg.budget hshell
        simp only [cost, rate, hw, ite_false, sub_zero]
        nlinarith only [h, hpre]
    · have h := Row23.profile_le_windowsSeven Row23.truncatedRampCap w.last hP hclass hs₀ hs₁ hex
        (ha₀ rfl) ha₁ hg.bottom hg.scope hg.budget (hg.tail rfl) hshell
      simp only [cost, rate]
      nlinarith only [h, hpre]
  exact hex.not_ge (hpay.trans hg.cost)

/-- Two closed scale intervals meeting at the split cover their parent. -/
theorem Box.Holds.joinScale {claim : Claim} {b : Box} {m : NQ}
    (hl : (b.leftScale m).Holds claim) (hr : (b.rightScale m).Holds claim) : b.Holds claim := by
  intro U S P s a hP hclass hc hs₀ hs₁ ha ha₁ ha₀
  rcases le_total a (m.val : ℝ) with h | h
  · exact hl hP hclass ⟨hc.1, hc.2.1, hc.2.2.1, h⟩ hs₀ hs₁ ha ha₁ ha₀
  · exact hr hP hclass ⟨hc.1, hc.2.1, h, hc.2.2.2⟩ hs₀ hs₁ ha ha₁ ha₀

/-- Two closed cutoff intervals meeting at the split cover their parent. -/
theorem Box.Holds.joinCutoff {claim : Claim} {b : Box} {m : NQ}
    (hl : (b.leftCutoff m).Holds claim) (hr : (b.rightCutoff m).Holds claim) : b.Holds claim := by
  intro U S P s a hP hclass hc hs₀ hs₁ ha ha₁ ha₀
  rcases le_total s (m.val : ℝ) with h | h
  · exact hl hP hclass ⟨hc.1, h, hc.2.2⟩ hs₀ hs₁ ha ha₁ ha₀
  · exact hr hP hclass ⟨h, hc.2⟩ hs₀ hs₁ ha ha₁ ha₀

/-- Every point follows a path into a checked leaf, including split endpoints. -/
theorem tree_sound {claim : Claim} {b : Box} {tr : Tree} (h : treeOK claim b tr = true) : b.Holds claim := by
  induction tr generalizing b with
  | leaf w => exact cell_sound h
  | scale k left right ihl ihr =>
    simp only [treeOK, Bool.and_eq_true] at h
    exact Box.Holds.joinScale (b := b) (m := k) (ihl h.1.2) (ihr h.2)
  | cutoff k left right ihl ihr =>
    simp only [treeOK, Bool.and_eq_true] at h
    exact Box.Holds.joinCutoff (b := b) (m := k) (ihl h.1.2) (ihr h.2)

end Erdos361.Certificates.Row23Windows
