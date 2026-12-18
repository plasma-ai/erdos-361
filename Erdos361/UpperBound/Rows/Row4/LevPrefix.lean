module

public import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.Certificates.T7Ceilings.Cover
import Erdos361.UpperBound.Rows.T7.Ceilings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The Lev prefix on multiples of 4620

Under excess at `23/60`, the duals certify ceilings `7/20` at orders eight and nine and `2/15`
at order thirteen at every least scale. The target itself rules out a zero-label tail at order
eleven. These ceilings give the Lev prefix rows of the 93 small-scale window cells. -/

@[expose] public section

open Filter

namespace Erdos361.Row4

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Under excess at `23/60`, the zero-label ceilings of orders eight, nine and thirteen
hold on targets divisible by `420` at every least scale. -/
theorem not_zeroTail (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) {e : ℕ} {C : ℝ}
    (heC : e = 8 ∧ C = 7 / 20 ∨ e = 9 ∧ C = 7 / 20 ∨ e = 13 ∧ C = 2 / 15) :
    ¬ LabelTail U S e 0 C := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  refine T7.not_labelTail_zero_of_packing hP h420 hH (by linarith : (23 / 60 : ℝ) - a ≤ 46 / 120)
    (heC.imp id (Or.imp id Or.inr)) ?_
  intro b _ heb μ hμ hrows
  refine Certificates.T7Ceilings.smallCeilings_bound ?_ hμ hrows
  exact heb.imp id (Or.imp id (fun h => h.resolve_left fun h' => by omega))

/-- **The Lev prefix of Row 4.** Under excess at `23/60` on multiples of `4620`,
the physical prefix at every positive height satisfies the Lev row of the window cells. -/
theorem levPrefix_le (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) {t : ℝ} (ht : 0 < t) :
    P t ≤ T7.levPrefix (7 / 20) (7 / 20) (2 / 15) t := by
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have h₁₁ : ¬ LabelTail U S 11 0 (7 / 30) := by
    intro htail
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = 0 := h4620.mono fun n hn =>
      (ZMod.natCast_eq_zero_iff n 11).mpr ((by norm_num : 11 ∣ 4620).trans hn)
    have h := one_le_of_labelTail_target hP hb htail
    norm_num at h
  exact T7.levPrefix_le hP h420 ht (by norm_num) (by norm_num) (by norm_num)
    (not_zeroTail hP h420 hH (Or.inl ⟨rfl, rfl⟩))
    (not_zeroTail hP h420 hH (Or.inr (Or.inl ⟨rfl, rfl⟩))) h₁₁
    (not_zeroTail hP h420 hH (Or.inr (Or.inr ⟨rfl, rfl⟩)))

end Erdos361.Row4
