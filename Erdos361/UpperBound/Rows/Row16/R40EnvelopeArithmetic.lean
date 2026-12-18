module

public import Erdos361.UpperBound.Rows.Row16.R40Envelope
public import Erdos361.Certificates.Row16R40Envelope.Sound
import Mathlib.Tactic.Linarith

/-! # Application of a rational R40 occupancy envelope -/

@[expose] public section

open Filter

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Envelope

/-- The certified occupancy score bounds the physical profile when every quotient
that can miss the actual target is also included in the normalized score. -/
theorem r40_profile_le_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e k m b' : ℕ} {b : ZMod e} {T : Finset (ZMod e)} {u B : NQ}
    (hP : StandingProfile U S P a) (he : 0 < e) (hm : 0 < m)
    (hs : 0 ≤ s) (hH : 0 ≤ H) (hsu : s ≤ (u.val : ℝ))
    (huB : (u.val : ℝ) ≤ B.val) (hB : (B.val : ℝ) ≤ 1 - H)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hT : e - k ≤ T.card)
    (htail : ∀ r ∈ T, LabelTail U S e r H)
    (hTarget : ∀ f : ℕ, 0 < f → f ∣ e → f ≤ k → (∀ᶠ n in U, ¬ (e / f) ∣ n) →
      ¬ (e / f) ∣ b') :
    (e : ℝ) * P s ≤ (score e b' k m u B).val := by
  rw [cast_score]
  apply r40_profile_le_cutoffRectangles hP he hs hH hb hT₀ hT htail
    (fun j => ((point u B m j).val : ℝ)) (point_mono u B m)
    (by simp [cast_point]) (hsu.trans_eq (point_last hm huB).symm)
    (word m) (fun j => occupancy e b' k (word m j))
    (fun j _ => (by decide : 0 < 1).trans_le (le_max_left _ _))
    (fun j _ => (point_budget u B m j).trans hB)
  intro j _ f hf hfe hfk hno
  exact term_le_occupancy hf hfe hfk (hTarget f hf hfe hfk hno)

end Erdos361.Row16
