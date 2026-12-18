module

public import Erdos361.Exact.FinalElevenHighGates
public import Erdos361.UpperBound.Shared.Profile
import all Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Rows.Row23.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The short prefix and its tail at the first switch

Use a smaller benchmark for the repeated slots. A heavy tail would give
a reflected gap starting before three sevenths, contradicting Row 23.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The two repeated triples bound the prefix without loss at equality. -/
theorem final_eleven_high_windows (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) (hs : s = 61 / 140) (hm : P s = 3 / 28) :
    1 / 7 - a ≤ P (s - 2 * a) ∧ P s ≤ a / 2 + windowMass P a s / 2 + P (s - 2 * a) := by
  have hV := Row6.twoTop_le_of_gates hP hd (s := s)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hU := Row6.topMid_le_of_gates hP hd (s := s) (r := 3 / 28 - 1 / 20000)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hV
    (by linarith) (by linarith) (fun h => ⟨by linarith, by linarith⟩)
  have he : P s = windowMass P a s + windowMass P a (s - a) + P (s - 2 * a) := by
    rw [windowMass, windowMass, show s - a - a = s - 2 * a by ring]
    ring
  constructor <;> linarith

/-- An almost full tail forces too much mass strictly before three sevenths. -/
theorem final_eleven_high_tail (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (hs : s = 61 / 140) (hm : P s = 3 / 28)
    {q ε v : ℝ} (G : FinalElevenGates a s q ε v) :
    P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v := by
  by_contra! hheavy
  unfold sixfoldTailCap at hheavy
  have hv : 0 < v := by linarith [profile_sub_le hP.toIsProfile G.cutoff_le]
  obtain ⟨hleft, hright⟩ := G.gap.resolve_left hv.ne'
  obtain ⟨L, H, hL, hH, hfill⟩ := tail_triple_fill hP.toIsProfile (by linarith [G.cutoff_gt])
    G.cutoff_le (by linarith [G.vacancy_le])
  let u := max (71 / 168) (1 - 3 * (s - 2 * a) + 3 * v)
  have hu : 71 / 168 ≤ u := le_max_left _ _
  have hu' : u < 3 / 7 := max_lt (by norm_num) hleft
  have hgap := profile_le_of_reflected_interval hP hL hH
    (hfill.mono fun _ hn z hlo hhi => hn z hlo (by exact_mod_cast hhi))
    (by linarith : 0 ≤ u) (by linarith : u ≤ s)
    (by linarith [show 1 - 3 * (s - 2 * a) + 3 * v ≤ u from le_max_right _ _])
    (by linarith)
  have hrow := Row23.profile_le_high hP hd (by linarith) (by norm_num) le_rfl
  linarith [profile_sub_le hP.toIsProfile hu]

end Erdos361.Reciprocal
