module

public import Erdos361.Exact.FinalSixfoldGates
public import Erdos361.UpperBound.Shared.Profile
import all Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Anchors.A6.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The short prefix and its tail above the first switch

The repeated slots bound the short prefix. A heavy tail gives a gap
covering the anchor and all but a short terminal interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The two repeated triples bound the prefix without loss at equality. -/
theorem final_sixfold_windows (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 < s) (hs' : s ≤ 2468 / 5575)
    (ha : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha' : a ≤ 17 / 133) (hm : (5 * s - 1) / 11 ≤ P s) :
    sixfoldDonorFloor a s ≤ P (s - 2 * a) ∧
      P s ≤ a / 2 + windowMass P a s / 2 + P (s - 2 * a) := by
  have hV := Row6.twoTop_le_of_gates hP hd (s := s)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hU := Row6.topMid_le_of_gates hP hd (s := s) (r := (5 * s - 1) / 11 - 1 / 20000)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hV
    (by linarith) (by linarith) (fun h => ⟨by linarith, by linarith⟩)
  have he : P s = windowMass P a s + windowMass P a (s - a) + P (s - 2 * a) := by
    rw [windowMass, windowMass, show s - a - a = s - 2 * a by ring]
    ring
  unfold sixfoldDonorFloor
  constructor <;> linarith

/-- An almost full tail would force too much mass at the anchor. -/
theorem final_sixfold_tail (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 < s) (ha : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (hm : (5 * s - 1) / 11 ≤ P s)
    {q ε v : ℝ} (G : FinalSixfoldGates a s q ε v) :
    P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v := by
  by_contra! hheavy
  unfold sixfoldTailCap at hheavy
  have hv : 0 < v := by linarith [profile_sub_le hP.toIsProfile G.cutoff_le]
  have hleft := (G.heavy.resolve_left hv.ne').1
  have hright := G.gap.resolve_left hv.ne'
  obtain ⟨L, H, hL, hH, hfill⟩ := tail_triple_fill hP.toIsProfile (by linarith [G.cutoff_gt])
    G.cutoff_le (by linarith [G.vacancy_le])
  let u := min s (1 - 3 * q - 3 * v)
  have hu : 10 / 23 ≤ u := le_min (by linarith) (by linarith)
  have hu' : u ≤ s := min_le_left _ _
  have hgap := profile_le_of_reflected_interval hP hL hH
    (hfill.mono fun _ hn z hlo hhi => hn z hlo (by exact_mod_cast hhi))
    (by norm_num) hu (by linarith)
    (by linarith [show u ≤ 1 - 3 * q - 3 * v from min_le_right _ _])
  have hanchor := A6.profile_le_large hP hd (by linarith)
  have hsite := profile_sub_le hP.toIsProfile hu'
  rcases (show u = s ∨ u = 1 - 3 * q - 3 * v from min_choice ..) with h | h <;> linarith

end Erdos361.Reciprocal
