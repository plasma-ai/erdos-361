module

public import Erdos361.UpperBound.Rows.Row5.SmallWindows
import Erdos361.Certificates.Row5Mid.bandA
import Erdos361.Certificates.Row5Mid.bandBD2
import Erdos361.Certificates.Row5Mid.bandBT2
import Erdos361.Certificates.Row5Mid.low1
import Erdos361.Certificates.Row5Mid.low2
import Erdos361.Certificates.Row5Mid.low3
import Erdos361.UpperBound.General.SignedWindowRows
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The signed-phase window cells at the Row 5 cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Row5

open Shared Certificates Certificates.Row5Mid

private theorem phaseCutoff_val : (phaseCutoff.val : ℝ) = 59 / 140 := by norm_num [phaseCutoff, NQ.val, NQ.den]

private theorem phaseBound_val : (phaseBound.val : ℝ) = 1 / 10 := by norm_num [phaseBound, NQ.val, NQ.den]

/-- The six tilings cover the five signed-phase ranges. -/
theorem middleBounds : MiddleBounds := by
  constructor
  intro U S P a hP h420 hcap hscale
  have ha : 0 < a := by rcases hscale with h | h | h | h | h <;> linarith only [h.1]
  have hcaps : Row6Mid.ShortCaps U S P := by
    intro y Y hy _ u v hu hv hb
    have h := hcap hy u v hu hv
    rw [max_eq_left (by linarith only [hb]), add_zero] at h
    exact h
  have hleast := hcap (leastPositive_actualPeriod hP ha)
  have hrows {g : T7Phase.Group} {c : Row6Mid.Cell}
      (hc : c.okAt phaseCutoff phaseBound g = true) :
      ∀ r ∈ c.rows, r.1.okAt phaseCutoff g c = true := by
    simp only [Row6Mid.Cell.okAt, Bool.and_eq_true, List.all_eq_true] at hc
    exact hc.1.1.1.1.1.1
  have tile {lo hi : NQ} {tq dq : Option ℕ} {cells : List (T7Phase.Group × Row6Mid.Cell)}
      (ht : Row6Mid.TilingAt phaseCutoff phaseBound lo hi tq dq cells)
      (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ))
      (hT : ∀ q, tq = some q → NoSaturatedTriple P a (phaseCutoff.val : ℝ) q)
      (hD : ∀ q, dq = some q → ¬ NoSaturatedTriple P a (phaseCutoff.val : ℝ) q) :
      P (59 / 140) ≤ 1 / 10 := by
    have h := Row6Mid.Tiling.soundAt hP hcaps h420
      (by norm_num [phaseCutoff_val]) (by norm_num [phaseCutoff_val])
      (by norm_num [phaseBound_val]) (by norm_num [phaseCutoff_val, phaseBound_val])
      ht hlo hhi fun g c hg hc hctq hcdq hglo hghi r hr =>
        signedWindowRow_holds hP h420 ha hleast (fun q hq => hT q (hctq.symm.trans hq))
          (fun q hq => hD q (hcdq.symm.trans hq)) hg hglo hghi (hrows hc r hr)
    simpa only [phaseCutoff_val, phaseBound_val] using h
  have plain : ∀ q, (none : Option ℕ) = some q → NoSaturatedTriple P a (phaseCutoff.val : ℝ) q :=
    fun _ h => nomatch h
  have plain' : ∀ q, (none : Option ℕ) = some q → ¬ NoSaturatedTriple P a (phaseCutoff.val : ℝ) q :=
    fun _ h => nomatch h
  rcases hscale with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact tile tiling_low1_ok (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · exact tile tiling_low2_ok (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · exact tile tiling_low3_ok (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · exact tile tiling_bandA_ok (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · by_cases h : NoSaturatedTriple P a (phaseCutoff.val : ℝ) 2
    · exact tile tiling_bandBT2_ok (by simpa [NQ.val, NQ.den] using hlo)
        (by simpa [NQ.val, NQ.den] using hhi) (fun _ hq => by cases hq; exact h) plain'
    · exact tile tiling_bandBD2_ok (by simpa [NQ.val, NQ.den] using hlo)
        (by simpa [NQ.val, NQ.den] using hhi) plain (fun _ hq => by cases hq; exact h)

/-- The fixed-cutoff row. -/
theorem holds : (⟨4620, 59 / 140, 59 / 140, 0, 1 / 10⟩ : MiddleRow).Holds :=
  holds_of_middle_bounds middleBounds

end Erdos361.Row5
