module

public import Erdos361.Exact.FifthsBridgeSound
public import Erdos361.Exact.FifthsBridgePair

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

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Row5Mid Certificates.Row6Mid.Fifths


/-- The six tilings cover the five signed-phase ranges. -/
theorem fifths_bridge_phase {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hm : P (59 / 140) = 1 / 10)
    (hscale : (223 / 5000 ≤ a ∧ a ≤ 23 / 500) ∨ (999 / 20000 ≤ a ∧ a ≤ 517 / 10000) ∨
      (333 / 5000 ≤ a ∧ a ≤ 143 / 2000) ∨ (2 / 25 ≤ a ∧ a ≤ 429 / 5000) ∨
      (58 / 625 ≤ a ∧ a ≤ 953 / 10000)) : False := by
  have ha' : 3 / 70 < a := by rcases hscale with h | h | h | h | h <;> linarith only [h.1]
  have ha : 0 < a := by linarith
  have hcaps : Row6Mid.ShortCaps U S P := fun _ _ hy _ =>
    fifths_bridge_fixed_pair hP h420 hm (Or.inl ha') hy
  have hleast := Row5.pairCap_of_halfBudget hP.toIsProfile ha.le
    (fifths_bridge_fixed_pair hP h420 hm (Or.inl ha') (leastPositive_actualPeriod hP ha))
  have hrows {g : T7Phase.Group} {c : Row6Mid.Cell}
      (hc : c.okAt phaseCutoff phaseBound g = true) :
      ∀ r ∈ c.rows, r.1.okAt phaseCutoff g c = true := by
    simp only [Row6Mid.Cell.okAt, Bool.and_eq_true, List.all_eq_true] at hc
    exact hc.1.1.1.1.1.1
  have tile {lo hi : NQ} {tq dq : Option ℕ} {cells : List (T7Phase.Group × Row6Mid.Cell)}
      (ht : Row6Mid.TilingAt phaseCutoff phaseBound lo hi tq dq cells)
      (hs : cells.all strictCost = true)
      (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ))
      (hT : ∀ q, tq = some q → NoSaturatedTriple P a (phaseCutoff.val : ℝ) q)
      (hD : ∀ q, dq = some q → ¬ NoSaturatedTriple P a (phaseCutoff.val : ℝ) q) :
      False := by
    exact Row6Mid.Fifths.strict hP hcaps h420 ht hs hm hlo hhi fun g c hg hc hctq hcdq hglo hghi r hr =>
        signedWindowRow_holds hP h420 ha hleast (fun q hq => hT q (hctq.symm.trans hq))
          (fun q hq => hD q (hcdq.symm.trans hq)) hg hglo hghi (hrows hc r hr)
  have plain : ∀ q, (none : Option ℕ) = some q → NoSaturatedTriple P a (phaseCutoff.val : ℝ) q :=
    fun _ h => nomatch h
  have plain' : ∀ q, (none : Option ℕ) = some q → ¬ NoSaturatedTriple P a (phaseCutoff.val : ℝ) q :=
    fun _ h => nomatch h
  rcases hscale with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact tile tiling_low1_ok tiling_low1_strict (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · exact tile tiling_low2_ok tiling_low2_strict (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · exact tile tiling_low3_ok tiling_low3_strict (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · exact tile tiling_bandA_ok tiling_bandA_strict (by simpa [NQ.val, NQ.den] using hlo)
      (by simpa [NQ.val, NQ.den] using hhi) plain plain'
  · by_cases h : NoSaturatedTriple P a (phaseCutoff.val : ℝ) 2
    · exact tile tiling_bandBT2_ok tiling_bandBT2_strict (by simpa [NQ.val, NQ.den] using hlo)
        (by simpa [NQ.val, NQ.den] using hhi) (fun _ hq => by cases hq; exact h) plain'
    · exact tile tiling_bandBD2_ok tiling_bandBD2_strict (by simpa [NQ.val, NQ.den] using hlo)
        (by simpa [NQ.val, NQ.den] using hhi) plain (fun _ hq => by cases hq; exact h)

end Erdos361.Reciprocal
