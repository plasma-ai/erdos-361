module

public import Erdos361.Exact.FourthProfileElevenTree
import Erdos361.Exact.FourthProfileElevenRuns
import Erdos361.Exact.FourthProfileElevenTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The four strict cutoff comparisons in the order-eleven ledger -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.T4Generator

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Each of the four endpoint runs admits the same benchmark reduction. -/
private theorem fourth_eleven_run {r : Run}
    (hr : r ∈ [leftCollar0, leftCollar1, leftCollarRepair0, middle10]) :
    r ∈ ledgerRuns ∧ NQ.lt (reducedRun r).benchmark r.benchmark = true ∧
    runOK (reducedRun r) = true ∧ ∃ dss, runDonorsOK (reducedRun r) dss = true := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by simp [ledgerRuns], by decide +kernel, leftCollar0_reduced_ok,
      _, leftCollar0_reduced_donorsOK⟩
  · exact ⟨by simp [ledgerRuns], by decide +kernel, leftCollar1_reduced_ok,
      _, leftCollar1_reduced_donorsOK⟩
  · exact ⟨by simp [ledgerRuns], by decide +kernel, leftCollarRepair0_reduced_ok,
      _, leftCollarRepair0_reduced_donorsOK⟩
  · exact ⟨by simp [ledgerRuns], by decide +kernel, middle10_reduced_ok,
      _, middle10_reduced_donorsOK⟩

/-- At either end of a collar, equality in the original estimate
would still satisfy the top and block hypotheses of the reduced run. -/
theorem fourth_eleven_strict (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (r : Run) (hr : r ∈ [leftCollar0, leftCollar1, leftCollarRepair0, middle10])
    (ha : (r.low.val : ℝ) ≤ a) (hb : a ≤ r.high.val) :
    P r.cutoff.val < r.benchmark.val := by
  by_contra! h
  obtain ⟨hmem, hlt, hok, hdon⟩ := fourth_eleven_run hr
  exact h.not_gt ((fourth_eleven_tree hP hS hmem ha hb hok hdon
    (fun {_} hc hlo hhi {_} hrow hf => fourth_eleven_top hr hP hS h hc hlo hhi hrow hf)).trans_lt
      (by exact_mod_cast (NQ.lt_iff _ _).mp hlt))

/-- The upper bound on the entire order-eleven ramp. -/
theorem fourth_eleven_bound (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 2 / 9 ≤ s) (hr : s ≤ 19 / 80) :
    P s ≤ (3 * s - 3 / 10) / 11 := by
  have hrow := Row19.holds s (by norm_num; exact hl) (by norm_num; exact hr)
  have h := Shared.profileLeOfThreshold U S P 420 s _ hP.toIsProfile (by linarith)
    ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at h
  linarith

end Erdos361.Reciprocal
