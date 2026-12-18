module

public import Erdos361.Certificates.T4Generator.Ledgers
public import Erdos361.UpperBound.Rows.Row19.Assembly
public import Erdos361.UpperBound.Rows.Row19.Ledgers

import Erdos361.UpperBound.Rows.Row19.Paired
import Erdos361.UpperBound.Rows.Row19.PairedSmall
import Erdos361.UpperBound.Rows.Row19.Sixfold
import Erdos361.UpperBound.Rows.Row19.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 19 from the generator rows

The checked ledgers of `Erdos361.Certificates.T4Generator.Ledgers` supply every remaining field
of `PrefixInputs` once the generator rows of their runs hold (`LedgerRows`). -/

@[expose] public section

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- The generator rows of every certified range of the row 19 runs. -/
def LedgerRows : Prop := ∀ r ∈ ledgerRuns, RunRows r

/-- Every rectangle of the ledgers is valid once the generator rows hold. -/
theorem ledgerRect_valid (h : LedgerRows) : ∀ R ∈ ledgerRects, RectValid R := by
  intro R hR
  simp only [ledgerRects, List.mem_append, List.mem_flatMap, List.mem_cons] at hR
  rcases hR with ⟨r, hr, hR⟩ | rfl | hR
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
    have hok := List.all_eq_true.mp ledgerRuns_ok r hr
    simp only [Bool.and_eq_true] at hok
    exact cellRect_valid hok.1 (h r hr) hok.2 hc
  · exact sixfoldRect_valid
  · exact refinedRect_valid (List.all_eq_true.mp refinedRects_ok R hR)

/-- A checked ledger gives the ramp on its target once the generator rows hold. -/
theorem ledger_field (h : LedgerRows) {target : Rect} {slabs : List Slab}
    (hok : ledgerOK ledgerRects target slabs = true) {s : ℝ} (hs₀ : (target.sLo.val : ℝ) ≤ s)
    (hs₁ : s ≤ target.sHi.val) :
    ScaledPrefixBound 420 s (ramp s) target.aLo.val target.aHi.val :=
  ledger_sound hok (ledgerRect_valid h) hs₀ hs₁

/-- A checked range of the ledgers bounds the profile at its cutoff by its benchmark. -/
theorem ledgerRun_scaled (h : LedgerRows) {r : Run} (hr : r ∈ ledgerRuns) :
    ScaledPrefixBound 420 r.cutoff.val r.benchmark.val r.low.val r.high.val := by
  have hok := List.all_eq_true.mp ledgerRuns_ok r hr
  simp only [Bool.and_eq_true] at hok
  exact scaled_of_run hok.1 (h r hr)

/-- The left collar at `2/9 + 11/200000`: two ranges of its run, the repair run, and the
sixfold range above `49/500`. -/
theorem leftAnchor_of_ledgerRows (h : LedgerRows) :
    ScaledPrefixBound 420 leftCollarEnd (1 / 30) ledgerStart (1 / 10) := by
  have h₀ := ledgerRun_scaled h (r := leftCollar0) (by simp [ledgerRuns])
  have h₁ := ledgerRun_scaled h (r := leftCollar1) (by simp [ledgerRuns])
  have h₂ := ledgerRun_scaled h (r := leftCollarRepair0) (by simp [ledgerRuns])
  have h₃ := scaled_sixfold (s := leftCollarEnd) (by norm_num [leftCollarEnd])
    (by norm_num [leftCollarEnd])
  simp only [leftCollar0, leftCollar1, leftCollarRepair0, NQ.val, NQ.den] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have hC : leftCollarEnd = 400099 / 1800000 := by norm_num [leftCollarEnd]
  rw [hC] at h₃ ⊢
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  simp only [ledgerStart] at ha₀
  rcases le_or_gt a (5201287 / 115200000) with ha | ha
  · exact ⟨_, _, ha₀, ha, h₀⟩
  rcases le_or_gt a (4401089 / 96000000) with ha' | ha'
  · exact ⟨_, _, ha.le, ha', h₂⟩
  rcases le_or_gt a (8500099 / 86400000) with ha'' | ha''
  · exact ⟨_, _, ha'.le, ha'', h₁⟩
  · exact ⟨_, _, by linarith, ha₁, h₃⟩

/-- The anchor at `5/22`. -/
theorem middleAnchor_of_ledgerRows (h : LedgerRows) :
    ScaledPrefixBound 420 (5 / 22) (ramp (5 / 22) - 1 / 2500) ledgerStart (2 / 25) := by
  have h₀ := ledgerRun_scaled h (r := anchor5220) (by simp [ledgerRuns])
  simp only [anchor5220, NQ.val, NQ.den] at h₀
  norm_num [ramp, ledgerStart] at h₀ ⊢
  exact h₀

/-- **Row 19 inputs.** The generator rows of the ledger runs supply every scale-restricted bound
of the row 19 cover. -/
theorem prefixInputs_of_ledgerRows (h : LedgerRows) : PrefixInputs where
  small _ hs hs' := scaled_small hs hs'
  pairedSmall _ hs hs' := scaled_pairedSmall hs hs'
  paired _ hs hs' := scaled_paired hs hs'
  leftAnchor := leftAnchor_of_ledgerRows h
  first s hs hs' := by
    have hf := ledger_field h first_ok (s := s)
      (by norm_num [firstTarget, NQ.val, NQ.den, leftCollarEnd] at hs ⊢; linarith)
      (by norm_num [firstTarget, NQ.val, NQ.den, middleCollarStart] at hs' ⊢; linarith)
    norm_num [firstTarget, NQ.val, NQ.den] at hf
    simpa [ledgerStart] using hf
  leftHigh s hs hs' := by
    have hf := ledger_field h leftHigh_ok (s := s)
      (by norm_num [leftHighTarget, NQ.val, NQ.den]; linarith)
      (by norm_num [leftHighTarget, NQ.val, NQ.den]; linarith)
    norm_num [leftHighTarget, NQ.val, NQ.den] at hf
    exact hf
  middleAnchor := middleAnchor_of_ledgerRows h
  collarHigh s hs hs' := by
    have hf := ledger_field h collarHigh_ok (s := s)
      (by norm_num [collarHighTarget, NQ.val, NQ.den]; linarith)
      (by norm_num [collarHighTarget, NQ.val, NQ.den]; linarith)
    norm_num [collarHighTarget, NQ.val, NQ.den] at hf
    exact hf
  middleLow s hs hs' := by
    have hf := ledger_field h middleLow_ok (s := s)
      (by norm_num [middleLowTarget, NQ.val, NQ.den]; linarith)
      (by norm_num [middleLowTarget, NQ.val, NQ.den]; linarith)
    norm_num [middleLowTarget, NQ.val, NQ.den] at hf
    simpa [ledgerStart] using hf
  middleHigh s hs hs' := by
    have hf := ledger_field h middleHigh_ok (s := s)
      (by norm_num [middleHighTarget, NQ.val, NQ.den]; linarith)
      (by norm_num [middleHighTarget, NQ.val, NQ.den]; linarith)
    norm_num [middleHighTarget, NQ.val, NQ.den] at hf
    exact hf
  rightLow s hs hs' := by
    have hf := ledger_field h rightLow_ok (s := s)
      (by norm_num [rightLowTarget, NQ.val, NQ.den]; linarith)
      (by norm_num [rightLowTarget, NQ.val, NQ.den]; linarith)
    norm_num [rightLowTarget, NQ.val, NQ.den] at hf
    simpa [ledgerStart] using hf
  rightHigh s hs hs' := by
    have hf := ledger_field h rightHigh_ok (s := s)
      (by norm_num [rightHighTarget, NQ.val, NQ.den]; linarith)
      (by norm_num [rightHighTarget, NQ.val, NQ.den]; linarith)
    norm_num [rightHighTarget, NQ.val, NQ.den] at hf
    exact hf

/-- **Row 19 from the generator rows.** -/
theorem holds_of_ledgerRows (h : LedgerRows) :
    (⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩ : MiddleRow).Holds :=
  holds_of_inputs (prefixInputs_of_ledgerRows h)

end Erdos361.Row19
