module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.Exact.FifthProfileTopsPeriodicDual
import all Erdos361.UpperBound.Outer.LowBands.Band5Dividing
import Erdos361.UpperBound.Outer.LowBands.Band5OnsetPhysical
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Excluding a majority at the dividing quotient of order twelve -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense (Support labelList)
open Certificates.Band5Onset (u)
open Certificates.Band5Dividing (Physical)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {d : ℕ} {q : ZMod d}

theorem fifth_profile_tops_periodic_twelve (D : FifthProfileData U S P a s) (ha : a ≤ 5 / 42)
    (hc : Band5ShiftedCase U S d 12 q) (hlt : 12 < d) {r : ZMod 12}
    (hmajor : ∀ᶠ n : ℕ in U, leastPositive (S n) / 12 <
      2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊(4 / 21 : ℝ) * n⌋₊ r).card) :
    False := by
  have hu : 0 ≤ u := by norm_num [u]
  have hdiv := hc.row.mono fun _ h => h.1
  have hx := D.hx.and hdiv
  have hfib := D.hx.and (hdiv.and hmajor)
  have hmiss := eventually_not_wordSum_of_halfFull D.hP hu (k := 3)
    (by norm_num : 0 < 12) (by norm_num [u]) hfib
  have hb := D.hd.mono fun n h =>
    (ZMod.natCast_eq_zero_iff n 12).mpr ((by decide : 12 ∣ 420).trans h)
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U fun n => rowResidues (S n) 12 ⌊u * n⌋₊
  obtain ⟨n, hcard, ⟨-, -, hS, -⟩, hW, hAn, hbn⟩ :=
    (hmajor.and (hc.row.and (hmiss.and (hA.and hb)))).exists
  change Support 12 3 (rowResidues (S n) 12 ⌊u * n⌋₊) at hS
  rw [hAn] at hS
  rw [hAn, hbn, zero_sub] at hW
  change leastPositive (S n) / 12 <
    2 * (windowFiber (S n) (leastPositive (S n)) 12 ⌊u * n⌋₊ r).card at hcard
  have hrn : r ∈ rowResidues (S n) 12 ⌊u * n⌋₊ := by
    apply mem_rowResidues_of_windowFiber (x := leastPositive (S n))
    omega
  have hr : r ∈ A := hAn ▸ hrn
  have hr0 : r ≠ 0 := fun h => hW ⟨[], by simp, by simp, by simp [h]⟩
  obtain ⟨μ, z, hL, hZ, hz⟩ := exists_band5_labelOnsets D.hP hu hA hx ⟨r, hr, hr0⟩
  let σ : ZMod 12 ≃+ ZMod 12 := AddEquiv.refl _
  have hlabels : band5Labels A σ = 0 :: labelList A := by
    simpa [σ] using band5Labels_eq_labelList σ hS.zero_mem
  have hbase := band5_onset_physical_of_profile (σ := σ) (b := 0) (c := 0) (r := r)
    (by simp [σ]) D.hP ha hL hZ hz hS.zero_mem hA hb hfib
    (fun j hj hj' => hc.sparse j hj (hj'.trans hlt))
  have hp : Physical 12 r.val (band5Labels A σ) a
      (fun j => μ (j : ZMod 12)) (fun j => z (j : ZMod 12)) := by
    refine ⟨by simpa [σ] using hbase, ?_⟩
    intro i hi h j hh hhit hspan
    exact band5_dividing_spanCaps D.hP ha hL hZ hA hdiv hb hi hh hhit hspan
  rw [hlabels] at hp
  have hsum := FifthDividing.strict_sum hS hr hW hp
  rw [← hlabels] at hsum
  have hprofile := sum_band5Labels D.hP.toIsProfile hL hA σ
  rw [show ((band5Labels A σ).map fun j : ℕ => μ (j : ZMod 12)).sum = 12 * P u by
    simpa [σ] using hprofile] at hsum
  exact D.hj.not_gt (show P u < 1 / 42 by linarith)

end Erdos361.Reciprocal
