module

public import Erdos361.Exact.NinthsData
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # A full terminal interval at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- If the first window reaches a full interval, a triple cannot saturate.
The other two supports both contain zero, so saturation would leave at
least one residue class missing throughout that interval. -/
private theorem ninths_full_triple (D : NinthsData U S P a) (ha : 0 < a)
    {u v t w : ℝ} (hu : 0 ≤ u) (huv : u < v) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hsum : v + t + w ≤ 1 + a) (hfull : P v - P u = v - u) :
    windowMass P a v + windowMass P a t + windowMass P a w ≤ a := by
  classical
  by_contra! hgt
  have hP := D.hP
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  let tv : Fin 3 → ℝ := ![v, t, w]
  have htv (i : Fin 3) : 0 ≤ tv i := by
    fin_cases i <;> simp [tv] <;> linarith
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) htv (by simpa [tv, Fin.sum_univ_three] using hsum)
  obtain ⟨e, b, A, θ, -, -, -, hev, -, ⟨hA0, hAcard, -, -⟩, -, -, -⟩ :=
    T3.saturatedTriple 210 U S P a _ a
      (windowMass P a v + windowMass P a t + windowMass P a w - a) tv T hP
      (D.hS.mono fun _ h => h.1) hx hTlim hbudget (fun i j h => Eventually.of_forall (hnest i j h))
      (by simp [tv, Fin.sum_univ_three]) (by linarith)
  have hcard : ((A 0).card : ℝ) < e := by
    have h₁ := Finset.card_pos.mpr ⟨0, hA0 1⟩
    have h₂ := Finset.card_pos.mpr ⟨0, hA0 2⟩
    rw [Fin.sum_univ_three] at hAcard
    exact_mod_cast (by omega : (A 0).card < e)
  -- Stop halfway along the interval to stay inside the trimmed first slot.
  set r := (u + v) / 2 with hrdef
  have hr : 0 ≤ r := by linarith
  have hT := hTlim 0
  simp [tv] at hT
  have hshell := T3.mul_shell_le_of_classes hP hu (show u ≤ r by linarith)
    (fun _ => A 0) (Eventually.of_forall fun _ => le_rfl) (by
      filter_upwards [hev, hT.eventually (lt_mem_nhds (show r < v by linarith)),
        hl (eventually_gt_atTop 0)] with n hn hTn hn0
      obtain ⟨hey, -, hrow, -⟩ := hn
      intro z hz _ hzτ
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hzT : z ≤ T 0 n := by
        have h₁ : (z : ℝ) ≤ r * n :=
          (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hr hn'.le))
        have h₂ : r * n < T 0 n := by rwa [lt_div_iff₀ hn'] at hTn
        exact_mod_cast (h₁.trans h₂.le)
      rw [← hrow 0, ← ZMod.cast_natCast hey z]
      exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT))
  have hmass : P r - P u = r - u := by
    linarith [profile_sub_le hP.toIsProfile (show u ≤ r by linarith),
      profile_sub_le hP.toIsProfile (show r ≤ v by linarith)]
  rw [hmass] at hshell
  exact (mul_lt_mul_of_pos_right hcard (show 0 < r - u by linarith)).not_ge hshell

/-- For `a ≥ 1/7` the pure triple leaves no vacancy past its endpoint.
Move the first slot into that full interval and shorten the last by the
same amount. The pair bound makes the resulting triple too heavy. -/
theorem ninths_pure_high (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 1 / 7 ≤ a) (hu : a < 1 / 6) (ht : P ((1 + 2 * a) / 3) ≤ 2 * a / 3) : False := by
  have hP := D.hP
  set t := (1 + 2 * a) / 3 with htdef
  set δ := (4 / 9 - t) / 2 with hδdef
  have hδ : 0 < δ := by linarith
  have hm := D.hm
  have hst := profile_sub_le hP.toIsProfile (show t ≤ 4 / 9 by linarith)
  have hfull : P (t + δ) - P t = t + δ - t := by
    linarith [profile_sub_le hP.toIsProfile (show t ≤ t + δ by linarith),
      profile_sub_le hP.toIsProfile (show t + δ ≤ 4 / 9 by linarith)]
  have h3 := ninths_full_triple D (by linarith) (t := t) (w := t - a - δ)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hfull
  have h2 := hc (leastPositive_actualPeriod hP (by linarith)) (t - a) (t - a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  simp only [windowMass, hzero (t - a - a) (by linarith),
    hzero (t - a - δ - a) (by linarith)] at h2 h3
  linarith [profile_sub_le hP.toIsProfile (show t - a ≤ t + δ - a by linarith),
    profile_sub_le hP.toIsProfile (show t - a - δ ≤ t - a by linarith)]

end Erdos361.Reciprocal
