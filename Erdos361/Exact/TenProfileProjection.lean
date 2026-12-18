module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A dense final interval forbids surplus in a word of projected prefixes

A surplus fixes a finite stabilizer quotient. The slot at the top cutoff
then contains the target residue in that quotient, because the trimmed
cutoff still includes a dense interval of positive limiting length.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A word containing the upper cutoff cannot have total window mass
strictly greater than the period. -/
theorem ten_projection_word (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {c l : ℝ} (hl : 0 ≤ l) (hc : l < c) (htail : P c - P l = c - l)
    {h : ℕ} (hh : 2 ≤ h) (t : Fin h → ℝ) (j : Fin h) (hj : t j = c)
    (ht : ∀ i, 0 ≤ t i) (hb : ∑ i, t i ≤ 1 + a) :
    ∑ i, windowMass P a (t i) ≤ a := by
  classical
  by_contra! hgt
  have hy := leastPositive_actualPeriod hP ha
  obtain ⟨T, -, hlim, hbudget, hnest, -⟩ :=
    Shared.inwardTrim U S P (fun n => leastPositive (S n)) a (fun n => n) 1 h t
      hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith) ht hb
  obtain ⟨e, b, A, he, -, hev, hzero, hmiss, -⟩ :=
    surplusWord hP hS hy hh hlim hbudget (fun i k h => Eventually.of_forall (hnest i k h)) hgt
  have : NeZero e := ⟨by omega⟩
  obtain ⟨s, hls, hsc⟩ := exists_between hc
  have hL : Tendsto (fun n : ℕ => (⌊l * n⌋₊ : ℝ) / n) U (𝓝 l) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hl))
  have hR : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (hl.trans hls.le)))
  have hgap : s - l - P s + P l < (s - l) / e := by
    have := div_pos (sub_pos.mpr hls) (show (0 : ℝ) < e by exact_mod_cast (by omega : 0 < e))
    linarith only [this, htail, Shared.profile_sub_le hP.toIsProfile hsc.le]
  obtain ⟨z, ζ, hz, hζ, -, hζs⟩ := exists_shell_residue hP hL hR hls (fun _ => b) hgap
  have hzT := hζ.eventually_lt (hlim j) (by rw [hj]; exact hζs.trans_lt hsc)
  obtain ⟨n, ⟨hdvd, -, hA⟩, ⟨hzS, hzb⟩, hlt, hn⟩ :=
    (hev.and (hz.and (hzT.and (hP.le_atTop (eventually_gt_atTop 0))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : z n ≤ T j n := by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hlt).le
  have hbj : b ∈ A j := by
    rw [← hA j]
    exact Finset.mem_image.mpr ⟨z n, natCast_mem_rowResidues hzS hle,
      (ZMod.cast_natCast hdvd _).trans hzb⟩
  apply hmiss
  apply (OpenMathAgents.mem_sumFinset_iff A b).mpr
  refine ⟨fun i => if i = j then b else 0, ?_, by simp⟩
  intro i
  by_cases hij : i = j
  · subst i
    simpa using hbj
  · simpa only [ite_eq_right hij] using hzero i

/-- The dense final interval on multiples of 420 supplies a slot
at three tenths in every projected word. -/
theorem ten_projection (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (htail : P (3 / 10) - P (921 / 3080) = 3 / 10 - 921 / 3080) :
    TenProjection P a := by
  intro t ht hb
  cases t with
  | nil =>
    have hbound := Shared.windowMassBounds U S P _ a hP.toIsProfile
      (leastPositive_actualPeriod hP ha)
    rw [List.map_nil, List.sum_nil, add_zero]
    exact (hbound.2.2 (3 / 10)).2
  | cons y ys =>
    let w : List ℝ := 3 / 10 :: y :: ys
    have hnonneg : ∀ i, 0 ≤ w.get i := by
      intro i
      have hmem := List.get_mem w i
      rcases List.mem_cons.mp hmem with h | h
      · rw [h]
        norm_num
      · exact (ht _ h).1
    have hsum : ∑ i, w.get i ≤ 1 + a := by
      rw [← List.sum_ofFn, List.ofFn_get]
      exact hb
    have hh : 2 ≤ w.length := by simp [w]
    have h := ten_projection_word hP (hS.mono fun _ hn => hn.1) ha (by norm_num) (by norm_num) htail
      hh w.get ⟨0, by omega⟩ rfl hnonneg hsum
    rw [← List.sum_ofFn] at h
    change (List.ofFn (windowMass P a ∘ w.get)).sum ≤ a at h
    rw [← List.map_ofFn, List.ofFn_get] at h
    exact h

end Erdos361.Reciprocal
