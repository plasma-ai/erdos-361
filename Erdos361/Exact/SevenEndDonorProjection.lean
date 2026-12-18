module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-!
# Projection of a word with a full terminal interval

As in the surplus word bound, a positive surplus bounds the index
of the stabilizer. The terminal slot then contains the target in
that quotient, independent of divisibility of the targets.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared

/-- The stabilizer quotient omits the target even in a single slot. -/
private theorem seven_end_quotient {S : AddSubmonoid ℕ} {n y h : ℕ} (hy : 0 < y)
    (hyS : y ∈ S) (hn : n ∉ S) (hh : 2 ≤ h) (T : Fin h → ℕ) (j : Fin h)
    (hb : ∑ i, T i + 1 ≤ n + y) :
    ∃ e : ℕ, 0 < e ∧ (n : ZMod e) ∉ rowResidues S e (T j) ∧
      (∑ i, (rowResidues S y (T i)).card) * e ≤ (e + (h - 2)) * y := by
  classical
  let R := fun i => rowResidues S y (T i)
  have : NeZero y := ⟨hy.ne'⟩
  have hm := wordOmission S n y h T hn hyS hy hb
  obtain ⟨e, he, he0, hiff, -, -, hrank, hsize⟩ := kneserZModQuotient y h R (by omega)
    (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩)
  refine ⟨e, he0, ?_, ?_⟩
  · intro hmem
    apply hm
    apply (hiff _).mpr
    rw [ZMod.cast_natCast he]
    have hrow (i : Fin h) : (R i).image (ZMod.cast : ZMod y → ZMod e) =
        rowResidues S e (T i) := by
      unfold R rowResidues
      rw [Finset.image_image]
      exact Finset.image_congr fun z _ => ZMod.cast_natCast he z
    simp only [hrow]
    apply (OpenMathAgents.mem_sumFinset_iff _ _).mpr
    refine ⟨fun i => if i = j then n else 0, ?_, by simp⟩
    intro i
    by_cases hij : i = j
    · subst i
      simpa using hmem
    · simpa only [ite_eq_right hij] using zero_mem_rowResidues S e (T i)
  · rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun i _ => hsize i).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (by have := hrank _ hm; omega)

/-- A dense terminal slot rules out a surplus in any budgeted word. -/
theorem seven_end_projection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    {c l : ℝ} (hl : 0 ≤ l) (hc : l < c) (htail : P c - P l = c - l)
    {h : ℕ} (hh : 2 ≤ h) (t : Fin h → ℝ) (j : Fin h) (hj : t j = c)
    (ht : ∀ i, 0 ≤ t i) (hb : ∑ i, t i ≤ 1 + a) :
    ∑ i, windowMass P a (t i) ≤ a := by
  classical
  by_contra! hgt
  let y := fun n => leastPositive (S n)
  have hy : IsActualPeriod U S y a := leastPositive_actualPeriod hP ha
  obtain ⟨T, -, hlim, hbudget, -, hTZ⟩ :=
    inwardTrim U S P y a (fun n => n) 1 h t hP.toIsProfile hy
      (tendsto_natCast_div_self hP.le_atTop) (by linarith) ht hb
  set δ := ∑ i, windowMass P a (t i) - a
  have hδ : 0 < δ := by unfold δ; linarith
  have hDsum : Tendsto (fun n => (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ)) / n) U
      (𝓝 (a + δ)) := by
    rw [show a + δ = ∑ i, windowMass P a (t i) by unfold δ; ring]
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hTZ i
  let Good (n e : ℕ) := 0 < e ∧ (n : ZMod e) ∉ rowResidues (S n) e (T j n) ∧
    (∑ i, (rowResidues (S n) (y n) (T i n)).card) * e ≤ (e + (h - 2)) * y n
  let E (n : ℕ) := Classical.epsilon (Good n)
  have hgood : ∀ᶠ n : ℕ in U, 0 < n ∧ Good n (E n) := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds ha),
      hy.mem, hP.omits, hbudget] with n hn hyn hyS hnS hbud
    have hy0 : 0 < y n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl _ hyn
    exact ⟨hn, Classical.epsilon_spec (seven_end_quotient hy0 hyS hnS hh (fun i => T i n) j hbud)⟩
  have hEineq : ∀ᶠ n : ℕ in U, (E n : ℝ) *
      ∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) ≤
      (E n + (h - 2 : ℕ)) * y n := by
    filter_upwards [hgood] with n hn
    rw [mul_comm]
    exact_mod_cast hn.2.2.2
  have hEbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
      E n ≤ ⌈4 * (h - 2 : ℕ) * (a + δ / 4) / δ⌉₊ := by
    filter_upwards [hEineq, hDsum.eventually (lt_mem_nhds (by linarith : a + δ / 2 < a + δ)),
      hy.tendsto.eventually (gt_mem_nhds (by linarith : a < a + δ / 4)), hgood]
      with n hEn hDn hyn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [lt_div_iff₀ hn'] at hDn
    rw [div_lt_iff₀ hn'] at hyn
    have hh0 : (0 : ℝ) ≤ (h - 2 : ℕ) := Nat.cast_nonneg _
    have h₀ : (E n : ℝ) * (δ / 4 * n) ≤
        E n * (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) - y n) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h₁ : (E n : ℝ) * (δ / 4) * n ≤ (h - 2 : ℕ) * (a + δ / 4) * n := by
      have : ((h - 2 : ℕ) : ℝ) * y n ≤ (h - 2 : ℕ) * ((a + δ / 4) * n) :=
        mul_le_mul_of_nonneg_left hyn.le hh0
      nlinarith
    have h₂ := le_of_mul_le_mul_right h₁ hn'
    have h₃ : (E n : ℝ) ≤ 4 * (h - 2 : ℕ) * (a + δ / 4) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    exact Nat.cast_le.mp (h₃.trans (Nat.le_ceil _))
  obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E _ hEbound
  have he0 : 0 < e := by
    obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
    exact hEn ▸ hn.2.1
  have : NeZero e := ⟨he0.ne'⟩
  obtain ⟨s, hls, hsc⟩ := exists_between hc
  have hgap : s - l - P s + P l < (s - l) / e := by
    have := div_pos (sub_pos.mpr hls) (show (0 : ℝ) < e by exact_mod_cast he0)
    linarith only [this, htail, profile_sub_le hP.toIsProfile hsc.le]
  obtain ⟨z, ζ, hz, hζ, -, hζs⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop hl) (tendsto_floor_mul_div hP.le_atTop (hl.trans hls.le))
    hls (fun n => (n : ZMod e)) hgap
  have hzT := hζ.eventually_lt (hlim j) (by rw [hj]; exact hζs.trans_lt hsc)
  obtain ⟨n, hn, hEn, ⟨hzS, hzb⟩, hlt⟩ := (hgood.and (hEc.and (hz.and hzT))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hle : z n ≤ T j n := by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hlt).le
  have hmiss := hn.2.2.1
  rw [hEn, ← hzb] at hmiss
  exact hmiss (natCast_mem_rowResidues hzS hle)

end Erdos361.Reciprocal
