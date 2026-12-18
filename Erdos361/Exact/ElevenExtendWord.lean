module

public import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Projected words for a general period below one third

A full final interval rules out a fixed stabilizer quotient
in every word containing the upper cutoff. Consecutive windows
of a suitable period then count the entire positive prefix.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s Y : ℝ}

/-- A word containing the upper cutoff cannot have total window mass
strictly greater than the period. -/
theorem eleven_projection_word {y : ℕ → ℕ} {Y : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y)
    {c l : ℝ} (hl : 0 ≤ l) (hc : l < c) (htail : P c - P l = c - l)
    {h : ℕ} (hh : 2 ≤ h) (t : Fin h → ℝ) (j : Fin h) (hj : t j = c)
    (ht : ∀ i, 0 ≤ t i) (hb : ∑ i, t i ≤ 1 + Y) :
    ∑ i, windowMass P Y (t i) ≤ Y := by
  classical
  by_contra! hgt
  obtain ⟨T, -, hlim, hbudget, hnest, -⟩ :=
    Shared.inwardTrim U S P y Y (fun n => n) 1 h t
      hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith [hy.pos]) ht hb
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

structure ElevenScale (P : ℝ → ℝ) (a s Y : ℝ) : Prop where
  pos : 0 < Y
  mass : P s = s - 1 / 4
  zero : ∀ t : ℝ, t ≤ a → P t = 0
  mono : Monotone (windowMass P Y)
  proj : ∀ t : List ℝ, (∀ z ∈ t, 0 ≤ z ∧ z ≤ s) → s + t.sum ≤ 1 + Y →
    windowMass P Y s + (t.map (windowMass P Y)).sum ≤ Y

theorem eleven_scale {t : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hl : 0 ≤ t) (ht : t < s) (_hu : s ≤ 1 / 3)
    (htail : P s - P t = s - t) (hm : P s = s - 1 / 4) (hy : IsActualPeriod U S y Y) :
    ElevenScale P a s Y := by
  have hbound := Shared.windowMassBounds U S P _ Y hP.toIsProfile hy
  refine ⟨hy.pos, hm, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale,
    hbound.1, ?_⟩
  intro L hL hb
  cases L with
  | nil =>
    rw [List.map_nil, List.sum_nil, add_zero]
    exact (hbound.2.2 s).2
  | cons z zs =>
    let w : List ℝ := s :: z :: zs
    have hnonneg : ∀ i, 0 ≤ w.get i := by
      intro i
      rcases List.mem_cons.mp (List.get_mem w i) with h | h
      · rw [h]
        exact hl.trans ht.le
      · exact (hL _ h).1
    have hsum : ∑ i, w.get i ≤ 1 + Y := by
      rw [← List.sum_ofFn, List.ofFn_get]
      exact hb
    have hh : 2 ≤ w.length := by simp [w]
    have h := eleven_projection_word hP h420 hy hl ht htail hh w.get
      ⟨0, by omega⟩ rfl hnonneg hsum
    rw [← List.sum_ofFn] at h
    change (List.ofFn (windowMass P Y ∘ w.get)).sum ≤ Y at h
    rw [← List.map_ofFn, List.ofFn_get] at h
    exact h

noncomputable def elevenZ (P : ℝ → ℝ) (s Y : ℝ) (i : ℕ) : ℝ :=
  windowMass P Y (s - (i : ℝ) * Y)

theorem ElevenScale.word (h : ElevenScale P a s Y) (t : List ℕ)
    (hw : s + (t.map (fun i : ℕ => s - (i : ℝ) * Y)).sum ≤ 1 + Y)
    (ht : ∀ i ∈ t, (i : ℝ) * Y ≤ s) :
    elevenZ P s Y 0 + (t.map (elevenZ P s Y)).sum ≤ Y := by
  have hb (z : ℝ) (hz : z ∈ t.map (fun i : ℕ => s - (i : ℝ) * Y)) : 0 ≤ z ∧ z ≤ s := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact ⟨sub_nonneg.mpr (ht i hi), sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.pos.le)⟩
  have hsum := h.proj _ hb hw
  rw [List.map_map] at hsum
  rw [elevenZ, Nat.cast_zero, zero_mul, sub_zero]
  exact hsum

theorem ElevenScale.dec (h : ElevenScale P a s Y) {i j : ℕ} (hij : i ≤ j) :
    elevenZ P s Y j ≤ elevenZ P s Y i :=
  h.mono (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) h.pos.le) _)

theorem ElevenScale.total (h : ElevenScale P a s Y) (k : ℕ) (hk : s ≤ k * Y + a) :
    ∑ i ∈ Finset.range k, elevenZ P s Y i = s - 1 / 4 := by
  unfold elevenZ
  rw [T3.sum_windowMass_range, h.zero (s - k * Y) (by linarith), sub_zero, h.mass]

end Erdos361.Reciprocal
