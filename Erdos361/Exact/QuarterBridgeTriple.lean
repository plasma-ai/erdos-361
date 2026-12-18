module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.NearQuarter
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three windows with a dense short prefix

When the prefix fills one class out of three, each projected
support has more than a third of the labels. A top window of
mass above three eighths of a period then rules out saturation.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

private theorem quarter_bridge_ranks {e q z : ℕ}
    (he : 8 ≤ e) (hq : (e : ℝ) < 3 * q) (hz : 3 * (e : ℝ) < 8 * z)
    (hs : z + q + q ≤ e + 1) : False := by
  have h₁ : e < 3 * q := by exact_mod_cast hq
  have h₂ : 3 * e < 8 * z := by exact_mod_cast hz
  omega

set_option maxHeartbeats 600000 in
theorem quarter_bridge_triple {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t v c : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (ha : 0 < a) (hc : a < c) (hcv : c < v) (hvt : v ≤ t) (hts : t ≤ s)
    (hs : s < 1 / 2) (hbud : s + t + v ≤ 1 + a) (hfill : c - a ≤ 3 * P c)
    (hz : 3 * a < 8 * windowMass P a s) :
    windowMass P a s + windowMass P a t + windowMass P a v ≤ a := by
  classical
  by_contra! h
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set Δ := windowMass P a s + windowMass P a t + windowMass P a v - a with hΔdef
  have hΔ0 : 0 < Δ := by linarith
  set tv : Fin 3 → ℝ := ![s, t, v] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = s + t + v := by
    simp [htv, Fin.sum_univ_three]
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, -, hnestA⟩, ⟨_, hZA⟩, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ tv T hP h210 hx hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hΔdef]) hΔ0
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have he : (0 : ℝ) < e := by linarith
  have hA21 : A 2 ⊆ A 1 := hnestA 2 1 hvt
  have hq1 : (1 : ℝ) ≤ (A 2).card := by exact_mod_cast Finset.card_pos.mpr ⟨0, hA0 2⟩
  have hT2 := hTlim 2
  simp [htv] at hT2
  have hs2 : 0 ≤ c := by linarith
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊c * n⌋₊ → (z : ZMod e) ∈ A 2 := by
    filter_upwards [hev, hT2.eventually (lt_mem_nhds (show c < v by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hTn hn0
    obtain ⟨hey, -, hrow, -⟩ := hn
    intro z hz hzτ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzT : z ≤ T 2 n := by
      have h₁ : (z : ℝ) ≤ c * n :=
        (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hs2 hn'.le))
      have h₂ : c * n < T 2 n := by rwa [lt_div_iff₀ hn'] at hTn
      exact_mod_cast (h₁.trans h₂.le)
    rw [← hrow 2, ← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hF := mul_profile_le_of_pure hP hs2 (by linarith) (hA0 2) hθ hlab hpure
  rw [max_eq_right (show (0 : ℝ) ≤ c - a by linarith)] at hF
  have hq : (e : ℝ) < 3 * (A 2).card := by
    have hpos := mul_pos he hΔ0
    rw [htvsum] at hF
    have hmax : max 0 (c - (1 - (s + t + v) + 2 * a + e * Δ)) < c - a :=
      max_lt (by linarith) (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hfill he.le
    have h₂ : 1 < ((A 2).card : ℝ) := by
      by_contra! hn
      have heq : ((A 2).card : ℝ) = 1 := by linarith
      rw [heq, sub_self, zero_mul] at hF
      linarith [mul_le_mul_of_nonneg_right he8 (sub_nonneg.mpr hc.le)]
    have h₃ := mul_lt_mul_of_pos_left hmax (sub_pos.mpr h₂)
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hc.le)
    linarith
  have hz' : 3 * (e : ℝ) < 8 * (A 0).card := by
    have h₀ : windowMass P a s ≤ (A 0).card * a / e := hZA 0
    rw [le_div_iff₀ he] at h₀
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith [mul_lt_mul_of_pos_right hz he]
  rw [Fin.sum_univ_three] at hAcard
  exact quarter_bridge_ranks (by exact_mod_cast he8) hq hz' (by
    have := Finset.card_le_card hA21
    omega)

end Erdos361.Reciprocal
