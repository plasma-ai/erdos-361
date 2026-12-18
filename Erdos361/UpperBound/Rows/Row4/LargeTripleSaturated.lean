module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The saturated large triple of Row 4

The triple through `(s, s, s - a)` with `s = 23/60` puts the donor in label zero.
The second window splits at the purity height. Its upper part is charged to the
support of the shorter slot, and its lower part to label zero. The two estimates
close all saturation orders on multiples of 4620.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The pair and double-period rows of the triple interval. -/
theorem largeTriple_windows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 9 ≤ a) (ha' : a ≤ 23 / 180) (hH : 1 / 12 < P (23 / 60)) :
    let s : ℝ := 23 / 60
    let z₀ := windowMass P a s
    let z₁ := windowMass P a (s - a)
    let p := P (s - 2 * a)
    P s = z₀ + z₁ + p ∧ z₁ ≤ a / 4 ∧ z₀ + p ≤ a / 2 ∧ z₁ + p ≤ a / 2 ∧
      z₀ + z₁ ≤ 2 * a / 3 := by
  dsimp only
  generalize hs : (23 / 60 : ℝ) = s at hH ⊢
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hp : windowMass P a (s - 2 * a) = P (s - 2 * a) := by
    rw [windowMass, hzero (s - 2 * a - a) (by linarith), sub_zero]
  have hcap := A2.windowPairCap_least hP h420 (by rwa [hs]) (by linarith)
  have h₁ := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have h₀₂ := hcap s (s - 2 * a) (by linarith) (by linarith) (by linarith)
  have h₁₂ := hcap (s - a) (s - 2 * a) (by linarith) (by linarith) (by linarith)
  rw [hp] at h₀₂ h₁₂
  have hy := leastPositive_actualPeriod hP (by linarith)
  have hy₂ : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨hy.mem.mono fun n hn => ?_, ?_, by linarith⟩
    · simpa using (S n).nsmul_mem hn 2
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hy.tendsto.const_mul 2
  have h₂ := pureTriple U S P a _ (2 * a) s hP h420 hy₂
    (by linarith) (by linarith) (by linarith)
  rw [windowMass] at h₂
  refine ⟨?_, by linarith only [h₁], h₀₂, h₁₂, ?_⟩
  · simp only [windowMass]
    rw [show s - a - a = s - 2 * a by ring]
    ring
  · simp only [windowMass]
    rw [show s - a - a = s - 2 * a by ring]
    linarith only [h₂]

/-- The rank and purity rows attained by a saturated triple. -/
private theorem largeTriple_rankRows (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 9 ≤ a) (ha' : a ≤ 23 / 180)
    (hsat : a < 2 * windowMass P a (23 / 60) + windowMass P a (23 / 60 - a)) :
    let s : ℝ := 23 / 60
    let z₀ := windowMass P a s
    let z₁ := windowMass P a (s - a)
    let H := 1 - 3 * s + 3 * a
    ∃ e g₀ g₁ : ℕ, 8 ≤ e ∧ ¬ e ∣ 4620 ∧ 2 * g₀ + g₁ = e + 1 ∧ 1 ≤ g₁ ∧ g₁ ≤ g₀ ∧
      (e : ℝ) * (2 * z₀ + z₁ - a) ≤ a ∧ z₀ ≤ g₀ * a / e ∧ z₁ ≤ g₁ * a / e ∧
      e * P (s - 2 * a) ≤ s - 3 * a ∧
      e * z₁ ≤ H - (s - 2 * a) + g₁ * (s - a - H) := by
  dsimp only
  classical
  generalize hs : (23 / 60 : ℝ) = s at hsat ⊢
  generalize hH : 1 - 3 * s + 3 * a = H
  set δ := 2 * windowMass P a s + windowMass P a (s - a) - a with hδ
  have hδ₀ : 0 < δ := by linarith
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hy := leastPositive_actualPeriod hP (by linarith)
  let t : Fin 3 → ℝ := ![s, s, s - a]
  have ht : ∑ i, t i = 3 * s - a := by simp [t, Fin.sum_univ_three]; ring
  have hmass : ∑ i, windowMass P a (t i) = a + δ := by
    simp [t, Fin.sum_univ_three, hδ]
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [ht]; linarith)
  obtain ⟨e, b, A, θ, he, heδ, hθ, hev, ⟨hb0, he8⟩, ⟨h0, hcardA, -, hnest⟩, ⟨-, hZA⟩, -,
    hpure⟩ := saturatedTriple U S P a _ a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hmass hδ₀
  have hneq := not_dvd_of_label hb0 (hev.mono fun _ hn => hn.2.1) h4620
  have hA01 : A 0 = A 1 :=
    Finset.Subset.antisymm (hnest 0 1 (by simp [t])) (hnest 1 0 (by simp [t]))
  have hA20 : A 2 ⊆ A 0 := hnest 2 0 (by simp [t]; linarith)
  rw [Fin.sum_univ_three, ← hA01] at hcardA
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hgap : 0 < (e : ℝ) * δ := mul_pos heR hδ₀
  have hsupp : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T 2 n → (z : ZMod e) ∈ A 2 := by
    filter_upwards [hev] with n hn z hz hzT
    rw [← ZMod.cast_natCast hn.1 z, ← hn.2.2.1 2]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hHL : 0 ≤ H := by linarith
  have hHR : H ≤ 1 := by linarith
  have hfloor : Tendsto (fun n : ℕ => (⌊H * n⌋₊ : ℝ) / n) U (𝓝 H) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hHL))
  have hzeroLabel : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊H * n⌋₊ → (z : ZMod e) ∈ ({0} : Finset (ZMod e)) := by
    filter_upwards [hpure, hθ.eventually (gt_mem_nhds hgap), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hθn hn₀ z hz hzH
    rw [Finset.mem_singleton]
    by_contra hz0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hzR : (z : ℝ) ≤ H * n := (Nat.cast_le.mpr hzH).trans (Nat.floor_le (mul_nonneg hHL hnR.le))
    have hzn : z ≤ n := by
      exact_mod_cast hzR.trans (mul_le_of_le_one_left hnR.le hHR)
    have hθn' := (div_lt_iff₀ hnR).mp hθn
    have h := hn z hz hzn hz0
    rw [ht] at h
    have hηN : H * (n : ℝ) = (1 - (3 * s - a) + 2 * a) * n := by rw [← hH]; ring
    linarith only [h, hθn', hzR, hηN]
  have hpacking (L R : ℝ) (hL : 0 ≤ L) (hLR : L ≤ R) (hRH : R ≤ H) :
      (e : ℝ) * (P R - P L) ≤ R - L := by
    have h := Row19.mul_profile_sub_le_of_labels hP.toIsProfile he hfloor hzeroLabel hL hLR
    simpa only [min_eq_left hRH, Finset.card_singleton, Nat.cast_one,
      max_eq_right (sub_nonneg.mpr hLR), max_eq_left (sub_nonpos.mpr hRH), mul_zero, add_zero, one_mul]
      using h
  have hdonor := hpacking a (s - 2 * a) (by linarith) (by linarith) (by linarith)
  rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hdonor
  have hlower := hpacking (s - 2 * a) H (by linarith) (by linarith) le_rfl
  have hT₂ : Tendsto (fun n => (T 2 n : ℝ) / n) U (𝓝 (s - a)) := hTlim 2
  have hupper := Row19.mul_profile_sub_le_of_labels hP.toIsProfile he hT₂ hsupp
    (L := H) (R := s - a) hHL (by linarith)
  rw [min_self, sub_self, max_self, mul_zero, add_zero, max_eq_right (by linarith)] at hupper
  refine ⟨e, (A 0).card, (A 2).card, he8, hneq, by omega,
    Finset.card_pos.mpr ⟨0, h0 2⟩, Finset.card_le_card hA20,
    (le_div_iff₀ hδ₀).mp heδ, hZA 0, hZA 2, by linarith only [hdonor], ?_⟩
  rw [windowMass, show s - a - a = s - 2 * a by ring]
  linarith only [hlower, hupper]

/-- Saturation of the large triple implies the Row 4 bound throughout this interval. -/
theorem largeTriple_saturated_le (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 9 ≤ a) (ha' : a ≤ 23 / 180) (hH : 1 / 12 < P (23 / 60))
    (hsat : a < 2 * windowMass P a (23 / 60) + windowMass P a (23 / 60 - a)) :
    P (23 / 60) ≤ 1 / 12 := by
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  obtain ⟨hsum, hquarter, hpair₀, hpair₁, hdouble⟩ := largeTriple_windows hP h420 ha ha' hH
  obtain ⟨e, g₀, g₁, he8, hdiv, hrank, hg, hsub, hδ, hz₀, hz₁, hp, hpurity⟩ :=
    largeTriple_rankRows hP h4620 ha ha' hsat
  rcases Nat.lt_or_ge e 16 with he16 | he16
  · have he : e = 8 ∨ e = 9 ∨ e = 13 := by interval_cases e <;> omega
    have hg₀ : g₀ ≤ 7 := by omega
    have hg₁ : g₁ ≤ 5 := by omega
    rcases he with rfl | rfl | rfl
    all_goals
      interval_cases g₀ <;> interval_cases g₁ <;> (try omega) <;>
        norm_num at hδ hz₀ hz₁ hp hpurity <;> linarith
  · have heR : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have he16R : (16 : ℝ) ≤ e := by exact_mod_cast he16
    have hrankR : 3 * (g₁ : ℝ) ≤ e + 1 := by exact_mod_cast (show 3 * g₁ ≤ e + 1 by omega)
    have hwidth : 0 ≤ 4 * (23 / 60 : ℝ) - 1 - 4 * a := by linarith
    have hcharge := mul_le_mul_of_nonneg_right hrankR hwidth
    have hmul : (e : ℝ) * (P (23 / 60) - (a / 2 + (4 * (23 / 60) - 1 - 4 * a) / 6)) ≤
        (1 - 23 / 60 - 2 * a) / 3 := by
      nlinarith only [hcharge, hp, hpurity, hδ, congrArg (fun x : ℝ => (e : ℝ) * x) hsum]
    have hcoef : 0 ≤ 1 - (23 / 60 : ℝ) - 2 * a := by linarith
    have hconst := mul_le_mul_of_nonneg_right he16R hcoef
    have hle : P (23 / 60) ≤ a / 2 + (4 * (23 / 60) - 1 - 4 * a) / 6 +
        (1 - 23 / 60 - 2 * a) / 48 := by
      apply le_of_mul_le_mul_left _ heR
      nlinarith only [hmul, hconst]
    linarith only [hle, ha]

end Erdos361.Row4
