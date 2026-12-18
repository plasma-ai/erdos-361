module

public import Erdos361.Exact.EighthRampLargePair
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.T7.TwoFibers
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Narrowing the large minimum scales on the order-eleven ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Three paired windows below the budget cutoff force the lower bound on the minimum. -/
private theorem eighth_three_pairs (D : EighthRampData U S P a s)
    (hcap : WindowPairCap P a) (hlo : 1 / 10 < a) : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a := by
  have hs := D.hu
  let v := min s ((1 + 5 * a) / 4)
  have hv₁ : v ≤ s := min_le_left _ _
  have hv₂ : v ≤ (1 + 5 * a) / 4 := min_le_right _ _
  have hwindow := reverseWindows D.hP.toIsProfile D.ha hcap v 3
    (by linarith) (by norm_num; linarith)
  rw [← windowTelescoping D.hP v 3 (by norm_num; linarith)] at hwindow
  norm_num at hwindow
  have hle := profile_sub_le D.hP.toIsProfile hv₁
  have hm := D.hm
  unfold v at hwindow hle
  rcases min_choice s ((1 + 5 * a) / 4) with h | h <;>
    rw [h] at hwindow hle <;> linarith

/-- A repeated-slot triple first gives the cover hypothesis for the
top triple at `(1 + a) / 3`. The latter makes the upper bound strict. -/
private theorem eighth_two_windows (D : EighthRampData U S P a s)
    (hcap : WindowPairCap P a) (hhi : a < 29 / 215) : a < s / 3 := by
  by_contra! ha
  have hl := D.hl
  have hu := D.hu
  have hm := D.hm
  have hP := D.hP
  have hy := leastPositive_actualPeriod hP (show 0 < a by linarith)
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - a - a) (by linarith)
  have hpair := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have htriple := repeatedSlotTriple U S P a _ a (s - a) s 1 hP D.hD hy (Or.inl rfl)
    (by linarith) (by linarith) (by linarith) (by norm_num; linarith) (by intro h; omega)
  norm_num at htriple
  rw [min_eq_right (by linarith : s - a - a ≤ a)] at htriple
  have harg : (-a + (s - a - a) + (s - a - (1 - (s - a) - 2 * s + 2 * a))) / 2 =
      (5 * s - 1 - 7 * a) / 2 := by ring
  rw [harg] at htriple
  unfold windowMass at hpair htriple
  rw [hz] at hpair htriple
  have hcover : (s - a) / 3 < P s ∧ s - 1 / 3 + a / 4 < P s := by
    rcases le_total 0 (5 * s - 1 - 7 * a) with h | h
    · rw [max_eq_right (by linarith)] at htriple
      constructor <;> linarith
    · rw [max_eq_left (by linarith)] at htriple
      constructor <;> linarith
  let τ : ℝ := (1 + a) / 3
  have hτ : τ ≤ s := by dsimp only [τ]; linarith
  have htop := T7.topTriple_le_of_cover hP D.hD hy (t := τ) (c := s)
    (by dsimp only [τ]; linarith) hτ (by dsimp only [τ]; linarith) hcover.1
    (by linarith) (by linarith)
  unfold windowMass at htop
  have hmono := profile_monotone hP.toIsProfile (show τ - a ≤ s - a by linarith)
  have hsite := profile_sub_le hP.toIsProfile hτ
  dsimp only [τ] at htop hmono hsite
  linarith only [hcover.2, htop, hmono, hsite, hpair]

/-- The large-scale proof reduces to three windows. -/
theorem eighth_ramp_large_bounds (D : EighthRampData U S P a s)
    (hT : 1 / 12 < P (23 / 60)) (hlo : 1 / 10 < a) (hhi : a < 29 / 215) :
    4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a ∧ a < s / 3 := by
  have hcap := eighth_ramp_large_pair D hT (by linarith)
  exact ⟨eighth_three_pairs D hcap hlo, eighth_two_windows D hcap hhi⟩

/-- At the four small orders the support sizes leave seven cases. The
short-prefix packing bound and pair caps exclude equality in each. -/
private theorem eighth_small_triple {s a z₀ z₁ p : ℝ} {e g₀ g₁ : ℕ}
    (he : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13)
    (hs₁ : 91 / 240 ≤ s) (ha₂ : a ≤ s / 3)
    (hg₁ : 1 ≤ g₁) (hgg : g₁ ≤ g₀) (hcard : 2 * g₀ + g₁ = e + 1)
    (hpair₁ : z₁ ≤ a / 4) (hpair₂ : z₀ + p ≤ a / 2)
    (hz₀ : (e : ℝ) * z₀ ≤ g₀ * a) (hz₁ : (e : ℝ) * z₁ ≤ g₁ * a)
    (hp : (e : ℝ) * p ≤ s - 3 * a)
    (hshort : (e : ℝ) * (z₁ + p) ≤ s - 2 * a + ((g₁ : ℝ) - 1) * (4 * s - 1 - 4 * a)) :
    z₀ + z₁ + p < (4 * s - 3 / 5) / 11 := by
  have hlow : (e + 3) / 3 ≤ g₀ := by omega
  have hhigh : g₀ ≤ e / 2 := by omega
  have hj : g₁ = e + 1 - 2 * g₀ := by omega
  subst g₁
  rcases he with rfl | rfl | rfl | rfl <;> norm_num at hlow hhigh <;>
    interval_cases g₀ <;> norm_num at hz₀ hz₁ hp hshort <;>
    linarith only [hs₁, ha₂, hpair₁, hpair₂, hz₀, hz₁, hp, hshort]

/-- At equality the first two windows cannot saturate a triple
using the top window twice. -/
theorem eighth_ramp_unsaturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s)
    (hT : 1 / 12 < P (23 / 60)) (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (ha₂ : a ≤ s / 3) : 2 * windowMass P a s + windowMass P a (s - a) ≤ a := by
  by_contra! hsat
  classical
  have hP := D.hP
  have h420 := D.hD
  have hs₁ := D.hl
  have hs₂ := D.hu
  have hm := D.hm
  have ha : 0 < a := by linarith only [ha₁, hs₁]
  let y := fun n => leastPositive (S n)
  have hy : IsActualPeriod U S y a := leastPositive_actualPeriod hP ha
  let t : Fin 3 → ℝ := ![s, s, s - a]
  have htsum : ∑ i, t i = 3 * s - a := by
    simp only [t, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [htsum]; linarith)
  let z₀ := windowMass P a s
  let z₁ := windowMass P a (s - a)
  let p := P (s - 2 * a)
  let δ := 2 * z₀ + z₁ - a
  have hδ : 0 < δ := by dsimp only [δ, z₀, z₁]; linarith only [hsat]
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by
    simp only [t, δ, z₀, z₁, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  obtain ⟨e, b, A, θ, he, heδ, hθ, hev, ⟨hb₀, he₈⟩, ⟨h0, hcard, -, hnest⟩, ⟨-, hZA⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have hE : (0 : ℝ) < e := by exact_mod_cast he
  have hcardA : A 1 = A 0 := Finset.Subset.antisymm (hnest 1 0 le_rfl) (hnest 0 1 le_rfl)
  rw [Fin.sum_univ_three, hcardA] at hcard
  have hcard' : 2 * (A 0).card + (A 2).card = e + 1 := by omega
  have hg₁ : 1 ≤ (A 2).card := Finset.card_pos.mpr ⟨0, h0 2⟩
  have hgg : (A 2).card ≤ (A 0).card := Finset.card_le_card (hnest 2 0 (by simp [t]; linarith only [ha]))
  have hg : (0 : ℝ) ≤ ((A 2).card : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hg₁)
  have hz₀ : (e : ℝ) * z₀ ≤ (A 0).card * a := by
    rw [mul_comm]
    exact (le_div_iff₀ hE).mp (hZA 0)
  have hz₁ : (e : ℝ) * z₁ ≤ (A 2).card * a := by
    rw [mul_comm]
    exact (le_div_iff₀ hE).mp (hZA 2)
  rw [htsum] at hpure
  let H := 1 - (3 * s - a) + 2 * a + e * δ
  have hT₂ : Tendsto (fun n => (T 2 n : ℝ) / n) U (𝓝 (s - a)) := hTlim 2
  have hp := mul_profile_le_of_support hP he (h0 2) hT₂
    (t := s - 2 * a) (by linarith only [ha₂, ha]) (by linarith only [ha])
    (by linarith only [hs₂, ha]) hθ
    (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 2⟩) hpure
  have hed : 0 ≤ (e : ℝ) * δ := mul_nonneg hE.le hδ.le
  change (e : ℝ) * p ≤ max 0 (s - 2 * a - a) + (((A 2).card : ℝ) - 1) * max 0 (s - 2 * a - H) at hp
  rw [max_eq_right (by linarith only [ha₂] : 0 ≤ s - 2 * a - a),
    max_eq_left (show s - 2 * a - H ≤ 0 by dsimp only [H]; linarith only [hs₂, ha₁, hed]),
    mul_zero, add_zero] at hp
  have hp' : (e : ℝ) * p ≤ s - 3 * a := by linarith only [hp]
  obtain ⟨hpair₁, hpair₂, -⟩ := eighth_ramp_middle_pairs D hT ha₁ ha₂
  change z₁ ≤ a / 4 at hpair₁
  change z₀ + p ≤ a / 2 at hpair₂
  have hsecond : windowMass P a (s - a) = P (s - a) - p := by
    simp only [windowMass, p, show s - a - a = s - 2 * a by ring]
  have hPsum : P s = z₀ + z₁ + p := by dsimp only [z₀, z₁]; rw [hsecond, windowMass]; ring
  rcases lt_or_ge e 16 with he₁₆ | he₁₆
  · have hb := hev.mono fun _ hn => hn.2.1
    have hsmall := small_orders he₈ he₁₆ (not_dvd_of_label hb₀ hb h420)
    have hT₂n : ∀ᶠ n in U, T 2 n ≤ n := by
      filter_upwards [hT₂.eventually (gt_mem_nhds (show s - a < 1 by linarith only [hs₂, ha])),
        hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
      have hTn : (T 2 n : ℝ) ≤ (n : ℝ) := by
        simpa only [one_mul] using ((div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le
      exact_mod_cast hTn
    have hlabel : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T 2 n → (z : ZMod e) ∈ A 2 := by
      filter_upwards [hev] with n hn z hz _ hzT
      rw [← hn.2.2.1 2, ← ZMod.cast_natCast hn.1 z]
      exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
    have hpure₂ : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T 2 n → (z : ZMod e) ≠ 0 →
        H * n - θ n < z := by
      filter_upwards [hpure, hT₂n] with n hn hT z hz _ hzT hz₀
      exact hn z hz (hzT.trans hT) hz₀
    have hshort := mul_profile_le_of_labels hP he (h0 2) hT₂ hθ hlabel hpure₂
    rw [max_eq_right (by linarith only [ha₂, ha] : 0 ≤ s - a - a)] at hshort
    have hwidth : max 0 (s - a - H) ≤ 4 * s - 1 - 4 * a := by
      dsimp only [H]
      exact max_le (by linarith only [hs₁, ha₂]) (by linarith only [hed])
    have hshort' : (e : ℝ) * (z₁ + p) ≤ s - 2 * a + (((A 2).card : ℝ) - 1) * (4 * s - 1 - 4 * a) := by
      dsimp only [z₁]
      rw [hsecond, sub_add_cancel]
      linarith only [hshort, mul_le_mul_of_nonneg_left hwidth hg]
    have hbnd := eighth_small_triple hsmall hs₁ ha₂ hg₁ hgg hcard' hpair₁ hpair₂
      hz₀ hz₁ hp' hshort'
    linarith only [hm, hPsum, hbnd]
  · have he₁₆' : (16 : ℝ) ≤ e := by exact_mod_cast he₁₆
    have hdB : δ ≤ a / e := (le_div_iff₀ hE).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ hδ).mp heδ)
    have hpB : p ≤ (s - 3 * a) / e := (le_div_iff₀ hE).mpr (by linarith only [hp'])
    have hq : 0 ≤ s - 5 * a / 2 := by linarith only [ha₂, ha]
    have hsum' : a / e / 2 + (s - 3 * a) / e = (s - 5 * a / 2) / e := by ring
    have hmass : P s ≤ 5 * a / 8 + a / e / 2 + (s - 3 * a) / e := by
      have hd : δ = 2 * z₀ + z₁ - a := rfl
      linarith only [hd, hdB, hpB, hPsum, hpair₁]
    have hmass' : P s ≤ 5 * a / 8 + (s - 5 * a / 2) / e := by
      linarith only [hmass, hsum']
    have hdiv' := div_le_div_of_nonneg_left hq (by norm_num : (0 : ℝ) < 16) he₁₆'
    linarith only [hmass', hdiv', hm, ha₂, hs₁]

end Erdos361.Reciprocal
