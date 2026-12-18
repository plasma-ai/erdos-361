module

public import Erdos361.UpperBound.Rows.Row22.Assembly
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T7.Cap420
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Erdos361.UpperBound.Rows.T7.TwoFibers
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Pair and triple comparisons at large scales of row 22 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row22

open Shared

/-- An excess on the ramp gives the full-budget pair cap at the minimum actual period. -/
private theorem pairCap_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 1 / 24 ≤ a)
    (hex : (4 * s - 3 / 5) / 11 < P s) : WindowPairCap P a := by
  have hH : 1 / 12 < P (23 / 60) := by
    by_contra! h
    exact hex.not_ge (ramp_of_anchor hP.toIsProfile h hs₁ hs₂)
  have hy := leastPositive_actualPeriod hP (show 0 < a by linarith)
  intro u v hu hv hbudget
  have h := T7.cap420 U S P a _ a hP h420 hH ha hy u v hu hv
  rwa [max_eq_left (by linarith : u + v - (1 + a) / 2 ≤ 0), add_zero] at h

/-- Three paired windows give the ramp bound from 1/10 through 4R(s)/3. -/
theorem large_le_of_three_pairs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : 1 / 10 ≤ a)
    (ha₂ : a ≤ 4 / 3 * ((4 * s - 3 / 5) / 11)) : P s ≤ (4 * s - 3 / 5) / 11 := by
  by_contra! hex
  have hcap := pairCap_of_excess hP h420 hs₁ hs₂ (by linarith) hex
  let v := min s ((1 + 5 * a) / 4)
  have hv₁ : v ≤ s := min_le_left _ _
  have hv₂ : v ≤ (1 + 5 * a) / 4 := min_le_right _ _
  have hwindow := reverseWindows hP.toIsProfile (show 0 ≤ a by linarith) hcap v 3
    (by linarith) (by norm_num; linarith)
  rw [← windowTelescoping hP v 3 (by norm_num; linarith)] at hwindow
  norm_num at hwindow
  have hle := T7.profile_le_of_le hP.toIsProfile hwindow s
  have hrest : 3 * a / 4 + (s - v) ≤ (4 * s - 3 / 5) / 11 := by
    dsimp only [v]
    rcases le_total s ((1 + 5 * a) / 4) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  exact hex.not_ge (hle.trans (max_le (by linarith) hrest))

/-- Two windows, the bottom pair cap and the repeated-slot triple give the ramp bound from
s/3 through 8R(s)/5. -/
theorem large_le_of_two_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : s / 3 ≤ a)
    (ha₂ : a ≤ 8 / 5 * ((4 * s - 3 / 5) / 11)) : P s ≤ (4 * s - 3 / 5) / 11 := by
  by_contra! hex
  have hcap := pairCap_of_excess hP h420 hs₁ hs₂ (by linarith) hex
  have hy := leastPositive_actualPeriod hP (show 0 < a by linarith)
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (s - a - a) (by linarith)
  have hpair := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have htriple := repeatedSlotTriple U S P a _ a (s - a) s 1 hP h420 hy (Or.inl rfl)
    (by linarith) (by linarith) (by linarith) (by norm_num; linarith) (by intro h; omega)
  norm_num at htriple
  rw [min_eq_right (by linarith : s - a - a ≤ a)] at htriple
  have harg : (-a + (s - a - a) + (s - a - (1 - (s - a) - 2 * s + 2 * a))) / 2 =
      (5 * s - 1 - 7 * a) / 2 := by ring
  rw [harg] at htriple
  unfold windowMass at hpair htriple
  rw [hz] at hpair htriple
  rcases le_total 0 (5 * s - 1 - 7 * a) with h | h
  · rw [max_eq_right (by linarith)] at htriple
    linarith
  · rw [max_eq_left (by linarith)] at htriple
    linarith

/-- Above 8R(s)/5 the triple at (1 + a)/3 bounds the top window through s. -/
theorem large_le_of_top_projection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : 8 / 5 * ((4 * s - 3 / 5) / 11) ≤ a)
    (ha₂ : a ≤ 29 / 215) : P s ≤ (4 * s - 3 / 5) / 11 := by
  by_contra! hex
  have hcap := pairCap_of_excess hP h420 hs₁ hs₂ (by linarith) hex
  have hy := leastPositive_actualPeriod hP (show 0 < a by linarith)
  let τ : ℝ := (1 + a) / 3
  have hτ : τ ≤ s := by dsimp only [τ]; linarith
  have htop := T7.topTriple_le_of_cover hP h420 hy (t := τ) (c := s)
    (by dsimp only [τ]; linarith) hτ (by dsimp only [τ]; linarith) (by linarith)
    (by linarith) (by linarith)
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (s - a - a) (by linarith)
  have hpair := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  unfold windowMass at hpair htop
  rw [hzero] at hpair
  have hmono := profile_monotone hP.toIsProfile (show τ - a ≤ s - a by linarith)
  have hsite := profile_sub_le hP.toIsProfile hτ
  dsimp only [τ] at htop hmono hsite
  linarith

/-- In the middle large band, the unsaturated triple either gives the ramp bound or leaves
a bottom donor above R(s) - 5a/8. -/
theorem donor_floor_of_unsaturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (ha₂ : a ≤ s / 3) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hunsat : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) :
    (4 * s - 3 / 5) / 11 - 5 * a / 8 < P (s - 2 * a) ∧ 19 * a < 8 * (s - (4 * s - 3 / 5) / 11) := by
  have hcap := pairCap_of_excess hP h420 hs₁ hs₂ (by linarith) hex
  have hpair := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hwidth := profile_sub_le hP.toIsProfile (show a ≤ s - 2 * a by linarith)
  rw [hzero] at hwidth
  have hbottom : P (s - a - a) = P (s - 2 * a) := by ring_nf
  unfold windowMass at hpair hunsat
  rw [hbottom] at hpair hunsat
  exact ⟨by linarith, by linarith⟩

/-- The second window and donor bounds suffice for the step-three boxes. -/
theorem profile_le_of_donor_caps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s A K₁ pMax : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (ha₂ : a ≤ s / 3) (hA : a ≤ A) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hunsat : 2 * windowMass P a s + windowMass P a (s - a) ≤ a)
    (hK₁ : windowMass P a (s - a) ≤ K₁) (hp : P (s - 2 * a) ≤ pMax) :
    let Z₁ := min K₁ (A / 4)
    P s ≤ min ((A + Z₁) / 2 + pMax) (A / 2 + Z₁) := by
  let p := P (s - 2 * a)
  let Z₀ := windowMass P a s
  let Z₁ := windowMass P a (s - a)
  have hsum : P s = Z₀ + Z₁ + p := by
    dsimp only [Z₀, Z₁, p, windowMass]
    rw [show s - a - a = s - 2 * a by ring]
    ring
  have hcap := pairCap_of_excess hP h420 hs₁ hs₂ (by linarith) hex
  have hpair₁ := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  change Z₁ + Z₁ ≤ a / 2 at hpair₁
  have hZ : Z₁ ≤ min K₁ (A / 4) := le_min hK₁ (by linarith only [hpair₁, hA])
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 2 * a - a) (by linarith)
  have hbottom : windowMass P a (s - 2 * a) = p := by
    rw [windowMass, hzero, sub_zero]
  have hpair₀ := hcap s (s - 2 * a) (by linarith) (by linarith) (by linarith)
  rw [hbottom] at hpair₀
  change Z₀ + p ≤ a / 2 at hpair₀
  change 2 * Z₀ + Z₁ ≤ a at hunsat
  change p ≤ pMax at hp
  dsimp only
  exact le_min (by linarith only [hsum, hZ, hA, hunsat, hp])
    (by linarith only [hsum, hZ, hA, hpair₀])

/-- The small-order saturated triples are bounded by the window ranks and the short-prefix
packing rows. -/
private theorem small_triple_bound {s a z₀ z₁ p : ℝ} {e g₀ g₁ : ℕ}
    (he : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (ha₂ : a ≤ s / 3) (hg₁ : 1 ≤ g₁) (hgg : g₁ ≤ g₀) (hcard : 2 * g₀ + g₁ = e + 1)
    (hpair₁ : z₁ ≤ a / 4) (hpair₂ : z₀ + p ≤ a / 2) (_hpair₃ : z₁ + p ≤ a / 2)
    (hz₀ : (e : ℝ) * z₀ ≤ g₀ * a) (hz₁ : (e : ℝ) * z₁ ≤ g₁ * a)
    (hp : (e : ℝ) * p ≤ s - 3 * a)
    (hshort : (e : ℝ) * (z₁ + p) ≤ s - 2 * a + ((g₁ : ℝ) - 1) * (4 * s - 1 - 4 * a)) :
    z₀ + z₁ + p ≤ (4 * s - 3 / 5) / 11 := by
  have hg₀_hi : g₀ ≤ e := by omega
  have hg₁_hi : g₁ ≤ e := hgg.trans hg₀_hi
  rcases he with rfl | rfl | rfl | rfl <;>
    interval_cases g₀ <;> interval_cases g₁ <;>
    first | omega | (norm_num at *; linarith)

/-- In the middle large band a saturated triple contradicts excess on the ramp. -/
theorem saturated_triple_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (ha₂ : a ≤ s / 3) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hsat : a < 2 * windowMass P a s + windowMass P a (s - a)) : False := by
  classical
  have ha : 0 < a := by linarith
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
  have hδ : 0 < δ := by dsimp only [δ, z₀, z₁]; linarith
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
  have hgg : (A 2).card ≤ (A 0).card := Finset.card_le_card (hnest 2 0 (by simp [t]; linarith))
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
    (t := s - 2 * a) (by linarith) (by linarith) (by linarith) hθ
    (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 2⟩) hpure
  have hed : 0 ≤ (e : ℝ) * δ := mul_nonneg hE.le hδ.le
  change (e : ℝ) * p ≤ max 0 (s - 2 * a - a) + (((A 2).card : ℝ) - 1) * max 0 (s - 2 * a - H) at hp
  rw [max_eq_right (by linarith : 0 ≤ s - 2 * a - a),
    max_eq_left (show s - 2 * a - H ≤ 0 by dsimp only [H]; linarith), mul_zero, add_zero] at hp
  have hp' : (e : ℝ) * p ≤ s - 3 * a := by dsimp only [p]; linarith
  have hcap := pairCap_of_excess hP h420 hs₁ hs₂ (by linarith) hex
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (s - 2 * a - a) (by linarith)
  have hbottom : windowMass P a (s - 2 * a) = p := by unfold windowMass; rw [hzero, sub_zero]
  have hsecond : windowMass P a (s - a) = P (s - a) - p := by
    simp only [windowMass, p, show s - a - a = s - 2 * a by ring]
  have hPsum : P s = z₀ + z₁ + p := by dsimp only [z₀, z₁]; rw [hsecond, windowMass]; ring
  have hpair₁ : z₁ ≤ a / 4 := by
    have h := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
    dsimp only [z₁]
    linarith
  rcases lt_or_ge e 16 with he₁₆ | he₁₆
  · have hb := hev.mono fun _ hn => hn.2.1
    have hsmall := small_orders he₈ he₁₆ (not_dvd_of_label hb₀ hb h420)
    have hpair₂ : z₀ + p ≤ a / 2 := by
      have h := hcap s (s - 2 * a) (by linarith) (by linarith) (by linarith)
      rwa [hbottom] at h
    have hpair₃ : z₁ + p ≤ a / 2 := by
      have h := hcap (s - a) (s - 2 * a) (by linarith) (by linarith) (by linarith)
      rwa [hbottom] at h
    have hT₂n : ∀ᶠ n in U, T 2 n ≤ n := by
      filter_upwards [hT₂.eventually (gt_mem_nhds (show s - a < 1 by linarith)),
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
    rw [max_eq_right (by linarith : 0 ≤ s - a - a)] at hshort
    have hwidth : max 0 (s - a - H) ≤ 4 * s - 1 - 4 * a := by
      dsimp only [H]
      exact max_le (by linarith) (by linarith)
    have hshort' : (e : ℝ) * (z₁ + p) ≤ s - 2 * a + (((A 2).card : ℝ) - 1) * (4 * s - 1 - 4 * a) := by
      dsimp only [z₁]
      rw [hsecond, sub_add_cancel]
      linarith [mul_le_mul_of_nonneg_left hwidth hg]
    have hbnd := small_triple_bound hsmall hs₁ hs₂ ha₁ ha₂ hg₁ hgg hcard' hpair₁ hpair₂ hpair₃
      hz₀ hz₁ hp' hshort'
    linarith
  · have he₁₆' : (16 : ℝ) ≤ e := by exact_mod_cast he₁₆
    have hdB : δ ≤ a / e := (le_div_iff₀ hE).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ hδ).mp heδ)
    have hpB : p ≤ (s - 3 * a) / e := (le_div_iff₀ hE).mpr (by linarith)
    have hq : 0 ≤ s - 5 * a / 2 := by linarith
    have hsum' : a / e / 2 + (s - 3 * a) / e = (s - 5 * a / 2) / e := by ring
    have hmass : P s ≤ 5 * a / 8 + a / e / 2 + (s - 3 * a) / e := by
      have hd : δ = 2 * z₀ + z₁ - a := rfl
      linarith
    have hmass' : P s ≤ 5 * a / 8 + (s - 5 * a / 2) / e := by
      linarith only [hmass, hsum']
    have hdiv' := div_le_div_of_nonneg_left hq (by norm_num : (0 : ℝ) < 16) he₁₆'
    linarith

/-- The remaining large scales have an unsaturated triple and a donor above the packing floor. -/
def LargeGaps : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    4 / 3 * ((4 * s - 3 / 5) / 11) < a → a < s / 3 →
    19 * a < 8 * (s - (4 * s - 3 / 5) / 11) →
    2 * windowMass P a s + windowMass P a (s - a) ≤ a →
    (4 * s - 3 / 5) / 11 - 5 * a / 8 < P (s - 2 * a) →
    P s ≤ (4 * s - 3 / 5) / 11

/-- The closed sub-bands and the remaining gap give the large range needed by row 22. -/
theorem large_of_gaps (hgaps : LargeGaps) : Range (1 / 10) (29 / 215) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  have h420 := hclass.mono fun _ h => h.1
  rcases le_or_gt a (4 / 3 * ((4 * s - 3 / 5) / 11)) with hsmall | hsmall
  · exact large_le_of_three_pairs hP h420 hs₁ hs₂ ha₁ hsmall
  rcases le_or_gt (s / 3) a with hmid | hmid
  · rcases le_or_gt a (8 / 5 * ((4 * s - 3 / 5) / 11)) with hupper | hupper
    · exact large_le_of_two_windows hP h420 hs₁ hs₂ hmid hupper
    · exact large_le_of_top_projection hP h420 hs₁ hs₂ hupper.le ha₂
  · by_contra! hex
    rcases le_or_gt (2 * windowMass P a s + windowMass P a (s - a)) a with hunsat | hsat
    · obtain ⟨hp, ha⟩ := donor_floor_of_unsaturated hP h420 hs₁ hs₂ hsmall.le hmid.le hex hunsat
      exact hex.not_ge (hgaps U S P a s hP hclass hs₁ hs₂ hsmall hmid ha hunsat hp)
    · exact saturated_triple_false hP h420 hs₁ hs₂ hsmall.le hmid.le hex hsat

end Erdos361.Row22
