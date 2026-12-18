module

public import Erdos361.UpperBound.Rows.Row26.G27DoubledSpecial

import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row26.G27TerminalNineEleven
import Erdos361.UpperBound.Rows.Row26.LeftTransitionNine
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The G27 ninth-power caps

The bottom window is a physical aperture of width at most `W`. The ninth-power rank
bound excludes every quotient of order at least 64 by packing in this aperture. For
each smaller candidate, a sufficiently long power both fills physical tails below the
target and reaches the compatible target residue. The physical tail uses the same
short-window fiber runs as the left transition. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.G27

open Shared A1

private structure NinefoldRow where
  order : ℕ
  rank : ℕ
  pairs : ℕ
  arity : ℕ

private structure NinefoldSpec where
  modulus : ℕ
  rate : ℚ
  low : ℚ
  width : ℚ
  rows : List NinefoldRow

private def NinefoldSpec.rowOK (C : NinefoldSpec) (e j : ℕ) (row : NinefoldRow) : Prop :=
  row.order = e ∧ row.rank = j ∧ 1 ≤ row.arity ∧ 2 * row.pairs ≤ row.arity ∧
  (1 : ℚ) ≤ (e : ℚ) * C.rate ∧
  (327 / 5000 : ℚ) < 2 * row.pairs * ((1 - 2 * (j : ℚ)) * C.width + 2 * e * C.rate * C.low) ∧
  (row.arity : ℚ) * (j * C.width + (1 - e * C.rate) * C.low) < 1 ∧
  ∀ d : Fin 64, 0 < d.val → d.val ∣ e → ¬ d.val ∣ C.modulus →
    d.val + row.arity < row.arity * ((j * d.val + e - 1) / e) + 2

private instance (C : NinefoldSpec) (e j : ℕ) (row : NinefoldRow) :
    Decidable (C.rowOK e j row) := by
  unfold NinefoldSpec.rowOK
  infer_instance

private def NinefoldSpec.exceptional (C : NinefoldSpec) (e j : ℕ) : Prop :=
  e = 11 ∧ j = 2 ∧ C.rate = 59 / 500 ∧ C.low = 63 / 1000 ∧ C.width = 62 / 1125

private instance (C : NinefoldSpec) (e j : ℕ) : Decidable (C.exceptional e j) := by
  unfold NinefoldSpec.exceptional
  infer_instance

private def NinefoldSpec.checked (C : NinefoldSpec) : Prop :=
  2 ∣ C.modulus ∧ 0 < C.low ∧ 0 ≤ C.width ∧ 1 ≤ 9 * C.rate ∧
  (71 / 576 : ℚ) * C.width ≤ C.rate * C.low ∧
  ∀ (e : Fin 64) (j : Fin 9), 0 < e.val → ¬ e.val ∣ C.modulus →
    9 * j.val ≤ e.val + 7 → C.rate * C.low * e.val < j.val * C.width →
    C.exceptional e.val j.val ∨ C.rows.any (fun row => decide (C.rowOK e.val j.val row)) = true

private def terminalNinefold420 : NinefoldSpec :=
  ⟨420, 59 / 500, 63 / 1000, 62 / 1125,
    [⟨13, 2, 2, 12⟩, ⟨22, 3, 1, 11⟩, ⟨29, 4, 1, 10⟩]⟩

private def weakNinefold : NinefoldSpec :=
  ⟨4620, 7 / 60, 623 / 10000, 209 / 3750,
    [⟨13, 2, 2, 12⟩, ⟨23, 3, 1, 11⟩, ⟨29, 4, 2, 10⟩, ⟨38, 5, 1, 10⟩]⟩

private def sharpNinefold : NinefoldSpec :=
  ⟨4620, 1 / 9, 127 / 2000, 58 / 1125, [⟨13, 2, 2, 12⟩, ⟨29, 4, 1, 10⟩]⟩

private theorem weakNinefold_checked : weakNinefold.checked := by
  unfold NinefoldSpec.checked weakNinefold
  decide +kernel

private theorem sharpNinefold_checked : sharpNinefold.checked := by
  unfold NinefoldSpec.checked sharpNinefold
  decide +kernel

private theorem terminalNinefold420_checked : terminalNinefold420.checked := by
  unfold NinefoldSpec.checked terminalNinefold420
  decide +kernel

private theorem target_mem_power {U : Ultrafilter ℕ} {D e h : ℕ} [NeZero e]
    {B : Finset (ZMod e)} {b : ZMod e} (he : 0 < e) (he₆₄ : e < 64)
    (h₁ : 1 ≤ h) (hB₀ : 0 ∈ B) (hD : ∀ᶠ n in U, D ∣ n)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hr : ∀ d : Fin 64, 0 < d.val → d.val ∣ e → ¬ d.val ∣ D →
      d.val + h < h * ((B.card * d.val + e - 1) / e) + 2) :
    b ∈ h • B := by
  classical
  by_contra hmiss
  obtain ⟨d, hd, hd₀, hpre, -, -, hrank, hcard⟩ :=
    kneserZModQuotient e h (fun _ => B) h₁ (fun _ => ⟨0, hB₀⟩)
  have : NeZero d := ⟨hd₀.ne'⟩
  have hz := hrank b (by rwa [sumFinset_const])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hz
  let k := (B.image (ZMod.cast : ZMod e → ZMod d)).card
  have hk : B.card * d ≤ k * e := hcard ⟨0, h₁⟩
  have hdD : ¬ d ∣ D := by
    intro hdiv
    apply hmiss
    obtain ⟨n, hn, hnD⟩ := (hb.and hD).exists
    rw [← sumFinset_const, ← hn]
    refine (hpre _).mpr ?_
    rw [ZMod.cast_natCast hd n, (ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hnD),
      sumFinset_const]
    have h0 : (0 : ZMod d) ∈ B.image (ZMod.cast : ZMod e → ZMod d) :=
      Finset.mem_image.mpr ⟨0, hB₀, ZMod.cast_zero⟩
    simpa only [nsmul_zero] using Finset.nsmul_mem_nsmul (n := h) h0
  have hke : (B.card * d + e - 1) / e ≤ k := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul he, Nat.succ_mul]
    omega
  have hde := Nat.le_of_dvd he hd
  have htest : d + h < h * ((B.card * d + e - 1) / e) + 2 :=
    hr ⟨d, hde.trans_lt he₆₄⟩ hd₀ hd hdD
  have hmul := Nat.mul_le_mul_left h hke
  change h * k + 2 ≤ d + h at hz
  omega

private theorem ninefold_of_aperture {C : NinefoldSpec} (hC : C.checked)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, C.modulus ∣ n)
    (ha₀ : (C.low : ℝ) ≤ a) (ha₁ : a ≤ 327 / 5000) (hat : a < t) (ht₂ : t ≤ 2 * a)
    (hbudget : 9 * t ≤ 1 + a) (hw : t - a ≤ (C.width : ℝ)) :
    windowMass P a t ≤ (C.rate : ℝ) * a := by
  by_contra! hviol
  unfold NinefoldSpec.checked at hC
  obtain ⟨hD₂, hlo, hw₀, hβ, hlarge, hrows⟩ := hC
  have hloR : (0 : ℝ) < C.low := by exact_mod_cast hlo
  have ha : 0 < a := hloR.trans_le ha₀
  have hβR : (1 : ℝ) ≤ 9 * (C.rate : ℝ) := by exact_mod_cast hβ
  have hβ₀ : (0 : ℝ) ≤ C.rate := by linarith
  have hw₀R : (0 : ℝ) ≤ C.width := by exact_mod_cast hw₀
  obtain ⟨e, T, b, _, B, he, hed, -, hj, -, -, hB₀, -, hmiss, -, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 9) hP (leastPositive_actualPeriod hP ha) hD hD₂
      (by decide) (by exact_mod_cast hβR) (by linarith) (by exact_mod_cast hbudget) hviol
  have : NeZero e := ⟨he.ne'⟩
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hb := hfix.mono fun _ hn => hn.1
  have hshort := hfix.mono fun _ hn =>
    And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 (And.intro hn.2.2.2.1 hn.2.2.2.2.1)))
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hshort] with n hn z hz' hzT
    rw [← hn.2.2.2.2]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz' hzT, ZMod.cast_natCast hn.2.2.2.1 z⟩
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hphys := Row3.window_layer hP hT hlab ha.le hat.le le_rfl
  rw [hzero a le_rfl, sub_zero] at hphys
  have hmass : windowMass P a t = P t := by
    rw [windowMass, hzero (t - a) (by linarith), sub_zero]
  have hstrict : (C.rate : ℝ) * C.low * e < (B.card : ℝ) * C.width := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₀ hβ₀) heR.le
    have h₂ := mul_lt_mul_of_pos_right hviol heR
    have h₃ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) B.card)
    rw [hmass] at h₂
    linarith
  have hj' : 9 * B.card ≤ e + 7 := by omega
  have he₆₄ : e < 64 := by
    by_contra! hge
    have hgeR : (64 : ℝ) ≤ e := by exact_mod_cast hge
    have hjR : 9 * (B.card : ℝ) ≤ e + 7 := by exact_mod_cast hj'
    have hrank : (B.card : ℝ) ≤ (71 / 576) * e := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hrank hw₀R
    have hlargeR : (71 / 576 : ℝ) * C.width ≤ (C.rate : ℝ) * C.low := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hlarge
    have h₂ := mul_le_mul_of_nonneg_right hlargeR heR.le
    linarith
  have hj₉ : B.card < 9 := by omega
  have hstrictQ : C.rate * C.low * (e : ℚ) < (B.card : ℚ) * C.width := by exact_mod_cast hstrict
  rcases hrows ⟨e, he₆₄⟩ ⟨B.card, hj₉⟩ he hed hj' hstrictQ with hE | hR
  · obtain ⟨heq, hj₂, hrate, hlo', hw'⟩ := hE
    change e = 11 at heq
    subst e
    rw [hrate] at hviol
    rw [hlo'] at ha₀
    rw [hw'] at hw
    norm_num at hviol ha₀
    have hwR : t - a ≤ 62 / 1125 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hw
    exact terminal420_ninefold_eleven hP ha₀ ha₁ hat hbudget hwR hviol hT hz hshort hB₀ hj₂ hmiss
  obtain ⟨row, -, hr⟩ := List.any_eq_true.mp hR
  obtain ⟨-, -, hh, hgh, hunit, hpairs, hheight, hreach⟩ := of_decide_eq_true hr
  have hJ : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hJR : (1 : ℝ) ≤ B.card := by exact_mod_cast hJ
  have hunitR : (1 : ℝ) ≤ (e : ℝ) * C.rate := by exact_mod_cast hunit
  have hpairsR : (327 / 5000 : ℝ) < (2 : ℝ) * row.pairs *
      ((1 - 2 * (B.card : ℝ)) * C.width + 2 * (e : ℝ) * C.rate * C.low) := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hpairs
  have hheightR : (row.arity : ℝ) *
      ((B.card : ℝ) * C.width + (1 - (e : ℝ) * C.rate) * C.low) < 1 := by exact_mod_cast hheight
  let σ : ℝ := (B.card : ℝ) * (t - a) - e * ((C.rate : ℝ) * a)
  have hgap : (B.card : ℝ) * (t - a) - e * windowMass P a t < σ := by
    dsimp [σ]
    linarith [mul_lt_mul_of_pos_left hviol heR]
  have hposition : (1 - 2 * (B.card : ℝ)) * C.width + 2 * (e : ℝ) * C.rate * C.low ≤
      t - a - 2 * σ := by
    have h₁ := mul_le_mul_of_nonpos_left hw (by linarith : 1 - 2 * (B.card : ℝ) ≤ 0)
    have h₂ := mul_le_mul_of_nonneg_left ha₀ (by positivity : 0 ≤ 2 * (e : ℝ) * C.rate)
    dsimp [σ]
    nlinarith only [h₁, h₂]
  have hcap : a + σ ≤ (B.card : ℝ) * C.width + (1 - e * (C.rate : ℝ)) * C.low := by
    have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) B.card)
    have h₂ := mul_le_mul_of_nonpos_left ha₀ (by linarith : 1 - e * (C.rate : ℝ) ≤ 0)
    dsimp [σ]
    nlinarith only [h₁, h₂]
  have hgp := ha₁.trans_lt (hpairsR.trans_le (mul_le_mul_of_nonneg_left hposition
    (by positivity : 0 ≤ (2 : ℝ) * row.pairs)))
  have hhp := (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) row.arity)).trans_lt hheightR
  have htail := Row26.short_fiber_tail hP he hat hT hz hshort hgap hgh hgp hhp
  have hbmem := target_mem_power he he₆₄ hh hB₀ hD hb hreach
  obtain ⟨n, hn, hbn, hnS⟩ := (htail.and (hb.and hP.omits)).exists
  exact hnS (hn n (hbn.symm ▸ hbmem) (by simp))

/-- The ninth-power cap on the trimmed bottom window on multiples of 420. -/
theorem terminal420_ninefold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000) :
    windowMass P a (min (s - 3 * a) ((1 + a) / 9)) ≤ (59 / 500) * a := by
  let t := min (s - 3 * a) ((1 + a) / 9)
  have ht₁ : t ≤ s - 3 * a := min_le_left _ _
  have ht₂ : t ≤ (1 + a) / 9 := min_le_right _ _
  have hat : a < t := lt_min (by linarith) (by linarith)
  have h := ninefold_of_aperture terminalNinefold420_checked hP hD
    (by norm_num [terminalNinefold420]; linarith) ha₁ hat (by linarith) (by linarith)
    (by norm_num [terminalNinefold420]; linarith)
  norm_num [terminalNinefold420] at h
  exact h

/-- The weak ninth-power cap at the bottom window of the 4620 terminal range. -/
theorem terminal4620_ninefold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : max (623 / 10000) ((9 * s - 1) / 28) ≤ a) (ha₁ : a ≤ 327 / 5000) :
    windowMass P a (s - 3 * a) ≤ (7 / 60) * a := by
  have ha : (623 / 10000 : ℝ) ≤ a := (le_max_left _ _).trans ha₀
  have hb : (9 * s - 1) / 28 ≤ a := (le_max_right _ _).trans ha₀
  have h := ninefold_of_aperture weakNinefold_checked hP hD
    (by norm_num [weakNinefold]; linarith) ha₁ (by linarith : a < s - 3 * a)
    (by linarith) (by linarith) (by norm_num [weakNinefold]; linarith)
  norm_num [weakNinefold] at h
  linarith

/-- The sharp ninth-power cap in the higher 4620 terminal range. -/
theorem terminal4620_ninefold_strong {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 127 / 2000 ≤ a) (ha₁ : a ≤ 327 / 5000) :
    windowMass P a (s - 3 * a) ≤ a / 9 := by
  have h := ninefold_of_aperture sharpNinefold_checked hP hD
    (by norm_num [sharpNinefold]; linarith) ha₁ (by linarith : a < s - 3 * a)
    (by linarith) (by linarith) (by norm_num [sharpNinefold]; linarith)
  norm_num [sharpNinefold] at h
  linarith

/-- The remaining terminal power estimate on multiples of 4620 is the sixfold cap. -/
theorem terminal4620_of_sixfold {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hsix : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
      max (623 / 10000) ((9 * s - 1) / 28) ≤ a → a ≤ 327 / 5000 → Row26.bound s < P s →
      36 * Row26.bound s ≤ 31 * a → windowMass P a (s - 2 * a) ≤ a / 6) :
    ScaledPrefixBound 4620 s (Row26.bound s) (max (623 / 10000) ((9 * s - 1) / 28))
      (327 / 5000) := by
  refine terminal4620_of_powers hs₀ hs₁ fun U S P a hP hD ha ha' hex => ?_
  exact ⟨hsix U S P a hP hD ha ha' hex, terminal4620_ninefold hP hD hs₀ hs₁ ha ha',
    fun ha₀ => terminal4620_ninefold_strong hP hD hs₀ hs₁ ha₀ ha'⟩

end Erdos361.G27
