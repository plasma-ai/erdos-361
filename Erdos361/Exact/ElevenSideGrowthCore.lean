module

public import Erdos361.Exact.ElevenSideData
import all Erdos361.UpperBound.Rows.Row21.LeftGrowth
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict growth estimates above three tenths

In the finite quotient case through s/5, rescale the numerical
inequalities to three tenths. This gives the homogeneous bound 2s/11,
strictly below the ramp. Above s/5 the fourth window exhausts the
remaining prefix, and the rank estimate suffices outside order thirteen.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row21 Shared

private theorem bridge_strict {e j : ℕ} {s a X Y p : ℝ} (hs : 3 / 10 < s)
    (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ s / 5) (he : 0 < e) (hj : 1 ≤ j)
    (horders : 16 ≤ e ∨ ((e = 8 ∨ e = 9) ∧ j ≤ 1) ∨ ((e = 11 ∨ e = 13) ∧ j ≤ 2))
    (hX : X ≤ a / 4) (hXY : X + Y ≤ a / 2)
    (hY : ((2 * j - 1 : ℕ) : ℝ) * a ≤ e * Y) (hp : p * e ≤ j * (s - 4 * a)) :
    a / 2 + X + p < bound s := by
  let r := (3 / 10) / s
  have hs₀ : 0 < s := by linarith
  have hr : 0 < r := div_pos (by norm_num) hs₀
  have hr₁ : r ≤ 1 := (div_le_one hs₀).mpr hs.le
  have hrs : r * s = 3 / 10 := div_mul_cancel₀ _ hs₀.ne'
  have hb := bridge_finite (s := 3 / 10) (a := r * a) (X := r * X) (Y := r * Y)
    (p := r * p) le_rfl
    (by linarith only [hrs, hr₁, mul_le_mul_of_nonneg_left ha₀ hr.le])
    (by linarith only [hrs, mul_le_mul_of_nonneg_left ha₁ hr.le])
    he hj horders
    (by linarith only [mul_le_mul_of_nonneg_left hX hr.le])
    (by linarith only [mul_le_mul_of_nonneg_left hXY hr.le])
    (by linarith only [mul_le_mul_of_nonneg_left hY hr.le])
    (by rw [← hrs]; linarith only [mul_le_mul_of_nonneg_left hp hr.le])
  refine lt_of_le_of_lt (b := 2 * s / 11) ((mul_le_mul_iff_of_pos_left hr).mp ?_) ?_
  · unfold bound at hb
    linarith only [hrs, hb]
  · unfold bound
    linarith only [hs]

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Both growth regions use the doubled pair bound and a strict cost
for the interval below the first four windows. -/
theorem eleven_side_growth (D : ElevenSideData U S P a s) (ha₀ : (6 * s - 1) / 15 ≤ a)
    (ha₁ : a ≤ 8 / 125) (hd : WindowPairCap P a)
    (hp : 7 * a / 8 + P (s - 4 * a) < bound s) : False := by
  have hs := D.hl
  have ha := D.ha
  have hP := D.hP
  have hex := D.hm
  obtain ⟨hX, hscore⟩ := firstThree_profile (P := P) hs.le le_rfl ha₀ ha₁
    (fun u v hu _ hv _ => hd u v hu hv)
  let q := s - 3 * a
  have hqa : a ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := ha.le.trans hqa
  have hspan : q - a = s - 4 * a := by dsimp [q]; ring
  have hXY := hd (s - a) (2 * q) (by linarith) (by linarith) (by dsimp [q]; linarith)
  change P s ≤ a / 2 + windowMass P a (s - a) + P q at hscore
  rcases Row3.doubled_dichotomy (q := q) hP ha D.hD hq (by dsimp [q]; linarith) with hgrow |
    ⟨e, B, he, heD, hB₀, hY, hPq, hmiss, htail, hlab, hrep⟩
  · have hw : windowMass P a q = P q - P (s - 4 * a) := by rw [windowMass, hspan]
    linarith only [hX, hscore, hXY, hgrow, hw, hp, hex]
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hwidth := hPq q hqa le_rfl
  rw [hspan] at hwidth
  rcases le_total a (s / 5) with hbridge | hstrip
  · apply (not_lt_of_ge (hex.ge.trans hscore))
    refine bridge_strict hs ha₀ hbridge he hj ?_ hX hXY hY hwidth
    rcases le_or_gt 16 e with h | h
    · exact Or.inl h
    have hqa₂ : a ≤ 2 * q := by linarith
    have hsmall := bridge_small_orders he h heD
    rw [← or_assoc] at hsmall
    rcases hsmall with hc | hp
    · refine Or.inr (Or.inl ⟨hc, bridge_composite_rank hc D.hD hB₀ hmiss ?_⟩)
      have ht := Row3.nsmul_tail ha.le hqa₂ htail hrep 4 1 (by norm_num; dsimp [q]; linarith)
      filter_upwards [hP.omits, ht] with n hn ht hnB
      exact hn (ht n hnB (by simp))
    · refine Or.inr (Or.inr ⟨hp, ?_⟩)
      let _ : Fact (Nat.Prime e) := ⟨by rcases hp with rfl | rfl <;> decide⟩
      have ht := Row3.nsmul_tail ha.le hqa₂ htail hrep 5 1 (by norm_num; dsimp [q]; linarith)
      obtain ⟨n, hn, ht⟩ := (hP.omits.and ht).exists
      exact bridge_prime_rank (by omega) hB₀ fun h => hn (ht n h (by simp))
  have hm := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)).1 (show 2 * q ≤ s - a by dsimp [q]; linarith)
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hY' : (2 * (B.card : ℝ) - 1) * a ≤ e * windowMass P a (2 * q) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ 2 * B.card), Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] using hY
  have hjR : (8 : ℝ) * B.card ≤ e + 4 := by
    apply (mul_le_mul_iff_of_pos_right ha).mp
    linarith only [hY', mul_le_mul_of_nonneg_left (hm.trans hX) heR.le]
  have hj' : 8 * B.card ≤ e + 4 := by exact_mod_cast hjR
  have hw : 0 ≤ s - 4 * a := by linarith
  unfold bound at hex
  by_cases he₁₃ : e = 13
  · subst e
    rcases (show B.card = 1 ∨ B.card = 2 by omega) with hj₁ | hj₂
    · rw [hj₁] at hwidth
      norm_num at hwidth
      linarith only [hscore, hwidth, hX, hs, ha₁, hex]
    obtain ⟨r, hr, rfl⟩ : ∃ r, r ≠ 0 ∧ B = {0, r} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hj₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB₀
      rcases hB₀ with rfl | rfl
      · exact ⟨v, huv.symm, rfl⟩
      · exact ⟨u, huv, Finset.pair_comm _ _⟩
    have hf := thirteen_growth_floor hP hr hq ha hmiss htail
    have hp' := thirteen_growth_prefix hP hr hqa hq hlab hf
    rw [hspan] at hp'
    rcases le_total (q - (1 - 2 * q) / 10) 0 with h | h
    · rw [max_eq_left h] at hp'
      linarith only [hscore, hp', hX, hs, ha₁, hex]
    · rw [max_eq_right h] at hp'
      dsimp [q] at hscore hp'
      linarith only [hscore, hp', hX, hs, ha₁, hex]
  · have hj'' : (36 : ℝ) * B.card ≤ 5 * e := by exact_mod_cast growth_rank heD he₁₃ hj'
    have hprod := mul_le_mul_of_nonneg_right hj'' hw
    have hp' : P q ≤ (5 / 36) * (s - 4 * a) :=
      (mul_le_mul_iff_of_pos_right heR).mp (by linarith only [hprod, hwidth])
    linarith only [hscore, hp', hX, hs, ha₁, hex]

end Erdos361.Reciprocal
