module

public import Erdos361.UpperBound.Rows.Row21.Basic

import Erdos361.Certificates.A15Powers.Sound
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Order eleven in the terminal sixth power

Normalize the two donor labels to zero and one. The omitted sixth power leaves the target
in one of four labels. The ordinary occupancy gives pure tails, whose complementary floors
and symmetric width bounds close all four targets at the upper cutoff. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.G27

open Shared A1 A15 T6 Certificates Certificates.A15Powers Certificates.T5bSevenfold

private def sixElevenSpec : Spec :=
  ⟨420, 167, 1000, NQ.ofFrac 63 1000, NQ.ofFrac 327 5000, NQ.ofFrac 43 140,
    NQ.ofFrac 5327 30000, NQ.ofFrac 71 1265, []⟩

private def sixElevenWidths : ℕ → List Choice
  | 7 => [⟨7, 1, 0⟩, ⟨6, 1, 0⟩, ⟨5, 1, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩,
      ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 4, 4⟩]
  | 8 => [⟨0, 0, 0⟩, ⟨6, 2, 0⟩, ⟨6, 1, 0⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩,
      ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 0⟩]
  | 9 => [⟨0, 0, 0⟩, ⟨2, 7, 9⟩, ⟨3, 3, 0⟩, ⟨3, 2, 0⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩,
      ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]
  | 10 => [⟨0, 0, 0⟩, ⟨2, 8, 10⟩, ⟨2, 4, 5⟩, ⟨4, 2, 0⟩, ⟨2, 2, 0⟩, ⟨2, 2, 0⟩,
      ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩]
  | _ => []

private theorem sixEleven_checked : ∀ b : Fin 11, 7 ≤ b.val →
    supportScoreOK (sixElevenSpec.gate 11 b.val 2) [0, 1] (sixElevenWidths b.val) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem terminal420_sixfold_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {T : ℕ → ℕ} {b : ZMod 11} {B : Finset (ZMod 11)}
    (hP : StandingProfile U S P a) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hbudget : 6 * t ≤ 1 + a) (hviol : (167 / 1000 : ℝ) * a < windowMass P a t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hfix : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 11) = B)
    (hB₀ : 0 ∈ B) (hj : B.card = 2) (hmiss : b ∉ 6 • B) : P (43 / 140) ≤ 71 / 1265 := by
  classical
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨x, y, hxy, hB⟩ := Finset.card_eq_two.mp hj
  have hzero : (0 : ZMod 11) = x ∨ 0 = y := by
    simpa only [hB, Finset.mem_insert, Finset.mem_singleton] using hB₀
  obtain ⟨r, hr, heq⟩ : ∃ r : ZMod 11, r ≠ 0 ∧ B = {0, r} := by
    rcases hzero with rfl | rfl
    · exact ⟨y, hxy.symm, hB⟩
    · exact ⟨x, hxy, hB.trans (by ext z; simp [or_comm])⟩
  let u := (r⁻¹).val
  let b' := ((u : ZMod 11) * b).val
  have huval : (u : ZMod 11) = r⁻¹ := ZMod.natCast_zmod_val _
  have hu : IsUnit (u : ZMod 11) := by rw [huval]; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hr)
  have hur : (u : ZMod 11) * r = 1 := by rw [huval, inv_mul_cancel₀ hr]
  have hb' : (b' : ZMod 11) = (u : ZMod 11) * b := ZMod.natCast_zmod_val _
  have hbmul : (b' : ZMod 11) * r = b := by
    rw [hb', huval, mul_comm r⁻¹ b, inv_mul_cancel_right₀ hr]
  have hb₇ : 7 ≤ b' := by
    by_contra! hsmall
    apply hmiss
    rw [heq, ← hbmul]
    exact natCast_mul_mem_nsmul_pair r (by omega)
  have hb₁₁ : b' < 11 := ZMod.val_lt _
  let g := sixElevenSpec.gate 11 b' 2
  have hcore (i : ℕ) (hi : i ∈ ([0, 1] : List ℕ)) : ∃ y ∈ B, (u : ZMod 11) * y = i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨0, hB₀, by simp⟩
    · exact ⟨r, by simp [heq], by simpa only [Nat.cast_one] using hur⟩
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order [0, 1] h) :
      ProfileTail U S (u : ZMod g.order) (i : ZMod g.order) (height g h).val := by
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hcore h i hi
    have H := T5b.sevenfold_profile_tail (G := sixElevenSpec) (b := 0) (by decide : 0 < 11)
      (leastPositive_actualPeriod hP (by linarith)) hP.le_atTop hT hz hfix (by decide)
      (by rw [hj]; decide) (by rw [hj]; decide)
      (by norm_num [sixElevenSpec]; linarith)
      (by norm_num [sixElevenSpec, NQ.val_ofFrac]; linarith)
      (by norm_num [sixElevenSpec, NQ.val_ofFrac]; linarith)
      (by norm_num [sixElevenSpec, NQ.val_ofFrac]; linarith) hh hy
    rw [hj] at H
    change ProfileTail U S (1 : ZMod 11) y (height g h).val at H
    exact ProfileTail.transport H le_rfl fun z hz =>
      (one_mul z).trans (hu.mul_left_cancel (hz.trans hy'.symm))
  have hC : (0 : ℝ) ≤ g.cutoff.val := by norm_num [g, Spec.gate, sixElevenSpec, NQ.val_ofFrac]
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC (by decide : 0 < 11) hu
  have htarget : ∀ᶠ n : ℕ in U, (u : ZMod g.order) * (n : ZMod g.order) = g.target :=
    hb.mono fun n hn => by
      change (u : ZMod 11) * (n : ZMod 11) = b'
      rw [hn, hb']
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g [0, 1] w := pure_widthRows_of_tails D hP hu
    (by norm_num [g, Spec.gate, sixElevenSpec, NQ.val_ofFrac]; linarith)
    (by norm_num [g, Spec.gate, sixElevenSpec, NQ.val_ofFrac])
    (by change 0 < b'; omega) hb₁₁ htarget hrows
  have hsub : insert 0 E ⊆ Finset.range 11 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · decide
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range 11).map w).sum = (11 : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbound := supportScore_sound (sixEleven_checked ⟨b', hb₁₁⟩ hb₇) hw
  change ((List.range 11).map w).sum ≤ _ at hbound
  rw [hsum] at hbound
  norm_num [g, Spec.gate, sixElevenSpec, NQ.val_mul, NQ.val_ofFrac, NQ.val_ofNat] at hbound
  linarith

end Erdos361.G27
