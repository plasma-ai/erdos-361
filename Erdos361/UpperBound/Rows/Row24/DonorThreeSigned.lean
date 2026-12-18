module

public import Erdos361.UpperBound.Rows.Row24.DonorThreeWords
public import Erdos361.UpperBound.Rows.Row24.UnitSigned
import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: interpreting the parameter-three signed certificates -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem val_leftThree (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 3)
    (h : ℕ) : (leftThree h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.left h := by
  norm_num [leftThree, A10.PrefixDonor.left, hd, hk]

theorem val_rightThree (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 3)
    (h : ℕ) : (rightThree h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.right h := by
  norm_num [rightThree, A10.PrefixDonor.right, hd, hk]

/-- A checked signed sum for the parameter-three donor forces the ramp bound. -/
theorem profile_le_of_three_signed (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (_hs : s ≤ 4 / 9)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 3)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 4 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1)
    {cs : List Form} {cert : Certificate} (hok : cert.okWith cs Row.shapeThreeOK = true)
    (hcs : ∀ f ∈ cs, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩) :
    P s ≤ (5 * s - 1) / 11 := by
  let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hstep := Row6.smallStep_above_prefixTop hP hy (by decide : 1 ≤ 1) (by decide : 1 < 8) hdata
  have hleft (h : ℕ) : (leftThree h).val x = D.left h := val_leftThree D hd hk h
  have hright (h : ℕ) : (rightThree h).val x = D.right h := val_rightThree D hd hk h
  suffices h : P (cutoff.val x) ≤ ramp.val x by simpa only [val_cutoff, val_ramp, x] using h
  refine Certificate.soundWith (x := x) hok hcs (fun t ht => hz t (by linarith)) ?_
  rintro ⟨row, w, proofs⟩ _ hshape hg
  cases row with
  | mono u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    have hle := profile_monotone hP.toIsProfile huv
    simpa [Row.terms, termsValue, Row.cost, sub_eq_add_neg] using sub_nonpos.mpr hle
  | site u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simpa [Row.terms, termsValue, Row.cost, sub_eq_add_neg] using profile_sub_le hP.toIsProfile huv
  | emptyThree u v h j =>
    simp only [Row.shapeThreeOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hshape
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    have hu := hg (u.sub (((Form.const 1).sub (rightThree h)).smul (1 / (j : ℚ)))) (by simp [Row.gates])
    have hv := hg ((((Form.const 1).sub (leftThree h)).smul (1 / (j : ℚ))).sub v) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hright, one_div_mul_eq_div, sub_nonneg] at hu
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hleft, one_div_mul_eq_div, sub_nonneg] at hv
    have hle := Row6.o2_unit_empty hP D hd (by simpa [hk] using hshape.1) hshape.2 huv hu hv
    simpa [Row.terms, termsValue, Row.cost, sub_eq_add_neg] using hle
  | zeroUpper t =>
    have hlt := hg (least.sub t) (by simp [Row.gates])
    simp only [Form.val_sub, val_least, sub_nonneg, x] at hlt
    simpa [Row.terms, termsValue, Row.cost, x] using (hz _ hlt).le
  | zeroLower t =>
    simpa [Row.terms, termsValue, Row.cost] using neg_nonpos.mpr (profile_nonneg hP.toIsProfile (t.val x))
  | donorUpper t =>
    have ht := hg ((cutoff.sub (least.smul 3)).sub t) (by simp [Row.gates])
    simp only [Form.val_sub, val_cutoff, Form.val_smul, val_least, Rat.cast_ofNat, sub_nonneg, x] at ht
    simpa [Row.terms, termsValue, Row.cost, x] using profile_monotone hP.toIsProfile ht
  | donorLower t =>
    have ht := hg (t.sub (least.add span)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, sub_nonneg, x] at ht
    have hle := profile_monotone hP.toIsProfile (show D.b ≤ t.val x by linarith)
    rw [← D.mass_eq] at hle
    simpa [Row.terms, termsValue, Row.cost, x] using neg_le_neg hle
  | purity u v w =>
    have hu := hg u (by simp [Row.gates])
    have hv := hg v (by simp [Row.gates])
    have hw' := hg w (by simp [Row.gates])
    have hbud := hg (((least.add (.const 1)).sub span).sub ((u.add v).add w)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, Form.val_const, Rat.cast_one, x] at hbud
    have hle := packingDonor_purity_triple hP h420 ha D.b_ge
      (by linarith [D.b_le]) hstep hu hv hw' (by linarith)
    simpa [Row.terms, termsValue_append, windowTerms_value, Row.cost, x, add_assoc] using hle
  | copies shape slots margin =>
    simp only [Row.shapeThreeOK, decide_eq_true_eq] at hshape
    let r (i : Fin slots.length) := slots[i.val].1
    let t (i : Fin slots.length) := slots[i.val].2.val x
    have hr : List.ofFn r = shape.copies :=
      (List.ofFn_getElem_eq_map slots Prod.fst).trans hshape.1
    have ht (i : Fin slots.length) : 0 ≤ t i := by
      apply hg
      simp only [Row.gates, List.append_assoc, List.mem_append]
      exact Or.inl (List.mem_map_of_mem (f := Prod.snd) (List.getElem_mem i.isLt))
    have hsum : (∑ i, t i) = (Form.sum (slots.map Prod.snd)).val x := by
      rw [Form.val_sum, List.map_map]
      simp only [t, ← List.ofFn_getElem_eq_map, List.sum_ofFn, Function.comp_apply]
    have hbud := hg ((least.add (.const 1)).sub (Form.sum (slots.map Prod.snd))) (by simp [Row.gates])
    have hreach (i : Fin slots.length) : r i * D.b < t i := by
      have h := hg ((slots[i.val].2.sub ((least.add span).smul slots[i.val].1)).sub (.const margin))
        (by
          simp only [Row.gates, List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (List.mem_map_of_mem (List.getElem_mem i.isLt))))
      have hmargin : (0 : ℝ) < margin := by exact_mod_cast hshape.2
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_span,
        Rat.cast_natCast, x] at h
      rw [show a + (D.b - a) = D.b by ring] at h
      dsimp only [r, t]
      linarith
    have hle := threeWord_le hP h420 ha hp hw hy hdata shape r hr t ht hreach (by
      rw [hsum]
      simp only [Form.val_sub, Form.val_add, val_least, Form.val_const, Rat.cast_one, x] at hbud
      linarith)
    simp only [Row.terms, denseTerms_value, Row.cost, val_least, List.get_eq_getElem]
    have hl := congrArg List.sum (List.ofFn_getElem_eq_map (slots.map Prod.snd)
      (fun f : Form => windowMass P x.a (f.val x)))
    rw [List.sum_ofFn, List.map_map] at hl
    have hr' := congrArg List.sum (List.ofFn_getElem_eq_map slots
      ((fun f : Form => windowMass P x.a (f.val x)) ∘ Prod.snd))
    rw [List.sum_ofFn] at hr'
    rw [hl, ← hr']
    exact hle
  | empty _ _ _ _ => simp [Row.shapeThreeOK] at hshape
  | filled _ _ _ => simp [Row.shapeThreeOK] at hshape
  | dense _ _ _ _ => simp [Row.shapeThreeOK] at hshape
  | donorSlope _ => simp [Row.shapeThreeOK] at hshape
  | pair _ _ => simp [Row.shapeThreeOK] at hshape
  | windowMono _ _ => simp [Row.shapeThreeOK] at hshape
  | growth _ _ => simp [Row.shapeThreeOK] at hshape
  | fourCopies _ _ _ => simp [Row.shapeThreeOK] at hshape

end Erdos361.Row24
