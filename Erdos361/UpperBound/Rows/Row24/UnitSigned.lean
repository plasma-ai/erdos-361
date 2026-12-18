module

public import Erdos361.Certificates.Row24Signed.Sound
public import Erdos361.UpperBound.Rows.Row24.PackingRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: interpreting signed unit-donor certificates

The witness checker proves the affine conditions on the indicated cell.
Here each recognized row is a profile inequality. The dense words use
three distinct slots reaching the half-dense donor.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem windowTerms_value (x : Point) (P : ℝ → ℝ) (t : Form) :
    termsValue (windowTerms t) (fun f => P (f.val x)) = windowMass P x.a (t.val x) := by
  simp [windowTerms, termsValue, windowMass, sub_eq_add_neg]

theorem denseTerms_value (x : Point) (P : ℝ → ℝ) (ts : List Form) :
    termsValue (ts.flatMap windowTerms) (fun f => P (f.val x)) =
      ∑ i : Fin ts.length, windowMass P x.a ((ts.get i).val x) := by
  have hsum (us : List Form) : termsValue (us.flatMap windowTerms) (fun f => P (f.val x)) =
      (us.map fun t => windowMass P x.a (t.val x)).sum := by
    induction us with
    | nil => simp [termsValue]
    | cons t us ih =>
      rw [List.flatMap_cons, termsValue_append, windowTerms_value, ih]
      rfl
  simpa only [← List.ofFn_getElem_eq_map, List.sum_ofFn, List.get_eq_getElem] using hsum ts

/-- On a checked cell of the unit donor, the signed rows force the ramp bound. -/
theorem profile_le_of_unit_signed (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 2 * P (s - 3 * a))
    {c : Cell} {cert : Certificate} (hok : cert.ok c = true)
    (hcs : ∀ f ∈ c.constraints, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩) :
    P s ≤ (5 * s - 1) / 11 := by
  let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hspan := D.span
  simp only [hd, hk, Nat.cast_one, one_mul] at hspan
  have hb : a < D.b := by linarith
  have hleft (h : ℕ) : (left h).val x = D.left h := by
    rw [val_left]
    norm_num [x, A10.PrefixDonor.left, hd, hk]
    ring
  have hright (h : ℕ) : (right h).val x = D.right h := by
    rw [val_right]
    norm_num [x, A10.PrefixDonor.right, hd, hk]
  suffices h : P (cutoff.val x) ≤ ramp.val x by simpa only [val_cutoff, val_ramp, x] using h
  refine Certificate.sound hok hcs (fun t ht => hz t (by linarith)) ?_
  rintro ⟨row, w, proofs⟩ _ hshape hg
  change ∀ f ∈ row.gates, 0 ≤ f.val x at hg
  cases row with
  | mono u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    have hle := profile_monotone hP.toIsProfile huv
    simpa [Row.terms, termsValue, Row.cost, x, sub_eq_add_neg] using sub_nonpos.mpr hle
  | site u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simpa [Row.terms, termsValue, Row.cost, x, sub_eq_add_neg] using profile_sub_le hP.toIsProfile huv
  | empty u v h j =>
    simp only [Row.shapeOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hshape
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    have hu := hg (u.sub (((Form.const 1).sub (right h)).smul (1 / (j : ℚ)))) (by simp [Row.gates])
    have hv := hg ((((Form.const 1).sub (left h)).smul (1 / (j : ℚ))).sub v) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hright, one_div_mul_eq_div, sub_nonneg] at hu
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hleft, one_div_mul_eq_div, sub_nonneg] at hv
    have hle := Row6.o2_unit_empty hP D hd (by simpa [hk] using hshape.1) hshape.2 huv hu hv
    simpa [Row.terms, termsValue, Row.cost, x, sub_eq_add_neg] using hle
  | filled u v h =>
    simp only [Row.shapeOK, Nat.ble_eq] at hshape
    have huv := hg (v.sub u) (by simp [Row.gates])
    have hu := hg (u.sub (left h)) (by simp [Row.gates])
    have hv := hg ((right h).sub v) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simp only [Form.val_sub, sub_nonneg, hleft] at hu
    simp only [Form.val_sub, sub_nonneg, hright] at hv
    have hstart : 0 ≤ D.left h := ge_of_tendsto' (D.lower_limit h) fun _ => by positivity
    have hle := Row6.o2_unit_fill hP D hd (by simpa [hk] using hshape) (hstart.trans hu) huv hu hv
    simpa [Row.terms, termsValue, Row.cost, x, sub_eq_add_neg] using hle
  | zeroUpper t =>
    have hlt := hg (least.sub t) (by simp [Row.gates])
    simp only [Form.val_sub, val_least, sub_nonneg] at hlt
    simpa [Row.terms, termsValue, Row.cost, x] using (hz _ hlt).le
  | zeroLower t =>
    simpa [Row.terms, termsValue, Row.cost] using neg_nonpos.mpr (profile_nonneg hP.toIsProfile (t.val x))
  | donorUpper t =>
    have ht := hg ((cutoff.sub (least.smul 3)).sub t) (by simp [Row.gates])
    simp only [Form.val_sub, val_cutoff, Form.val_smul, val_least, Rat.cast_ofNat, sub_nonneg] at ht
    simpa [Row.terms, termsValue, Row.cost, x] using profile_monotone hP.toIsProfile ht
  | donorLower t =>
    have ht := hg (t.sub (least.add span)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, sub_nonneg] at ht
    have hle := profile_monotone hP.toIsProfile (show D.b ≤ t.val x by linarith)
    rw [← D.mass_eq] at hle
    simpa [Row.terms, termsValue, Row.cost, x] using neg_le_neg hle
  | donorSlope t =>
    have ht := hg ((least.add span).sub t) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, sub_nonneg] at ht
    have hle := profile_sub_le hP.toIsProfile (show t.val x ≤ D.b by linarith)
    rw [← D.mass_eq] at hle
    simp [Row.terms, termsValue, Row.cost]
    linarith
  | pair u v =>
    have hu := hg u (by simp [Row.gates])
    have hv := hg v (by simp [Row.gates])
    have hbud := hg ((least.add (.const 1)).sub (u.add v)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, Form.val_const, Rat.cast_one, sub_nonneg] at hbud
    have hle := twoSlots U S P a _ a hP (leastPositive_actualPeriod hP ha) (u.val x) (v.val x)
      hu hv (by linarith)
    simpa [Row.terms, termsValue_append, windowTerms_value, Row.cost, x] using hle
  | dense ts i j k =>
    simp only [Row.shapeOK, decide_eq_true_eq] at hshape
    obtain ⟨hi, hj, hk', hij, hik, hjk⟩ := hshape
    let v (l : Fin ts.length) := ts[l.val].val x
    have hv (l : Fin ts.length) : 0 ≤ v l := hg (ts.get l) (by simp [Row.gates])
    have hbud := hg ((least.add (.const 1)).sub (Form.sum ts)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, Form.val_const, Rat.cast_one, sub_nonneg] at hbud
    have hsum : (∑ l, v l) = (Form.sum ts).val x := by
      simp only [v, Form.val_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    have hreach (l : ℕ) (hl : l ∈ [i, j, k]) (hlt : l < ts.length) : D.b ≤ v ⟨l, hlt⟩ := by
      have hmem := List.mem_map_of_mem (f := fun l => (ts.getD l (.const 0)).sub (least.add span)) hl
      have ht := hg ((ts.getD l (.const 0)).sub (least.add span))
        (by simp only [Row.gates, List.mem_append, hmem, or_true])
      rw [List.getD_eq_getElem _ _ hlt] at ht
      simp only [Form.val_sub, Form.val_add, val_least, val_span, sub_nonneg] at ht
      change D.b ≤ (ts[l]).val x
      linarith
    have hle := densePrefix_word_le hP h420 ha hb (by rw [← D.mass_eq]; exact hw)
      v hv (by rw [hsum]; linarith)
      (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk'⟩)
      (fun h => hij (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h))
      (fun h => hjk (congrArg Fin.val h))
      (hreach i (by simp) hi) (hreach j (by simp) hj) (hreach k (by simp) hk')
    simpa [Row.terms, denseTerms_value, Row.cost, v, x] using hle

  | emptyThree _ _ _ _ => simp [Row.shapeOK] at hshape
  | purity _ _ _ => simp [Row.shapeOK] at hshape
  | copies _ _ _ => simp [Row.shapeOK] at hshape
  | windowMono _ _ => simp [Row.shapeOK] at hshape
  | growth _ _ => simp [Row.shapeOK] at hshape
  | fourCopies _ _ _ => simp [Row.shapeOK] at hshape

/-- The checked unit-donor cell constraints follow from its affine scale bounds, span and
threshold. The appended nonnegative coordinates are available to the Farkas checker. -/
theorem unitCell_constraints (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hd : D.d = 1) (hk : D.k = 1)
    (ha : 0 < a) (hs : s ≤ 1) (hp : 0 < P (s - 3 * a))
    (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hw : D.b - a ≤ 2 * P (s - 3 * a)) (c : Cell)
    (hsLo : (c.sLo : ℝ) ≤ s) (hsHi : s ≤ (c.sHi : ℝ))
    (haLo : (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a)
    (haHi : a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s)
    (hbelow : ∀ h, 2 ≤ h → h ≤ c.threshold → D.right h ≤ 1)
    (habove : ∀ h, c.threshold < h → 1 ≤ D.left h) :
    ∀ f ∈ c.constraints, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
  have hspan := D.span
  simp only [hd, hk, Nat.cast_one, one_mul] at hspan
  have hroom := D.b_le
  have hleft (h : ℕ) : (left h).val x = D.left h := by
    rw [val_left]
    norm_num [x, A10.PrefixDonor.left, hd, hk]
    ring
  have hright (h : ℕ) : (right h).val x = D.right h := by
    rw [val_right]
    norm_num [x, A10.PrefixDonor.right, hd, hk]
  intro f hf
  change 0 ≤ f.val x
  change f ∈ c.base ++ _ at hf
  rcases List.mem_append.mp hf with hf | hf
  · simp only [Cell.base, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_cutoff,
        val_mass, val_span, val_ramp, Rat.cast_ofNat, Rat.cast_one, sub_nonneg] <;> linarith
  · rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
      unfold Cell.block
      split_ifs with hi
      · simp only [Form.val_sub, Form.val_const, Rat.cast_one, hright, sub_nonneg]
        exact hbelow (i + 2) (by omega) hi
      · simp only [Form.val_sub, Form.val_const, Rat.cast_one, hleft, sub_nonneg]
        exact habove (i + 2) (lt_of_not_ge hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- The evidence for all twelve thresholds proves the ramp on its entire trapezoid for a
unit donor with parameter one. -/
theorem profile_le_of_unit_strip (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 1)
    (ha : 1 / 11 ≤ a) (hs : s ≤ 1) (hp : 0 < P (s - 3 * a))
    (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hw : D.b - a ≤ 2 * P (s - 3 * a)) (c : Cell) (caseAt : ℕ → Evidence)
    (hchecked : ∀ h : ℕ, 1 ≤ h → h ≤ 12 → (caseAt h).ok (c.withThreshold h) = true)
    (hsLo : (c.sLo : ℝ) ≤ s) (hsHi : s ≤ (c.sHi : ℝ))
    (haLo : (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a)
    (haHi : a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s) :
    P s ≤ (5 * s - 1) / 11 := by
  have hdvd : D.d ∣ 420 := by rw [hd]; exact one_dvd _
  obtain ⟨q, hq, hleft, hright⟩ := packingDonor_threshold hP D h420 hdvd ha hp
  let h := max 1 (q - 1)
  have hh₀ : 1 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  have hcs := unitCell_constraints D hd hk (by linarith) hs hp hfloor hw (c.withThreshold h)
    hsLo hsHi haLo haHi (fun k hk' hkh => by
      change k ≤ h at hkh
      exact hright k (by omega) (by simpa [hk] using hk')
        (by
          have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
          exact Subsingleton.elim _ _))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega))
  have hc := hchecked h hh₀ hh₁
  cases he : caseAt h with
  | empty ws =>
    rw [he] at hc
    exact ((c.withThreshold h).false_of_empty hc hcs).elim
  | rows cert =>
    rw [he] at hc
    exact profile_le_of_unit_signed hP h420 (by linarith) D hd hk hp hw hc hcs

end Erdos361.Row24
