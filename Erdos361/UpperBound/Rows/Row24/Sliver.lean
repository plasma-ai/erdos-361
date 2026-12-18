module

public import Erdos361.Certificates.Row24Signed.SliverData
public import Erdos361.UpperBound.Rows.Row24.SliverTriple
public import Erdos361.UpperBound.Rows.Row24.X7Types
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the sliver closes the bottom of the packing band -/

@[expose] public section

open Filter

namespace Erdos361.Row24

open Shared Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem sliver_type_mem (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hprod : D.d * D.k ≤ 7) : packingType D ∈ sliverTypes := by
  obtain ⟨b, d, k, r, hb, ht, hmass, hd, hk, hspan, hr, hclass, L, R, hL, hR, hfill⟩ := D
  change d * k ≤ 7 at hprod
  have hd₇ : d ≤ 7 := (Nat.le_mul_of_pos_right _ hk).trans hprod
  have hk₇ : k ≤ 7 := (Nat.le_mul_of_pos_left _ hd).trans hprod
  let _ : NeZero d := ⟨hd.ne'⟩
  have hr₀ : r.val < d := ZMod.val_lt r
  change (⟨d, k, r.val⟩ : X7Type) ∈ sliverTypes
  generalize hr' : r.val = c at hr₀ ⊢
  interval_cases d <;> interval_cases k <;> norm_num at hprod <;>
    interval_cases c <;> simp_all [sliverTypes]

private theorem sliver_constraints (D : PackingPrefix U S P a (s - 3 * a))
    (_hs₀ : 0 ≤ s) (hs₁ : s ≤ 4 / 9) (ha : 0 ≤ a) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ (4 * s - 1) / 8) (hp : 0 < P (s - 3 * a)) {soft : Bool}
    (hf : if soft then
      1 + 4 * a - 3 * s ≤ D.b - a ∧
        (5 * s - 1) / 11 - a ≤ P (s - 3 * a) + ((D.b - a) - (1 + 4 * a - 3 * s)) / 8
      else D.b - a ≤ 1 + 4 * a - 3 * s ∧ (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    {q : ℕ} (hleft : ∀ h, q ≤ h → 1 ≤ D.left h)
    (hright : ∀ h, h < q → 2 * D.k ≤ h → (h : ZMod D.d) * D.r = 0 → D.right h ≤ 1) :
    ∀ f ∈ (packingType D.toPrefixDonor).sliverConstraints q soft,
      0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hspan := D.span
  have hspan' := D.span_hi
  have hroom := D.b_le
  have hba := D.b_ge
  have hm : (1 : ℝ) ≤ (D.d : ℝ) * D.k := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos D.d_pos D.k_pos)
  have hpw : P (s - 3 * a) ≤ D.b - a := by
    linarith only [hspan, mul_le_mul_of_nonneg_right hm hp.le]
  have hw : D.b - a ≤ 1 := by linarith only [hroom, hs₁, ha]
  intro f hfmem
  simp only [X7Type.sliverConstraints, List.append_assoc, List.mem_append] at hfmem
  rcases hfmem with hfmem | hfmem | hfmem | hfmem | hfmem
  · simp only [sliverTriangle, List.mem_cons, List.not_mem_nil, or_false] at hfmem
    rcases hfmem with rfl | rfl | rfl <;>
      norm_num [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_cutoff] <;>
      linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfmem
    rcases hfmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Form.val_sub, Form.val_smul, Form.val_const, val_least, val_cutoff, val_mass,
        val_span, packingType, Rat.cast_mul, Rat.cast_add] <;> linarith
  · cases soft <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, sliverFloor, List.mem_cons,
        List.not_mem_nil, or_false] at hf hfmem <;>
      rcases hfmem with rfl | rfl <;>
      norm_num [sliverWidth, Form.val_sub, Form.val_add, Form.val_smul, Form.val_const,
        val_least, val_cutoff, val_mass, val_span, val_ramp] <;>
      linarith [hf.1, hf.2]
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hfmem
    have hh' := List.mem_filter.mp hh
    obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hh'.1
    have har : 2 * D.k ≤ h := by
      dsimp [packingType] at heq
      omega
    have hres : (h : ZMod D.d) * D.r = 0 := by
      have hh₀ := (ZMod.natCast_eq_zero_iff (h * D.r.val) D.d).mpr
        (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hh'.2))
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hh₀
    simp only [X7Type.cut]
    split_ifs with hhq
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, x7_right_val D.toPrefixDonor, sub_nonneg]
        using hright h hhq har hres
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, x7_left_val D.toPrefixDonor, sub_nonneg]
        using hleft h (le_of_not_gt hhq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfmem
    rcases hfmem with rfl | rfl | rfl | rfl <;>
      simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- The closed sliver satisfies the Row 24 ramp. -/
theorem profile_le_sliver (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : s ≤ 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a) (ha₁ : a ≤ (4 * s - 1) / 8) :
    P s ≤ (5 * s - 1) / 11 := by
  have ha : 2 / 21 ≤ a := by linarith
  have hs : 221 / 500 ≤ s := by linarith
  have hwa : 0 ≤ s - 4 * a := by linarith
  have ht := sliverTriple_bounds hP h420 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hs₁
  have hgap : (s - 4 * a) / 8 + max ((4 * s - 1 - 7 * a) / 18) ((4 * s - 8 * a - 1) / 2) ≤
      (5 * s - 1) / 11 - a := by
    rw [add_max]
    exact max_le (by linarith) (by linarith)
  by_contra! hex
  have hp : 0 < P (s - 3 * a) := by linarith [ht.1]
  obtain ⟨D⟩ := exists_packingPrefix hP (by linarith) hp
  have hprod : D.d * D.k ≤ 7 := by
    by_contra! hbig
    have hbig' : (8 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast Nat.succ_le_of_lt hbig
    have hlarge := mul_le_mul_of_nonneg_right hbig' hp.le
    linarith only [hlarge, D.span, D.b_le, hex, ht.1, hgap]
  have hd₇ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hprod
  have hd : D.d ∣ 420 := by
    generalize hd' : D.d = d at hd₇ ⊢
    have hd₀ : 0 < d := hd' ▸ D.d_pos
    interval_cases d <;> decide
  obtain ⟨q, hq, hl, hr⟩ := packingDonor_threshold hP D.toPrefixDonor h420 hd (by linarith) hp
  obtain ⟨cut, -⟩ := sliverCutAt_exists (sliver_type_mem D.toPrefixDonor hprod)
  have ht' := ht.2 D hd₇
  rw [show D.b - (1 - 3 * s + 5 * a) = (D.b - a) - (1 + 4 * a - 3 * s) by ring] at ht'
  have hfalse (soft : Bool) (hf : if soft then
      1 + 4 * a - 3 * s ≤ D.b - a ∧
        (5 * s - 1) / 11 - a ≤ P (s - 3 * a) + ((D.b - a) - (1 + 4 * a - 3 * s)) / 8
      else D.b - a ≤ 1 + 4 * a - 3 * s ∧ (5 * s - 1) / 11 - a ≤ P (s - 3 * a)) : False := by
    have hw := witness_sound (cut.checked q hq soft)
      (sliver_constraints D (by linarith) hs₁ (by linarith) ha₀ ha₁ hp hf hl hr)
    norm_num [Form.val_const] at hw
  rcases le_total (D.b - a) (1 + 4 * a - 3 * s) with hh | hh
  · rw [max_eq_left (sub_nonpos.mpr hh)] at ht'
    exact hfalse false ⟨hh, by linarith⟩
  · rw [max_eq_right (sub_nonneg.mpr hh)] at ht'
    exact hfalse true ⟨hh, by linarith⟩

end Erdos361.Row24
