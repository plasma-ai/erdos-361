module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
public import Erdos361.UpperBound.Rows.Row24.X7Types
import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The lower packing cells at equality -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private def belowLine (g : Line) (c : Cell) : Bool :=
  decide (c.upper.valRat c.sLo < g.valRat c.sLo ∧ c.upper.valRat c.sHi < g.valRat c.sHi)

private theorem belowLine_sound {g : Line} {c : Cell} (h : belowLine g c = true)
    (hm : c.Mem a s) : a < g.val s := by
  simp only [belowLine, decide_eq_true_eq] at h
  have h₀ : c.upper.val c.sLo < g.val c.sLo := by
    simp only [Line.val]
    simpa only [Line.valRat, Rat.cast_add, Rat.cast_mul] using (Rat.cast_lt (K := ℝ)).mpr h.1
  have h₁ : c.upper.val c.sHi < g.val c.sHi := by
    simp only [Line.val]
    simpa only [Line.valRat, Rat.cast_add, Rat.cast_mul] using (Rat.cast_lt (K := ℝ)).mpr h.2
  refine hm.2.2.2.trans_lt ?_
  simp only [Line.val] at h₀ h₁ ⊢
  by_cases hs : (c.upper.2 : ℝ) ≤ g.2
  · nlinarith only [h₀, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm.1)]
  · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hm.2.1)]

private theorem beta_ok : x7ReduceCells.all (belowLine (-7 / 33, 24 / 33)) = true := by
  decide +kernel

private theorem width_ok : x7ReduceCells.all (belowLine (-3 / 11, 19 / 22)) = true := by
  decide +kernel

private theorem four_ok : lowStepFourCells.all (belowLine stepFourLine) = true := by
  decide +kernel

/-- A strict width comparison on all 34 cells suffices with a weak donor mass bound. -/
theorem final_packing_lower (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ min ((24 * s - 7) / 33) (27 / 250)) (hsli : (4 * s - 1) / 8 < a)
    (heq : P s = (5 * s - 1) / 11) (hred : ∃ c ∈ x7ReduceCells, c.Mem a s) :
    ∃ D : PackingPrefix U S P a (s - 3 * a), 0 < P (s - 3 * a) ∧
      (5 * s - 1) / 11 - a ≤ P (s - 3 * a) ∧ D.d * D.k ≤ 5 ∧ D.d ∣ 420 := by
  obtain ⟨c, hc, hm⟩ := hred
  have hβ := belowLine_sound (List.all_eq_true.mp beta_ok c hc) hm
  norm_num [Line.val] at hβ
  have htop := ha₁.trans (min_le_right _ _)
  have ha : 0 < a := by linarith only [hs₁, ha₀]
  have htr := consecutiveTriple_W26 hP h420 (s := s) ha (by linarith only [htop, hs₀])
    (by linarith) (by linarith) (by linarith) le_rfl (by
      rw [max_def]
      split <;> linarith)
  simp only [leastWindow, leastWindowTop, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero, windowMass] at htr
  rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at htr
  have hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a) := by linarith
  have hp : 0 < P (s - 3 * a) := by linarith
  obtain ⟨D⟩ := exists_packingPrefix hP (by linarith) hp
  have hw := belowLine_sound (List.all_eq_true.mp width_ok c hc) hm
  norm_num [Line.val] at hw
  have hprod : D.d * D.k ≤ 5 := by
    by_contra! h
    have hd : (6 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [D.span, D.b_le, hw, hf, mul_le_mul_of_nonneg_right hd hp.le]
  have hd₅ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hprod
  refine ⟨D, hp, hf, hprod, ?_⟩
  generalize hd' : D.d = d at hd₅ ⊢
  have hd₀ : 0 < d := hd' ▸ D.d_pos
  interval_cases d <;> decide

/-- The strict eightfold gate excludes step four on the first 17 cells. -/
theorem final_packing_low_four (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : s ≤ 4 / 9) (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hcell : ∃ c ∈ lowStepFourCells, c.Mem a s) : False := by
  obtain ⟨c, hc, hm⟩ := hcell
  have hgate := belowLine_sound (List.all_eq_true.mp four_ok c hc) hm
  norm_num [Line.val, stepFourLine] at hgate
  have hwidth := D.span
  have hroom := D.b_le
  have hL : D.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd, hk]
    linarith
  have hR : 1 < D.right 8 := by
    norm_num [A10.PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hwidth
    linarith
  have hdvd : D.d ∣ 420 := by rw [hd]; decide
  have hdvd8 : D.d ∣ 8 := by rw [hd]; decide
  have htarget : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = 8 * D.r := by
    filter_upwards [h420] with n hn
    have h8 : (8 : ZMod D.d) = 0 := (ZMod.natCast_eq_zero_iff 8 D.d).mpr hdvd8
    rw [h8, zero_mul]
    exact (ZMod.natCast_eq_zero_iff n D.d).mpr (hdvd.trans hn)
  exact D.no_straddle hP (by simp [hk]) htarget ⟨hL, hR⟩

private theorem weak_constraints (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hw : D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P (s - 3 * a))
    (ha : 0 < a) (hs : s ≤ 1) (hp : 0 < P (s - 3 * a)) (hp₁ : P (s - 3 * a) ≤ 1)
    (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a)) {c : Cell} (hc : c.Mem a s)
    {q : ℕ} (hleft : ∀ h, q ≤ h → 1 ≤ D.left h)
    (hright : ∀ h, h < q → 2 * D.k ≤ h → (h : ZMod D.d) * D.r = 0 → D.right h ≤ 1) :
    ∀ f ∈ c.x7Constraints (packingType D) q, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hspan := D.span
  have hroom := D.b_le
  have hba := D.b_ge
  obtain ⟨hsLo, hsHi, haLo, haHi⟩ := hc
  change (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a at haLo
  change a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s at haHi
  intro f hf
  simp only [Cell.x7Constraints, List.append_assoc, List.mem_append] at hf
  rcases hf with hf | hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least,
        val_cutoff, val_mass,
        val_span, val_ramp, packingType, Rat.cast_mul, Rat.cast_add,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, sub_nonneg] <;> linarith
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hf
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
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, x7_right_val D, sub_nonneg] using
        hright h hhq har hres
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, x7_left_val D, sub_nonneg] using
        hleft h (le_of_not_gt hhq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- One threshold supplies the X7 constraints for every cell containing this donor. -/
theorem final_packing_constraints (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9) (D : PackingPrefix U S P a (s - 3 * a))
    (hd : D.d ∣ 420) (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a)) :
    ∃ q ≤ 11, ∀ c : Cell, c.Mem a s →
      ∀ f ∈ c.x7Constraints (packingType D.toPrefixDonor) q,
        0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  obtain ⟨q, hq, hl, hr⟩ := packingDonor_threshold hP D.toPrefixDonor h420 hd ha hp
  have hp₁ : P (s - 3 * a) ≤ 1 :=
    (profile_le_self hP.toIsProfile (z := s - 3 * a) (by linarith only [ha, D.b_ge, D.b_le])).trans
      (by linarith only [ha, hs])
  exact ⟨q, hq, fun _ hc => weak_constraints D.toPrefixDonor D.span_hi (by linarith)
    (by linarith) hp hp₁ hfloor hc hl hr⟩

end Erdos361.Reciprocal
