module

public import Erdos361.Certificates.T4Generator.BlockData
public import Erdos361.UpperBound.Rows.Row19.Families

import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.EarlyTop
import Erdos361.UpperBound.Rows.Row19.HighRate
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The block rows

A block row caps the total of `w` consecutive windows from index `i`, which telescope to
the window of length `w a` at `v - i a`. In the ledger runs every block row is a quarter row
`z_0 ≤ u/4`, closed by the saturated fourfold top exactly as the early-top rows are, or a
high-rate row at `h = 5` copies and the rate `2/9` or at `h = 6` copies and the rate `2/11`,
closed by `windowMass_le_highRate`. -/

@[expose] public section

open Filter

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- A row that passes `earlyTopRowOK` against checked entries holds for a profile above the
run's benchmark at the cutoff. -/
theorem topRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {entries : List TopEntry}
    (hok : entries.all topEntryOK = true) {cutoff B lo hi : NQ}
    (hB : (B.val : ℝ) < P cutoff.val) (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a)
    (hah : a ≤ hi.val) {size : ℕ} {b : BaseRow}
    (h : earlyTopRowOK entries cutoff B lo hi size b = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  have ha : 0 < a := hlo.trans_le hla
  simp only [earlyTopRowOK, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hsize, hd⟩, hrhs⟩, t, ht, hent⟩ := h
  obtain ⟨⟨⟨⟨hc₁, hc₂⟩, hl₁⟩, hl₂⟩, hbench⟩ := hent
  have hcut : (t.cutoff.val : ℝ) = cutoff.val := le_antisymm (cast_le hc₁) (cast_le hc₂)
  have hlo' : (t.lo.val : ℝ) = lo.val := le_antisymm (cast_le hl₁) (cast_le hl₂)
  have hq := windowMass_le_quarter hP h420 ha (List.all_eq_true.mp hok t ht)
    (by rw [hlo']; exact hla) (by rw [hcut]; exact (cast_le hbench).trans_lt hB)
  rw [hcut] at hq
  unfold Row.Holds
  rw [sum_unitDiff hd, Finset.sum_sub_distrib]
  simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq',
    Finset.mem_range, hsize, ite_true, generatorWindows, Nat.cast_zero, zero_mul]
  have hr := cast_le hrhs
  rw [NQ.val_divNat] at hr
  push_cast at hr
  linarith

/-- A row with coefficient one on the `w` windows from index `i` sums them to the window of
length `w a` at `v - i a`. -/
theorem sum_blockCoeff {size : ℕ} {r : Row} {i w : ℕ} (h : blockCoeffOK size r i w = true)
    (hiw : i + w ≤ size) (P : ℝ → ℝ) (a v : ℝ) :
    ∑ q ∈ Finset.range size, r.coeff q * generatorWindows P a v q =
      windowMass P (w * a) (v - i * a) := by
  have hc (q : ℕ) (hq : q ∈ Finset.range size) : r.coeff q * generatorWindows P a v q =
      if q ∈ Finset.Ico i (i + w) then generatorWindows P a v q else 0 := by
    have hq' := List.all_eq_true.mp h q (List.mem_range.mpr (Finset.mem_range.mp hq))
    simp only [Bool.and_eq_true, beq_iff_eq] at hq'
    rw [Row.coeff, hq'.1, hq'.2]
    simp only [Finset.mem_Ico]
    split_ifs <;> simp
  have hsub : Finset.Ico i (i + w) ⊆ Finset.range size := fun q hq =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hq).2.trans_le hiw)
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift (k : ℕ) : generatorWindows P a v (i + k) = windowMass P a (v - i * a - k * a) := by
    rw [generatorWindows]
    congr 1
    push_cast
    ring
  simp only [hshift]
  rw [sum_windowMass_range, windowMass]

/-- A high-rate row that passes `highRateOK` against checked orders and tuples holds for a
profile above the run's benchmark at the cutoff. -/
theorem highRateRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {h p d : ℕ}
    {cases : List (ℕ × ℕ × List HighSupport)} (hcases : highOrdersOK h p d cases = true)
    (hd : 0 < d) {tuples : List HighTuple} (htuples : tuples.all (highTupleOK p d cases) = true)
    {cutoff B lo hi : NQ} (hB : (B.val : ℝ) < P cutoff.val) (hlo : (0 : ℝ) < lo.val)
    (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {size : ℕ} {b : BaseRow} {w i : ℕ}
    (hw : 0 < w) (hiw : i + w ≤ size) (hcoef : blockCoeffOK size b.row i w = true)
    (hrate : highRateOK h p d tuples cutoff B lo hi w i b.row.rhs = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  have ha : 0 < a := hlo.trans_le hla
  simp only [highRateOK, Bool.and_eq_true, List.any_eq_true] at hrate
  obtain ⟨⟨hcap, hbud⟩, tp, htp, ⟨⟨⟨⟨hc₁, hc₂⟩, hbench⟩, htop⟩, hscale⟩⟩ := hrate
  unfold Row.Holds
  rw [sum_blockCoeff hcoef hiw]
  have hrhs : (0 : ℝ) ≤ b.row.rhs.val := by exact_mod_cast NQ.val_nonneg _
  set t := (cutoff.val : ℝ) - i * a with htdef
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  rcases le_or_gt t a with hta | hta
  · have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    rw [windowMass, hz t hta, hz (t - w * a) (by nlinarith)]
    simpa using hrhs
  -- The checked budget, top and length.
  have hlt : t ≤ max ((cutoff.val : ℝ) - i * lo.val) 0 := by
    refine le_trans ?_ (le_max_left _ _)
    have : (i : ℝ) * lo.val ≤ i * a := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _)
    linarith
  have hbud' := cast_le hbud
  rw [NQ.val_nsmul, NQ.val_tsub, NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, NQ.val_nsmul] at hbud'
  push_cast at hbud'
  have htop' := cast_le htop
  rw [NQ.val_tsub, NQ.val_nsmul] at htop'
  push_cast at htop'
  have hscale' := cast_le hscale
  rw [NQ.val_nsmul] at hscale'
  push_cast at hscale'
  have hcap' := cast_le hcap
  rw [NQ.val_mul, NQ.val_nsmul] at hcap'
  have hpd : ((⟨p, d - 1⟩ : NQ).val : ℝ) = p / d := by
    simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    push_cast
    rfl
  push_cast at hcap'
  rw [hpd] at hcap'
  have hwl : (w : ℝ) * lo.val ≤ w * a := mul_le_mul_of_nonneg_left hla hwR.le
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hcut : (tp.cutoff.val : ℝ) = cutoff.val := le_antisymm (cast_le hc₁) (cast_le hc₂)
  have hmass := windowMass_le_highRate hP h420 ha hcases hd (List.all_eq_true.mp htuples tp htp)
    hw (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hlt hh0]) (hlt.trans htop')
    (hscale'.trans hwl) (by rw [hcut]; exact (cast_le hbench).trans_lt hB)
  have hpd0 : (0 : ℝ) ≤ p / d := by positivity
  calc windowMass P (w * a) t ≤ w * a * (p / d) := hmass
    _ ≤ w * hi.val * (p / d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hah hwR.le) hpd0
    _ = p / d * (w * hi.val) := by ring
    _ ≤ b.row.rhs.val := hcap'

/-- **Block rows.** A recognized block row holds for a profile above the run's benchmark at
the cutoff. -/
theorem blockRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {cutoff B lo hi : NQ}
    (hB : (B.val : ℝ) < P cutoff.val) (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a)
    (hah : a ≤ hi.val) {size : ℕ} {b : BaseRow}
    (h : blockRowOK quarterEntries highTuples5 highTuples6 cutoff B lo hi size b = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  unfold blockRowOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact topRow_holds hP h420 quarterEntries_ok hB hlo hla hah h
  split at h
  · rename_i w i _
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨hw, hiw⟩, hcoef⟩, h5 | h6⟩ := h
    · exact highRateRow_holds hP h420 highCases5_ok (by norm_num) highTuples5_ok hB hlo hla hah
        hw hiw hcoef h5
    · exact highRateRow_holds hP h420 highCases6_ok (by norm_num) highTuples6_ok hB hlo hla hah
        hw hiw hcoef h6
  · simp at h

/-- The block rows of every ledger run hold. -/
theorem ledgerFamilyRows_block : LedgerFamilyRows .block := by
  intro r hr U S P a hP hS hB c hc hclo hchi b hb hfam
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_blockOK r hr) c hc
  have hrow := List.all_eq_true.mp hcell b hb
  simp only [hfam, decide_true, Bool.not_true, Bool.false_or] at hrow
  have hel := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_elementaryOK r hr) c hc
  simp only [Bool.and_eq_true] at hel
  have hpos : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp hel.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  exact blockRow_holds hP (hS.mono fun n h => h.1) hB hpos hclo hchi hrow

end Erdos361.Row19
