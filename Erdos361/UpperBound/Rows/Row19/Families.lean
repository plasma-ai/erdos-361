module

public import Erdos361.Certificates.T4Generator.Families
public import Erdos361.UpperBound.Rows.Row19.LedgerInputs

import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The generator rows by family

The rows of a generator run split by family. The nesting rows follow from the monotone window
masses and the slot rows from the bound `z_i ≤ v - (i + 1) a`. What remains of `RunRows` is
one Prop per physical family (`FamilyRows`) and the branch hypotheses of the trees
(`BranchRows`). -/

@[expose] public section

open Filter

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- The rows of the family `f` hold in every cell of the run whose scale interval contains the
minimum scale, under an excess over the benchmark at the cutoff. -/
def FamilyRows (f : Family) (r : Run) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      (r.benchmark.val : ℝ) < P r.cutoff.val → ∀ c ∈ r.cells,
        (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val → ∀ b ∈ c.base, b.family = f →
          b.row.Holds c.size (generatorWindows P a r.cutoff.val)

/-- The branch hypotheses of every cell tree of the run: the pair splits, the triple words and
the donor leaves. -/
def BranchRows (r : Run) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      (r.benchmark.val : ℝ) < P r.cutoff.val → ∀ c ∈ r.cells,
        (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val →
          c.tree.Covered c.size (generatorWindows P a r.cutoff.val) r.benchmark.val c.rows

/-- A row with the coefficients of `z_i - z_j` sums to the difference of those masses. -/
theorem sum_unitDiff {size : ℕ} {r : Row} {i : ℕ} {j : Option ℕ}
    (h : unitDiffOK size r i j = true) (z : ℕ → ℝ) :
    ∑ q ∈ Finset.range size, r.coeff q * z q =
      ∑ q ∈ Finset.range size, ((if q = i then z q else 0) - if some q = j then z q else 0) := by
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := List.all_eq_true.mp h q (List.mem_range.mpr (Finset.mem_range.mp hq))
  simp only [Bool.and_eq_true, beq_iff_eq] at hq'
  rw [Row.coeff, hq'.1, hq'.2]
  split_ifs <;> simp

/-- The window masses of a standing profile at its minimum scale are monotone and grow no faster
than the cutoff, and the window at the scale is empty. -/
theorem windowMass_facts {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) :
    Monotone (windowMass P a) ∧
      (∀ t t' : ℝ, t ≤ t' → windowMass P a t' - windowMass P a t ≤ t' - t) ∧
        windowMass P a a = 0 := by
  have h := Shared.windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)
  have hz := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  refine ⟨h.1, h.2.1, ?_⟩
  rw [windowMass, sub_self, hz a le_rfl, hz 0 ha.le, sub_self]

/-- **Nesting rows.** A recognized nesting row holds. -/
theorem orderRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a v : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {size : ℕ} {b : BaseRow}
    (h : orderRowOK size b = true) : b.row.Holds size (generatorWindows P a v) := by
  unfold orderRowOK at h
  split at h
  · rename_i i _
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hi₀, hi⟩, hd⟩ := h
    unfold Row.Holds
    rw [sum_unitDiff hd, Finset.sum_sub_distrib]
    simp only [Option.some.injEq, Finset.sum_ite_eq', Finset.mem_range, hi,
      show i - 1 < size by omega, ite_true]
    have hmono := (windowMass_facts hP ha).1
    have hle : v - (i : ℝ) * a ≤ v - ((i - 1 : ℕ) : ℝ) * a := by
      rw [Nat.cast_sub (by omega : 1 ≤ i)]
      push_cast
      nlinarith
    have := hmono hle
    have hrhs : (0 : ℝ) ≤ b.row.rhs.val := by exact_mod_cast NQ.val_nonneg _
    simp only [generatorWindows]
    linarith
  · simp at h

/-- **Slot rows.** A recognized slot row holds once the minimum scale is at least the cell's
least scale. -/
theorem slotRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {cutoff lo : NQ} (hlo : (0 : ℝ) < lo.val)
    (hla : (lo.val : ℝ) ≤ a) {size : ℕ} {b : BaseRow} (h : slotRowOK cutoff lo size b = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  have ha : 0 < a := hlo.trans_le hla
  unfold slotRowOK at h
  split at h
  · rename_i i _
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hi, hd⟩, hcap⟩ := h
    have hcap := cast_le hcap
    rw [NQ.val_tsub, NQ.val_nsmul] at hcap
    unfold Row.Holds
    rw [sum_unitDiff hd, Finset.sum_sub_distrib]
    simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq',
      Finset.mem_range, hi, ite_true, generatorWindows]
    obtain ⟨hmono, hlip, hzero⟩ := windowMass_facts hP ha
    have hstep : ((i + 1 : ℕ) : ℝ) * lo.val ≤ ((i + 1 : ℕ) : ℝ) * a :=
      mul_le_mul_of_nonneg_left hla (by positivity)
    push_cast at hcap hstep
    rcases le_total (cutoff.val - (i : ℝ) * a) a with ht | ht
    · have := hmono ht
      rw [hzero] at this
      linarith [le_max_right ((cutoff.val : ℝ) - (i + 1) * lo.val) 0]
    · have := hlip _ _ ht
      rw [hzero] at this
      linarith [le_max_left ((cutoff.val : ℝ) - (i + 1) * lo.val) 0]
  · simp at h

/-- A run whose base rows are recognized satisfies its rows once its
physical families and its branch hypotheses hold. -/
theorem runRows_of_families {r : Run} (hok : elementaryOK r = true)
    (hf : ∀ f ∈ physicalFamilies, FamilyRows f r) (hb : BranchRows r) : RunRows r := by
  intro U S P a hP hS hex c hc hclo hchi
  refine ⟨fun b hbase => ?_, hb U S P a hP hS hex c hc hclo hchi⟩
  have hcell := List.all_eq_true.mp hok c hc
  simp only [Bool.and_eq_true] at hcell
  have hpos : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp hcell.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  have hrow := List.all_eq_true.mp hcell.2 b hbase
  cases hfam : b.family <;> simp only [baseRowOK, hfam] at hrow <;>
    first
    | exact slotRow_holds hP hpos hclo hrow
    | exact orderRow_holds hP (hpos.trans_le hclo) hrow
    | exact absurd hrow (by decide)
    | exact hf _ (of_decide_eq_true hrow) U S P a hP hS hex c hc hclo hchi b hbase hfam

/-- The rows of the family `f` hold in every ledger run. -/
def LedgerFamilyRows (f : Family) : Prop := ∀ r ∈ ledgerRuns, FamilyRows f r

/-- The branch hypotheses of every ledger run. -/
def LedgerBranchRows : Prop := ∀ r ∈ ledgerRuns, BranchRows r

/-- The ledger rows follow from the physical families and the branch hypotheses. -/
theorem ledgerRows_of_families (hf : ∀ f ∈ physicalFamilies, LedgerFamilyRows f)
    (hb : LedgerBranchRows) : LedgerRows := fun r hr =>
  runRows_of_families (List.all_eq_true.mp ledgerRuns_elementaryOK r hr)
    (fun f hfm => hf f hfm r hr) (hb r hr)

/-- **Row 19 from the row families.** Row 19 holds once the four physical families of base rows
and the branch hypotheses of the ledger runs hold. -/
theorem holds_of_families (hf : ∀ f ∈ physicalFamilies, LedgerFamilyRows f)
    (hb : LedgerBranchRows) : (⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩ : MiddleRow).Holds :=
  holds_of_ledgerRows (ledgerRows_of_families hf hb)

end Erdos361.Row19
