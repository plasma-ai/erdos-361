module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgePure
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.High
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Selected physical rows of a lower-wedge dual -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Certificates.Row25High Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

inductive LowerWedgeSelection where
  | row (kind : LowerWedgeNonWord)
  | power (start period arity : ℕ)

/-- The signed row must use precisely the coordinates of the selected block. -/
def lowerWedgeGroupCoeff (start period j : ℕ) : ℤ :=
  ∑ u ∈ Finset.range period, slotCoeff (start + u) j

def LowerWedgeSelection.check (k : LowerWedgeSelection) (L : LowerWedgeCell)
    (r : Certificates.Row3Gap.Row) : Bool :=
  decide (0 < L.zlo ∧ 0 < L.zhi) &&
    (if L.seam then decide (L.windows ≤ 9 ∧ 9 * L.zhi ≤ 1)
     else decide ((L.windows : ℚ) * L.zhi ≤ 1)) &&
    match k with
    | .row kind => kind.check L r
    | .power i p h =>
        (List.range L.windows).all (fun j =>
          decide (Certificates.Row3Gap.coeff r j = lowerWedgeGroupCoeff i p j)) &&
        lowerWedgePureOK L.effective i p h r.cap

private theorem lowerWedge_group_mass_le (hP : StandingProfile U S P a) (ha : 0 < a)
    (t : ℝ) (K i p : ℕ) :
    (∑ j ∈ Finset.range K, (lowerWedgeGroupCoeff i p j : ℝ) *
      windowMass P a (t - (j : ℝ) * a)) ≤ windowMass P ((p : ℝ) * a) (t - (i : ℝ) * a) := by
  let m (j : ℕ) := windowMass P a (t - (j : ℝ) * a)
  have hm (j : ℕ) : 0 ≤ m j :=
    ((windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).2.2 _).1
  change (∑ j ∈ Finset.range K, (lowerWedgeGroupCoeff i p j : ℝ) * m j) ≤ _
  rw [← high_group_eq_window P t a i p]
  simp only [lowerWedgeGroupCoeff, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  by_cases h : i + u < K
  · rw [Finset.sum_eq_single (i + u)]
    · simp [slotCoeff, m]
    · intro j _ hj
      simp [slotCoeff, hj]
    · exact fun hfalse => (hfalse (Finset.mem_range.mpr h)).elim
  · have hzero : (∑ j ∈ Finset.range K, (slotCoeff (i + u) j : ℝ) * m j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j ≠ i + u := fun heq => h (heq ▸ Finset.mem_range.mp hj)
      simp [slotCoeff, hne]
    rw [hzero]
    exact hm (i + u)

/-- Every accepted tag supplies its actual profile inequality on the closed cell. -/
theorem lowerWedge_selection_sound {L : LowerWedgeCell} {r : Certificates.Row3Gap.Row}
    {k : LowerWedgeSelection} (hcheck : k.check L r = true)
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (ha' : a ≤ 1593 / 8000 * s) (hex : bound s < P s)
    (hlo : (L.slo : ℝ) ≤ s) (hhi : s ≤ (L.shi : ℝ))
    (hzlo : (L.zlo : ℝ) * s ≤ a) (hzhi : a ≤ (L.zhi : ℝ) * s) :
    ∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) *
      windowMass P a (L.cutoff s a - (j : ℝ) * a) ≤ (r.cap : ℝ) := by
  simp only [LowerWedgeSelection.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hpos, hshape⟩, hk⟩ := hcheck
  have hzL : (0 : ℝ) < L.zlo := by exact_mod_cast hpos.1
  have hzR : (0 : ℝ) < L.zhi := by exact_mod_cast hpos.2
  have ha₀ : 0 < a := by linarith
  have hs₀ : 0 ≤ s := by linarith
  cases k with
  | row kind =>
      apply lowerWedge_nonWord_sound hk hP hdiv hs hs' ha ha' hex hlo hhi hzlo hzhi
      · cases h : L.seam with
        | false => simp [LowerWedgeCell.cutoff, h]
        | true =>
            simp [h] at hshape
            have hb : 9 * (L.zhi : ℝ) ≤ 1 := by exact_mod_cast hshape.2
            simp [LowerWedgeCell.cutoff, h]
            nlinarith only [hzhi, mul_le_mul_of_nonneg_right hb hs₀]
      · cases h : L.seam with
        | false =>
            simp [h] at hshape
            have hb : (L.windows : ℝ) * L.zhi ≤ 1 := by exact_mod_cast hshape
            simp [LowerWedgeCell.cutoff, h]
            nlinarith only [mul_le_mul_of_nonneg_left hzhi (Nat.cast_nonneg (α := ℝ) L.windows),
              mul_le_mul_of_nonneg_right hb hs₀]
        | true =>
            simp [h] at hshape
            have hK : (L.windows : ℝ) ≤ 9 := by exact_mod_cast hshape.1
            simpa only [LowerWedgeCell.cutoff, h, ite_true] using mul_le_mul_of_nonneg_right hK ha₀.le
  | power i p h =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
      have hc := L.contains_effective hlo hhi hzlo hzhi hzL.le hzR.le (by linarith)
      have hz₀ : (0 : ℝ) < L.effective.zLo := by
        cases hm : L.seam <;> simp [LowerWedgeCell.effective, hm, hzL]
      have hz₁ : (0 : ℝ) < L.effective.zHi := by
        cases hm : L.seam <;> simp [LowerWedgeCell.effective, hm, hzR]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        ((lowerWedge_group_mass_le hP ha₀ (L.cutoff s a) L.windows i p).trans
          (lowerWedge_pure_group hP hdiv ha₀ hc hz₀ hz₁ hk.2))
      rw [hk.1 j (List.mem_range.mpr (Finset.mem_range.mp hj))]

/-- Check a tagged row directly against the common dual ledger. -/
def lowerWedgeSelectionAt (cells : List (LowerWedgeCell × List Certificates.Row3Gap.Row))
    (entry : (ℕ × ℕ) × LowerWedgeSelection) : Bool :=
  match cells[entry.1.1]? with
  | none => false
  | some (L, rows) =>
      match rows[entry.1.2]? with
      | none => false
      | some r => entry.2.check L r

/-- An accepted indexed selection recovers the physical tag for the row in the common ledger. -/
theorem lowerWedgeSelectionAt_checked {cells : List (LowerWedgeCell × List Certificates.Row3Gap.Row)}
    {records : List ((ℕ × ℕ) × LowerWedgeSelection)} {i j : ℕ} {k : LowerWedgeSelection}
    {L : LowerWedgeCell} {rows : List Certificates.Row3Gap.Row} {r : Certificates.Row3Gap.Row}
    (hall : records.all (lowerWedgeSelectionAt cells) = true) (hmem : ((i, j), k) ∈ records)
    (hcell : cells[i]? = some (L, rows)) (hr : rows[j]? = some r) : k.check L r = true := by
  have h := List.all_eq_true.mp hall _ hmem
  simpa only [lowerWedgeSelectionAt, hcell, hr] using h

/-- Every ledger coordinate must occur in at least one of the two indexed lists. -/
def lowerWedgeSourcesOK {α : Type*} (cells : List (LowerWedgeCell × List Certificates.Row3Gap.Row))
    (words : List ((ℕ × ℕ) × α)) (aux : List ((ℕ × ℕ) × LowerWedgeSelection)) : Bool :=
  let wordKeys := words.map Prod.fst
  let auxKeys := aux.map Prod.fst
  (List.range cells.length).all fun i =>
    match cells[i]? with
    | none => false
    | some (_, rows) =>
        (List.range rows.length).all fun j => decide ((i, j) ∈ wordKeys) || decide ((i, j) ∈ auxKeys)

/-- The cell and row indices select either the W32 recipe or the checked auxiliary tag. -/
theorem lowerWedge_sources_at {α : Type*}
    {cells : List (LowerWedgeCell × List Certificates.Row3Gap.Row)} {words : List ((ℕ × ℕ) × α)}
    {aux : List ((ℕ × ℕ) × LowerWedgeSelection)} {L : LowerWedgeCell}
    {rows : List Certificates.Row3Gap.Row} {r : Certificates.Row3Gap.Row} {i j : ℕ}
    (hcover : lowerWedgeSourcesOK cells words aux = true)
    (hcell : cells[i]? = some (L, rows)) (hrow : rows[j]? = some r) :
    (∃ W, ((i, j), W) ∈ words) ∨ (∃ k, ((i, j), k) ∈ aux) := by
  have hi := (List.getElem?_eq_some_iff.mp hcell).choose
  have hj := (List.getElem?_eq_some_iff.mp hrow).choose
  unfold lowerWedgeSourcesOK at hcover
  have hc := List.all_eq_true.mp hcover i (List.mem_range.mpr hi)
  simp only [hcell] at hc
  have hk := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with hw | ha
  · obtain ⟨⟨id, W⟩, hmem, heq⟩ := List.mem_map.mp hw
    change id = (i, j) at heq
    exact Or.inl ⟨W, heq ▸ hmem⟩
  · obtain ⟨⟨id, k⟩, hmem, heq⟩ := List.mem_map.mp ha
    change id = (i, j) at heq
    exact Or.inr ⟨k, heq ▸ hmem⟩

/-- Locate the indexed physical source of a row supplied by membership. -/
theorem lowerWedge_sources_of_mem {α : Type*}
    {cells : List (LowerWedgeCell × List Certificates.Row3Gap.Row)} {words : List ((ℕ × ℕ) × α)}
    {aux : List ((ℕ × ℕ) × LowerWedgeSelection)} {L : LowerWedgeCell}
    {rows : List Certificates.Row3Gap.Row} {r : Certificates.Row3Gap.Row}
    (hcover : lowerWedgeSourcesOK cells words aux = true) (hL : (L, rows) ∈ cells) (hr : r ∈ rows) :
    ∃ i j : ℕ, cells[i]? = some (L, rows) ∧ rows[j]? = some r ∧
      ((∃ W, ((i, j), W) ∈ words) ∨ (∃ k, ((i, j), k) ∈ aux)) := by
  obtain ⟨i, hcell⟩ := List.mem_iff_getElem?.mp hL
  obtain ⟨j, hrow⟩ := List.mem_iff_getElem?.mp hr
  exact ⟨i, j, hcell, hrow, lowerWedge_sources_at hcover hcell hrow⟩

end Erdos361.Row25
