module

public import Erdos361.Certificates.T7Cases.Sound
public import Erdos361.UpperBound.Anchors.A2.Phase
public import Erdos361.UpperBound.Rows.T7.DenseWord
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The density cases of the phase cells

A cell's case holds at the least scale `a` when no dense interval ends below either floor `L(a)`
and one ends below each ceiling `D(a)`, at the densities `3/8` and `5/18`. Then its density rows
hold by the slope bound (`T7.SlopeUpTo`), and its dense words by `T7.denseWord_le` at the least
scale. The certificate `T7Cases` gives every scale of a group a cell whose case holds
(`T7Cases.exists_case`), so a group whose cells all pass bounds `P(23/60)` by `1/12` on its
scale interval, given the donor rows of its cells. -/

@[expose] public section

open Filter

namespace Erdos361.A2

open Shared Certificates Certificates.T7Phase

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The case of a cell holds at the scale `a`. -/
def CaseHolds (c : Cell) (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ four : Bool, (∀ L, (c.case four).1 = some L → T7.SlopeUpTo P (rhoReal four) (L.real a)) ∧
    ∀ D, (c.case four).2 = some D → T7.DenseBelow P (rhoReal four) (D.real a)

/-- The length of a filtered list counts its members that pass. -/
theorem length_filter_eq_sum {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum
  | [] => rfl
  | x :: l => by
    cases h : p x <;> simp [h, length_filter_eq_sum p l, add_comm]

/-- **The case rows.** On multiples of `420` at a scale of a checked group, a cell whose case
holds satisfies its checked density and word rows, and its donor rows when they hold. -/
theorem caseRow_holds (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha0 : 0 < a)
    {g : Group} {c : Cell} (hg : g.ok = true) (hlo : (g.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (g.hi.val : ℝ)) (hcase : CaseHolds c P a)
    {row : Row} (hdcap : ∀ i, row = .dcap i → (Row.dcap i).Holds g c P a)
    (hok : row.ok g c = true) (hr : caseRow row) : row.Holds g c P a := by
  classical
  obtain ⟨-, hEK, hE⟩ := Group.edges_real hg hlo hhi
  have hnonneg (i : ℕ) : 0 ≤ g.edgeAt a i := by
    unfold Group.edgeAt
    by_cases hi : i ≤ g.K
    · exact ha0.le.trans (hEK.symm.le.trans (hE i g.K hi le_rfl))
    · simp only [Group.edge, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp only [Group.K] at hi; omega)]
      simp [Cert8A.Aff.real, SQ.val_ofNat]
  cases row with
  | half four i i' =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨hii', hi'K⟩, -⟩ := hok
    intro L hL hiL
    exact (hcase four).1 L hL _ _ (hnonneg i') (hE i i' hii' hi'K) hiL
  | dword four slots =>
    intro Dc hDc hsum hdense
    have hD := (hcase four).2 Dc hDc
    have hρ : (rhoReal four = 3 / 8 ∧ denseSlots four = 3) ∨
        (rhoReal four = 5 / 18 ∧ denseSlots four = 4) := by
      cases four <;> simp [rhoReal, denseSlots]
    rw [length_filter_eq_sum, ← Fin.sum_univ_fun_getElem] at hdense
    rw [← Fin.sum_univ_fun_getElem] at hsum ⊢
    exact T7.denseWord_le hP h420 (leastPositive_actualPeriod hP ha0) hρ hD
      (fun i : Fin slots.length => g.edgeAt a slots[i.1].1) (fun i => hnonneg _) hsum
      (by simpa only [decide_eq_true_eq] using hdense)
  | dcap i => exact hdcap i rfl
  | pair => exact absurd hr id
  | pairY => exact absurd hr id
  | growth => exact absurd hr id
  | reflect => exact absurd hr id
  | pure => exact absurd hr id
  | g31 => exact absurd hr id
  | lev => exact absurd hr id

/-- **A group of phase cells.** On multiples of `420` with `a ≥ 1/24`, at a scale of a checked
group whose cells pass and whose cases cover, `P(23/60) ≤ 1/12` when under excess the donor rows
of its cells hold. -/
theorem group_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 24 ≤ a)
    {g : Group} {cells : List Cell} {strata : List T7Cases.Stratum} (hg : g.ok = true)
    (hcells : cells.all (Cell.ok g) = true) (hcases : T7Cases.casesOK g cells strata = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    (hdcap : 1 / 12 < P (23 / 60) → ∀ c ∈ cells, ∀ r ∈ c.rows, ∀ i, r.1 = .dcap i →
      (Row.dcap i).Holds g c P a) :
    P (23 / 60) ≤ 1 / 12 := by
  have ha0 : 0 < a := by linarith
  obtain ⟨c, hc, hcase⟩ := T7Cases.exists_case hcases hlo hhi
    (fun four x => T7.DenseBelow P (rhoReal four) x) (fun _ _ _ h hD => hD.mono h)
    (fun _ hD => hD.of_le (by norm_num [rhoReal]))
  have hcase' : CaseHolds c P a := fun four =>
    ⟨fun L hL => ((T7.slopeUpTo_or_denseBelow hP.toIsProfile
        (by cases four <;> norm_num [rhoReal]) _).resolve_right ((hcase four).1 L hL)),
      (hcase four).2⟩
  have hrows : ∀ r ∈ c.rows, r.1.ok g c = true := by
    have hc' := List.all_eq_true.mp hcells c hc
    simp only [Cell.ok, Bool.and_eq_true, List.all_eq_true] at hc'
    exact hc'.1.1.1.1.1.1
  exact phaseCell_le hP h420 ha hg (List.all_eq_true.mp hcells c hc) hlo hhi
    fun hH r hr hcr => caseRow_holds hP h420 (by linarith) hg hlo hhi hcase'
      (hdcap hH c hc r hr) (hrows r hr) hcr

end Erdos361.A2
