module

public import Erdos361.Certificates.T7Cover.Checker
public import Erdos361.UpperBound.Anchors.A2.Cases
public import Erdos361.UpperBound.Anchors.A2.Donor
import Mathlib.Tactic.Linarith

/-! # The closed pieces of anchor A2

A scale interval `[lo, hi]` is closed when, on multiples of `420`, every standing profile with
least scale `a ∈ [lo, hi]` and `a ≥ 1/24` has `P(23/60) ≤ 1/12` (`Closed`). A checked group
whose cases cover is closed when the donor rows of its cells hold under excess (`DonorRows`,
`closed_group`), and so is a checked group with a cell without density rows (`closed_cell`). The
donor rows hold when there are none, or when a checked donor domain of `T7Donors` serves them
(`T7Cover.donorsOK`, by the donor split `A2.donor_le`), or when case B of the donor split closes
the scales by itself (`donorRows_of_caseB`). Closed intervals that pass `T7Cover.coverOK` close
the interval they cover (`closed_of_cover`). -/

@[expose] public section

open Filter

namespace Erdos361.A2

open Shared Certificates Certificates.T7Phase Certificates.T7Donors Certificates.T7Cover

/-- On multiples of `420`, every standing profile with least scale `a ∈ [lo, hi]` and `a ≥ 1/24`
has `P(23/60) ≤ 1/12`. -/
def Closed (lo hi : NQ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ), StandingProfile U S P a →
    (∀ᶠ n in U, 420 ∣ n) → 1 / 24 ≤ a → (lo.val : ℝ) ≤ a → a ≤ (hi.val : ℝ) →
    P (23 / 60) ≤ 1 / 12

/-- On multiples of `420` with `P(23/60) > 1/12`, at every scale `a ≥ 1/24` of the group, the
donor rows of the cells hold. -/
def DonorRows (g : Group) (cells : List Cell) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ), StandingProfile U S P a →
    (∀ᶠ n in U, 420 ∣ n) → 1 / 24 ≤ a → (g.lo.val : ℝ) ≤ a → a ≤ (g.hi.val : ℝ) →
    1 / 12 < P (23 / 60) →
    ∀ c ∈ cells, ∀ r ∈ c.rows, ∀ i, r.1 = .dcap i → (Row.dcap i).Holds g c P a

/-- The donor rows with the cutoff `cut` and the cap `cap` hold when `P(cut) ≤ cap`. -/
theorem dcap_of_donorOK {cut cap : Cert8A.Aff} {g : Group} {cells : List Cell}
    (h : donorOK cut cap g cells = true) {P : ℝ → ℝ} {a : ℝ}
    (hp : P (cut.real a) ≤ cap.real a) :
    ∀ c ∈ cells, ∀ r ∈ c.rows, ∀ i, r.1 = .dcap i → (Row.dcap i).Holds g c P a := by
  intro c hc r hr i hi π hπ
  have hr' := List.all_eq_true.mp (List.all_eq_true.mp h c hc) r hr
  simp only [hi, hπ, Bool.and_eq_true] at hr'
  simp only [Group.edgeAt]
  rwa [affEq_real hr'.1 a, affEq_real hr'.2 a]

/-- **The donor rows of a piece.** They hold when there are none, or by the donor split when a
checked domain serves them. -/
theorem donorRows_of_donorsOK {D : Option {D : Domain // D.ok = true}} {g : Group}
    {cells : List Cell} (h : donorsOK D g cells = true) : DonorRows g cells := by
  intro U S P a hP h420 _ hlo hhi _ c hc r hr i hi
  rcases D with _ | ⟨D, hD⟩
  · have h' := List.all_eq_true.mp (List.all_eq_true.mp h c hc) r hr
    simp [hi] at h'
  · simp only [donorsOK, domainOK, Bool.and_eq_true] at h
    obtain ⟨⟨hlo', hhi'⟩, hok⟩ := h
    have hDlo : (D.lo.val : ℝ) ≤ a := le_trans (by exact_mod_cast (NQ.le_iff _ _).mp hlo') hlo
    have hDhi : a ≤ (D.hi.val : ℝ) := hhi.trans (by exact_mod_cast (NQ.le_iff _ _).mp hhi')
    exact dcap_of_donorOK hok (donor_le hP h420 hD hDlo hDhi) c hc r hr i hi

/-- **The donor rows by case B.** When `P(cut) > cap` closes the scales of the group by itself,
the donor rows with the cutoff `cut` and the cap `cap` hold under excess. -/
theorem donorRows_of_caseB {cut cap : Cert8A.Aff} {g : Group} {cells : List Cell}
    (h : donorOK cut cap g cells = true)
    (hB : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 24 ≤ a → (g.lo.val : ℝ) ≤ a →
      a ≤ (g.hi.val : ℝ) → cap.real a < P (cut.real a) → P (23 / 60) ≤ 1 / 12) :
    DonorRows g cells := fun U S P a hP h420 ha hlo hhi hH =>
  dcap_of_donorOK h (not_lt.mp fun hp => (hB U S P a hP h420 ha hlo hhi hp).not_gt hH)

/-- **A closed group.** A checked group whose cells pass and whose cases cover is closed when
the donor rows of its cells hold. -/
theorem closed_group {g : Group} {cells : List Cell} {strata : List T7Cases.Stratum}
    (hg : g.ok = true) (hcells : cells.all (Cell.ok g) = true)
    (hcases : T7Cases.casesOK g cells strata = true) (hdon : DonorRows g cells) :
    Closed g.lo g.hi := fun U S P a hP h420 ha hlo hhi =>
  group_le hP h420 ha hg hcells hcases hlo hhi (hdon U S P a hP h420 ha hlo hhi)

/-- **A closed phase cell.** A checked group with a cell without density rows is closed when the
donor rows of its cells hold. -/
theorem closed_cell {g : Group} {cells : List Cell} (hg : g.ok = true)
    (hcells : cells.all (Cell.ok g) = true) (hcase : cells.any noCase = true)
    (hdon : DonorRows g cells) : Closed g.lo g.hi := by
  intro U S P a hP h420 ha hlo hhi
  obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp hcase
  refine phaseCell_le hP h420 ha hg (List.all_eq_true.mp hcells c hc) hlo hhi
    fun hH r hr hcr => ?_
  have hr' := List.all_eq_true.mp hn r hr
  obtain ⟨row, w⟩ := r
  dsimp only at hcr hr' ⊢
  cases row <;> first
    | exact absurd hcr id
    | exact hdon U S P a hP h420 ha hlo hhi hH c hc _ hr _ rfl
    | simp at hr'

/-- A checked group piece is closed. -/
theorem closed_groupPiece (p : GroupPiece) : Closed p.g.lo p.g.hi :=
  closed_group p.group_ok p.cells_ok p.cases_ok (donorRows_of_donorsOK p.donor_ok)

/-- A checked cell piece is closed. -/
theorem closed_cellPiece (p : CellPiece) : Closed p.g.lo p.g.hi :=
  closed_cell p.group_ok p.cells_ok p.case_ok (donorRows_of_donorsOK p.donor_ok)

/-- A closed interval stays closed on a smaller one. -/
theorem Closed.mono {lo hi lo' hi' : NQ} (h : Closed lo hi) (hlo : lo.val ≤ lo'.val)
    (hhi : hi'.val ≤ hi.val) : Closed lo' hi' :=
  fun U S P a hP h420 ha hlo' hhi' => h U S P a hP h420 ha
    ((by exact_mod_cast hlo : (lo.val : ℝ) ≤ lo'.val).trans hlo')
    (hhi'.trans (by exact_mod_cast hhi))

/-- A closed interval that starts at most at the end of a closed `[lo, x]` extends it. -/
theorem Closed.extend {lo x lo' hi' : NQ} (h : Closed lo x) (h' : Closed lo' hi')
    (hx : lo'.val ≤ x.val) : Closed lo hi' := by
  intro U S P a hP h420 ha hlo hhi
  by_cases hc : a ≤ (x.val : ℝ)
  · exact h U S P a hP h420 ha hlo hc
  · exact h' U S P a hP h420 ha ((by exact_mod_cast hx : (lo'.val : ℝ) ≤ x.val).trans
      (not_le.mp hc).le) hhi

/-- A pass keeps the covered end closed. -/
theorem closed_pass {lo : NQ} :
    ∀ (L : List (NQ × NQ)) {c : Option NQ}, (∀ p ∈ L, Closed p.1 p.2) →
      (∀ x, c = some x → Closed lo x) → ∀ x, pass lo c L = some x → Closed lo x
  | [], c, _, hc => by
    cases c <;> exact hc
  | p :: L, c, hL, hc => by
    have hL' : ∀ q ∈ L, Closed q.1 q.2 := fun q hq => hL q (List.mem_cons_of_mem p hq)
    have hp := hL p List.mem_cons_self
    rcases c with _ | y
    · simp only [pass]
      split_ifs with h
      · exact closed_pass L hL' fun x hx => by
          cases hx
          exact hp.mono ((NQ.le_iff _ _).mp h) le_rfl
      · exact closed_pass L hL' fun x hx => by cases hx
    · simp only [pass]
      split_ifs with h
      · exact closed_pass L hL' fun x hx => by
          cases hx
          simp only [Bool.and_eq_true] at h
          exact (hc y rfl).extend hp ((NQ.le_iff _ _).mp h.1)
      · exact closed_pass L hL' hc

/-- Repeated passes keep the covered end closed. -/
theorem closed_reach {lo : NQ} {L : List (NQ × NQ)} (hL : ∀ p ∈ L, Closed p.1 p.2) :
    ∀ (n : ℕ) {c : Option NQ}, (∀ x, c = some x → Closed lo x) →
      ∀ x, reach lo L n c = some x → Closed lo x
  | 0, _, hc => hc
  | n + 1, c, hc => by
    have h := closed_pass L hL hc
    simp only [reach]
    split
    · intro x hx
      cases hx
    · rename_i y hy
      exact closed_reach hL n fun x hx => by
        cases hx
        exact h y hy

/-- **A cover by closed intervals.** Closed intervals that pass `coverOK` close `[lo, hi]`. -/
theorem closed_of_cover {lo hi : NQ} {L : List (NQ × NQ)} (hL : ∀ p ∈ L, Closed p.1 p.2)
    (h : coverOK lo hi L = true) : Closed lo hi := by
  unfold coverOK at h
  split at h
  · rename_i x hx
    exact (closed_reach hL _ (fun _ h => by cases h) x hx).mono le_rfl ((NQ.le_iff _ _).mp h)
  · exact absurd h Bool.false_ne_true

end Erdos361.A2
