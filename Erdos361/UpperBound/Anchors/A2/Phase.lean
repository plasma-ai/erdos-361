module

public import Erdos361.Certificates.T7Phase.Sound
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Rows.T7.Cap420
import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The phase cells of anchor A2

`T7Phase` checks the phase cells at `23/60`. On multiples of `420` with `P(23/60) > 1/12` and
least scale `a ≥ 1/24`, `T7.cap420` gives the period caps of the forbidden scales and the pair
rows at the periods `k x_n`, and the rows of a checked cell hold: growth and reflect for every
profile, the pure and repeated-slot triples by `Shared.pureTriple` and
`Shared.repeatedSlotTriple` at the period `k x_n`, and the Lev rows by
`T7.levPrefix_le_of_excess`. The density rows `half`, the dense words `dword` and the donor cap
`dcap` depend on the density case and the donor of the cell (`caseRow`); `phaseCell_le` takes
them as a hypothesis. -/

@[expose] public section

open Filter

namespace Erdos361.A2

open Shared Certificates Certificates.T7Phase

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The period caps.** On multiples of `420` with `P(23/60) > 1/12` and `a ≥ 1/24`, every
actual period has the pair cap of `T7.cap420`, and within the budget it has no overrun. -/
theorem periodCaps (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a) : Cert8A.PeriodCaps U S P := by
  intro y Y hY
  refine ⟨fun u v hu hv hb => ?_, T7.cap420 U S P a y Y hP h420 hH ha hY⟩
  have h := T7.cap420 U S P a y Y hP h420 hH ha hY u v hu hv
  rwa [max_eq_left (by linarith), add_zero] at h

/-- The rows of a phase cell that depend on its density case or its donor. -/
def caseRow : Row → Prop
  | .half .. | .dword .. | .dcap _ => True
  | _ => False

/-- **The rows of a phase cell.** On multiples of `420` with `P(23/60) > 1/12` and `a ≥ 1/24`,
at a scale of a checked group, every checked row of a cell holds, given the rows of its density
case and its donor. -/
theorem phaseRow_holds (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a) {g : Group} {c : Cell} (hg : g.ok = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ)) {row : Row}
    (hok : row.ok g c = true) (hcase : caseRow row → row.Holds g c P a) :
    row.Holds g c P a := by
  have ha0 : 0 < a := by linarith
  obtain ⟨-, hEK, hE⟩ := Group.edges_real hg hlo hhi
  have hEa {i : ℕ} (hi : i ≤ g.K) : a ≤ (g.edge i).real a :=
    hEK.symm.le.trans (hE i g.K hi le_rfl)
  have hwin {k : ℕ} {w : ℕ × ℕ} (hw : g.windowOK k w = true) : w.1 ≤ g.K := by
    simp only [Group.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
    omega
  cases row with
  | half four i i' => exact hcase trivial
  | dword four slots => exact hcase trivial
  | dcap i => exact hcase trivial
  | pair w v => exact Row.holds_pair hP ha0 (periodCaps hP h420 hH ha) hg hlo hhi hok
  | pairY k w v => exact Row.holds_pairY hP ha0 (periodCaps hP h420 hH ha) hg hlo hhi hok
  | growth i j h p gg l => exact Row.holds_growth hP ha0 hg hlo hhi hok
  | reflect i j h p gg l => exact Row.holds_reflect hP ha0 hg hlo hhi hok
  | pure k w =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hk, -⟩, -⟩, -⟩, -⟩ := hok
    intro h₁ h₂ h₃
    exact Shared.pureTriple U S P a _ _ _ hP h420 (Cert8A.actualPeriod_mul hP ha0 hk) h₁ h₂ h₃
  | g31 k j w v tail =>
    simp only [Row.ok, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hk, -⟩, hw⟩, hv⟩, -⟩, -⟩, -⟩ := hok
    intro hj ht1 hbud hj2
    simp only [Group.edgeAt] at ht1 hbud hj2 ⊢
    have h3 : ((3 - j : ℕ) : ℝ) = 3 - j := by rcases hj with rfl | rfl <;> norm_num
    rw [h3] at hbud ⊢
    have hta := hEa (hwin hw)
    have hT := ha0.le.trans (hEa (hwin hv))
    have hL := Shared.repeatedSlotTriple U S P a _ _ ((g.edge w.1).real a)
      ((g.edge v.1).real a) j hP h420 (Cert8A.actualPeriod_mul hP ha0 hk) hj hta ht1 hT hbud hj2
    have hW : min ((k : ℝ) * a) ((g.edge w.1).real a - a) ≤
        if tail then (g.edge w.1).real a - a else k * a := by
      cases tail
      · simp
      · simp
    have hX := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) j)
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hmono (X X' : ℝ) (h : X ≤ X') : max 0 (X / (j + 1)) / 8 ≤ max 0 X' / (8 * (j + 1)) := by
      rw [mul_comm (8 : ℝ), ← div_div, ← max_div_div_right hj1.le, zero_div]
      exact div_le_div_of_nonneg_right (max_le_max le_rfl
        (div_le_div_of_nonneg_right h hj1.le)) (by norm_num)
    refine le_trans (le_of_eq (by ring)) (hL.trans (add_le_add le_rfl (hmono _ _ ?_)))
    linarith
  | lev i =>
    simp only [Row.ok, Nat.blt_eq] at hok
    exact T7.levPrefix_le_of_excess hP h420 hH ha (ha0.trans_le (hEa hok.le))

/-- **A phase cell.** On multiples of `420` with `a ≥ 1/24` at a scale of a checked group, a
checked cell whose density and donor rows hold under `P(23/60) > 1/12` gives
`P(23/60) ≤ 1/12`. -/
theorem phaseCell_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 24 ≤ a) {g : Group} {c : Cell} (hg : g.ok = true) (hc : c.ok g = true)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    (hcase : 1 / 12 < P (23 / 60) → ∀ r ∈ c.rows, caseRow r.1 → r.1.Holds g c P a) :
    P (23 / 60) ≤ 1 / 12 := by
  by_contra! hH
  have hs : ((cutoff.val : ℚ) : ℝ) = 23 / 60 := by norm_num [cutoff, NQ.val, NQ.den]
  have hb : ((bench.val : ℚ) : ℝ) = 1 / 12 := by norm_num [bench, NQ.val, NQ.den]
  have hrows : ∀ r ∈ c.rows, r.1.ok g c = true := by
    have hc' := hc
    simp only [Cell.ok, Bool.and_eq_true, List.all_eq_true] at hc'
    exact hc'.1.1.1.1.1.1
  have h := Cell.sound hP (periodCaps hP h420 hH ha) h420 hg hc hlo hhi fun r hr =>
    phaseRow_holds hP h420 hH ha hg hlo hhi (hrows r hr) (hcase hH r hr)
  rw [hs, hb] at h
  linarith

end Erdos361.A2
