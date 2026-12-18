module

public import Erdos361.Exact.FourthProfileThirteenBoundedData
import Erdos361.Exact.FourthProfileLiteral
import Erdos361.Exact.FourthProfileThirteenBounded
import Erdos361.Exact.FourthProfileThirteenHigh
import Erdos361.Exact.FourthProfileThirteenLower
import Erdos361.Exact.FourthProfileThirteenLowerWord
import Erdos361.Exact.FourthProfileThirteenPrime
import Erdos361.Exact.FourthProfileThirteenRank
import Erdos361.Exact.FourthProfileThirteenShallow
import Erdos361.Exact.FourthProfileThirteenTop
import Erdos361.Exact.FourthProfileThirteenUpperDirect
import Erdos361.UpperBound.Rows.Row25.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality on the order-thirteen ramp below a quarter -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The direct cells, moving donor duals and two shoulder cells exclude
equality for the entire upper ratio range. -/
theorem fourth_thirteen_upper {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded D) (ha : 1593 / 8000 * s ≤ a) (hb : a ≤ s / 4)
    (htop : windowMass P a s ≤ a / 4) : False := by
  rcases le_total a (367 / 1600 * s) with h | h
  · exact fourth_thirteen_direct D hbound ha h
  rcases le_total a (497 / 2000 * s) with h' | h'
  · exact fourth_thirteen_middle D hbound h h' htop
  exact fourth_thirteen_shoulder D hbound h' hb

/-- On the closed cutoff interval, a competitive profile below
minimum scale one tenth fills the zero label modulo thirteen. -/
theorem fourth_profile_thirteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hn : ∀ᶠ n in U, ¬13 ∣ n) (ha : 0 ≤ a) (hu : a < 1 / 10)
    (hl : 41 / 180 ≤ s) (hr : s ≤ 47 / 200) (hm : (3 * s - 3 / 12) / 13 ≤ P s) :
    P s = (3 * s - 3 / 12) / 13 ∧
      ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s := by
  have hrow := Row25.holds s (by norm_num; exact hl) (by norm_num; exact hr)
  have h := Shared.profileLeOfThreshold U S P 4620 s _ hP.toIsProfile (by linarith)
    ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at h
  refine ⟨by linarith, ?_⟩
  by_contra hmiss
  have D : FourthThirteenData U S P a s :=
    ⟨hP, hS, hn, ha, hu, hl, hr, by unfold Row25.bound; linarith, hmiss⟩
  have h420 := hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  have hlit : FourthLiteralCap U S P a := by
    intro hpos e he ht
    exact fourth_thirteen_literal hP h420 hpos he ht
  have hrank : FourthRankEquality := by
    intro p k hk hn v hv hsum
    exact fourth_thirteen_rank hk hn v hv hsum
  rcases le_total a (1 / 40) with h₀ | h₀
  · exact fourth_thirteen_shallow D h₀ (fun _ => fourth_thirteen_shallow_guards D hrank)
      (fourth_thirteen_g22_guards D hrank hlit)
  have hf : FourthThirteenFloor D := fourth_thirteen_floor D
  have hb : FourthThirteenBounded D := fourth_thirteen_bounded D
  have htop := fourth_thirteen_top D hf hb h₀
  rcases le_total a (1593 / 8000 * s) with h₁ | h₁
  · apply fourth_thirteen_lower D h₀ h₁ htop
    · intro e he
      exact fourth_thirteen_no_tail D hrank hlit h₀ he
    · intro e he
      have hx := leastPositive_actualPeriod hP (by linarith)
      exact (hf h₀ hx (by linarith) (e := fun _ => e) he).exists.choose_spec
  rcases le_total a (s / 4) with h₂ | h₂
  · exact fourth_thirteen_upper D hb h₁ h₂ htop
  exact fourth_thirteen_high D hb h₂ htop

end Erdos361.Reciprocal
