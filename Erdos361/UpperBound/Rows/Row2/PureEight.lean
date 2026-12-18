module

public import Erdos361.UpperBound.Rows.Row2.PureRanks
public import Erdos361.UpperBound.Anchors.A15.PureEightProfile

import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The fixed pure-eight gate on multiples of 4620 -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.Row2

open A15 Shared

private theorem eightRanks : ∀ (e : Fin 35) (r : Fin 6), ¬ e.val ∣ 4620 →
    e.val < 7 * r.val → 8 * r.val + 3 ≤ e.val + 8 →
    (e.val % 2 = 0 → 8 * r.val + 4 ≤ e.val + 8) →
    (e.val = 13 ∧ r.val = 2) ∨ (e.val = 19 ∧ r.val = 3) ∨ (e.val = 27 ∧ r.val = 4) := by
  decide +kernel

/-- A fixed pure-eight violation has one of the three exceptional orders and
retains the aperiodic image and the pullback of the actual finite word. -/
def FixedEightQuotient (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 8 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧
    (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin 8 => R) ↔ (r.cast : ZMod e) ∈ W) ∧
    ((e = 13 ∧ Q.card = 2) ∨ (e = 19 ∧ Q.card = 3) ∨ (e = 27 ∧ Q.card = 4))

/-- The pure-eight rank test excludes every order other than 13, 19 and 27
at a strict `1/7` violation on the fixed arithmetic class. -/
theorem exists_fixedEightQuotient {S : AddSubmonoid ℕ} {n x T : ℕ} (hn : n ∉ S) (hclass : 4620 ∣ n)
    (hx : x ∈ S) (hx₀ : 0 < x) (hbudget : 8 * T + 1 ≤ n + x)
    (hstrict : x < 7 * (rowResidues S x T).card) : ∃ e, FixedEightQuotient S n x e T := by
  obtain ⟨e, he, hex, heD, hmiss, haper, hpre, hcap, ho, hep⟩ :=
    exists_even_power_quotient (h := 4) (by decide) hn hclass
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hclass)) hx hx₀ hbudget
  let r := ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card
  have hrank : e < 7 * r := Nat.lt_of_mul_lt_mul_right (a := x) (calc
    e * x = x * e := Nat.mul_comm _ _
    _ < (7 * (rowResidues S x T).card) * e := Nat.mul_lt_mul_of_pos_right hstrict he
    _ = 7 * ((rowResidues S x T).card * e) := Nat.mul_assoc _ _ _
    _ ≤ 7 * (r * x) := Nat.mul_le_mul_left 7 hcap
    _ = _ := (Nat.mul_assoc _ _ _).symm)
  have ho' : 8 * r + 3 ≤ e + 8 := by dsimp [r]; omega
  have he' (h : e % 2 = 0) : 8 * r + 4 ≤ e + 8 := by
    have h₂ := hep (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
    dsimp [r]
    omega
  exact ⟨e, he, hex, hmiss, haper, hpre, eightRanks ⟨e, by omega⟩ ⟨r, by omega⟩ heD hrank ho' he'⟩

private theorem fixedEight_order {S : AddSubmonoid ℕ} {n x e T : ℕ}
    (h : FixedEightQuotient S n x e T) : e = 13 ∨ e = 19 ∨ e = 27 := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  exact h.imp And.left (Or.imp And.left And.left)

private theorem fixedEight_orderNineteen {S : AddSubmonoid ℕ} {n x T : ℕ}
    (h : FixedEightQuotient S n x 19 T) : ActualEightfoldQuotient S n x 19 T := by
  obtain ⟨he, hex, hmiss, haper, hpre, h⟩ := h
  refine ⟨he, hex, hmiss, haper, hpre, Or.inr ⟨rfl, ?_⟩⟩
  rcases h with ⟨ha, -⟩ | ⟨-, ha⟩ | ⟨ha, -⟩
  · omega
  · exact ha
  · omega

/-- Extract a fixed exceptional quotient from a physical eightfold excess. -/
theorem exists_fixedEight_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) (hviol : a / 7 < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ), (e = 13 ∨ e = 19 ∨ e = 27) ∧ Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧ ∀ᶠ n in U, FixedEightQuotient (S n) n (leastPositive (S n)) e (T n) := by
  let x := fun n => leastPositive (S n)
  have hx := minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hT, hb, hord, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 8
    (fun _ => t) hP.toIsProfile hx hone (by linarith only [ha]) (fun _ => ht)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using hbudget)
  let good (n e : ℕ) := FixedEightQuotient (S n) n (x n) e (T 0 n)
  have hstrict := ((hmass 0).const_mul 7).sub hx.tendsto
  have hpos : 0 < 7 * windowMass P a t - a := by linarith only [hviol]
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hP.omits, hx.mem, hclass, hb, hstrict.eventually (lt_mem_nhds hpos),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hxmem hc hbud hratio hn₀
    have hs (i : Fin 8) : T i n = T 0 n := le_antisymm (hord i 0 le_rfl n) (hord 0 i le_rfl n)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbud
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h := sub_pos.mp hratio
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact exists_fixedEightQuotient hn hc.1 hxmem hc.2 hbud (by exact_mod_cast h)
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have he : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have heBound : ∀ᶠ n in U, eₙ n ≤ 27 := he.mono fun _ hn => by
    rcases fixedEight_order hn with h | h | h <;> omega
  obtain ⟨e, -, hconst⟩ := boundedEventuallyConst U eₙ 27 heBound
  have hgood : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, he] with n hn h
    simpa only [hn] using h
  exact ⟨e, T 0, fixedEight_order (hgood.exists.choose_spec), hT 0, hmass 0, hgood⟩

/-- The remaining fixed pure-eight comparison concerns only orders 13 and 27. -/
def RemainingPureEight : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t : ℝ) (e : ℕ) (T : ℕ → ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    dualStart ≤ a → a ≤ highStart → bound < P cutoff → 0 ≤ t → 8 * t ≤ 1 + a →
    a / 7 < windowMass P a t → (e = 13 ∨ e = 27) → Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) →
    Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)) → (∀ᶠ n in U, FixedEightQuotient (S n) n (leastPositive (S n)) e (T n)) → False

/-- Order nineteen closes by its existing tail and score certificate, leaving
only the two remaining actual quotient comparisons. -/
theorem eighth_window_of_remaining (hrest : RemainingPureEight) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hal : dualStart ≤ a) (har : a ≤ highStart)
    (hex : bound < P cutoff) (ht : 0 ≤ t) (hb : 8 * t ≤ 1 + a) : windowMass P a t ≤ a / 7 := by
  by_contra! hviol
  have ha : 0 < a := (by norm_num [dualStart] : 0 < dualStart).trans_le hal
  obtain ⟨e, T, he, hT, hz, hact⟩ := exists_fixedEight_of_excess hP hclass ha ht hb hviol
  by_cases h19 : e = 19
  · subst e
    have hx₀ := hclass.mono fun _ hn => hn.2
    have hx := minimumPeriod hP hx₀ ha
    have hlo : (1 / 40 : ℝ) ≤ a := (by norm_num [dualStart] : (1 / 40 : ℝ) ≤ dualStart).trans hal
    have hcap := orderNineteen_pureEight_profile hP hx hx₀ hT hz
      (hact.mono fun _ hn => fixedEight_orderNineteen hn) hlo har hb hviol
    norm_num [cutoff, bound] at hex
    linarith only [hcap, hex]
  · exact hrest U S P a t e T hP hclass hal har hex ht hb hviol
      (he.imp_right (fun h => h.resolve_left h19)) hT hz hact

end Erdos361.Row2
