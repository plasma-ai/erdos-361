module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows
import Erdos361.Certificates.Row6PairCap.SmallCover
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row5.PairCap
import all Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.FinalPairNine
import Erdos361.Exact.FinalPairThirteen
import Erdos361.Exact.FinalSmallRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Window pair caps at equality at 37/84

A saturated pair would force a strict bound in every possible order.
Only the short class requires ruling out full mass on multiples of
thirteen. In the full class the zero tail also excludes periods at
least one, so the cap holds at every actual period.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row6
open Certificates (NQ)
open Certificates.Row6PairCap (smallClass_bounds smallClasses)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}

private theorem final_pair_cap (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hy : IsActualPeriod U S y Y) (hY : Y < 1 ∨ 0 < a) {D : ℝ}
    (hcase : (D = 149 / 320 ∧ 1 / 25 ≤ a) ∨
      (D = 37 / 84 ∧ ¬ ∃ μ lam : ZMod 13 → ℝ,
        LabelProfile U S (37 / 84) 13 μ lam ∧ μ 0 = 37 / 84) ∨
      (∃ l C : NQ, (l, C) ∈ smallClasses ∧ (l.val : ℝ) ≤ a ∧ D = C.val))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ min ((1 + Y) / 2) (D + 3 * Y / 2)) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have has : a ≤ 37 / 84 := by
    refine le_of_not_gt fun h => ?_
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (37 / 84) h.le
    linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := hclass.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have h₃ : ∀ᶠ n : ℕ in U, 3 ∣ n := hclass.mono fun _ hn => (by norm_num : 3 ∣ 4620).trans hn
  set C := min D (1 / 2 - Y) with hCdef
  have hC₁ : C ≤ D := min_le_left _ _
  have hC₂ : C ≤ 1 / 2 - Y := min_le_right _ _
  have htotal : u + v ≤ C + 3 * Y / 2 := by
    refine huv.trans (le_of_eq ?_)
    rw [hCdef, ← min_add_add_right, min_comm]
    congr 1
    ring
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (htotal : u + v ≤ C + 3 * Y / 2) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := C) hP hEven hy
      (by linarith only [hC₂]) (show 0 < P (37 / 84) by linarith only [hm]) _ hu huv htotal
    intro x z e b A B L R hmin hxz hxzC _ hOdd hb₀ hA₀ hAB hmiss hrank hL hR hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (hclass.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have htail' (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c D :=
      labelTail_mono (htail c hc) hC₁
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
    exfalso
    apply hm.ge.not_gt
    rcases saturatedOrders hOdd hdiv with rfl | rfl | he₁₇
    · have hY' : Y < 1 := by
        by_contra! h
        have ha' := hY.resolve_left (not_lt.mpr h)
        apply ha'.not_ge
        refine Shared.le_of_eventually_le_div hP.scale
          ((tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)).mono_left hP.le_atTop) ?_
        filter_upwards [htail 0 hT₀ (1 / 2) (by norm_num)] with n hn
        have h9 : 9 ∈ S n := hn 9 (by decide) (by
          have := mul_nonpos_of_nonpos_of_nonneg
            (show C + 1 / 2 ≤ 0 by linarith only [h, hC₂]) (Nat.cast_nonneg (α := ℝ) n)
          norm_num
          linarith only [this])
        exact_mod_cast (show leastPositive (S n) ≤ 9 from Nat.sInf_le ⟨by decide, h9⟩)
      exact final_pair_nine hP hy hL hR
        (by linarith only [hmin, hxzC, ha, hY', hC₂]) h₃ hb hb₀ hA₀ hAB hrank hmiss
        (hsaturated.mono fun _ hn => hn.2) (by linarith only [hxzC, hC₂])
        (by linarith only [hy.pos, hC₂]) htail
    · rcases hcase with ⟨rfl, hl⟩ | ⟨rfl, hnot⟩ | ⟨l, D, hlD, hl, rfl⟩
      · exact final_pair_thirteen hP hl has hb₀ hsaturated htail'
      · exact final_pair_thirteen_short hP ha has hb₀ hsaturated htail' hnot
      · exact final_pair_thirteen_small hlD hP hl has hb₀ hsaturated htail'
    · rcases hcase with ⟨rfl, hl⟩ | ⟨rfl, _⟩ | ⟨l, D, hlD, hl, rfl⟩
      · exact final_rank hP hclass hl he₁₇ hOdd hb₀ hb hT₀ hrank htail'
      · exact final_rank_short hP hclass ha he₁₇ hOdd hb₀ hb hT₀ hrank htail'
      · exact final_rank_small hlD hP hclass hl he₁₇ hOdd hb₀ hb hT₀ hrank htail'
  rcases le_total u v with h | h
  · exact hpair hu h htotal
  · rw [add_comm]
    exact hpair hv h (by linarith only [htotal])

/-- The short pair cap, including zero least scale. -/
theorem final_shortPairCap (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (hnot : ¬ ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (37 / 84) 13 μ lam ∧ μ 0 = 37 / 84)
    (hy : IsActualPeriod U S y Y) (hY : Y < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ min ((1 + Y) / 2) (37 / 84 + 3 * Y / 2)) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 :=
  final_pair_cap hP hclass hm hy (.inl hY) (.inr (.inl ⟨rfl, hnot⟩)) hu hv huv

/-- The pair cap of any small-scale class. -/
theorem final_smallPairCap (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28) {l C : NQ}
    (hlC : (l, C) ∈ smallClasses) (ha : (l.val : ℝ) ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : Y < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ min ((1 + Y) / 2) (C.val + 3 * Y / 2)) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 :=
  final_pair_cap hP hclass hm hy (.inl hY) (.inr (.inr ⟨l, C, hlC, ha, rfl⟩)) hu hv huv

/-- Every small-scale class has a positive lower endpoint, so periods of any size work. -/
theorem final_smallWindowPairCap (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28) {l C : NQ}
    (hlC : (l, C) ∈ smallClasses) (ha : (l.val : ℝ) ≤ a)
    (hy : IsActualPeriod U S y Y) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ min ((1 + Y) / 2) (C.val + 3 * Y / 2)) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 :=
  final_pair_cap hP hclass hm hy (.inr ((smallClass_bounds hlC).1.trans_le ha))
    (.inr (.inr ⟨l, C, hlC, ha, rfl⟩)) hu hv huv

/-- If the least scale is at least 1/25, the full cap holds for every actual period. -/
theorem final_windowPairCap (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (ha : 1 / 25 ≤ a) (hy : IsActualPeriod U S y Y) : WindowPairCap P Y := by
  have hYa : a ≤ Y := by
    refine Shared.le_of_eventually_le_div hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have : leastPositive (S n) ≤ y n := Nat.sInf_le ⟨hy0, hyS⟩
    exact_mod_cast this
  intro u v hu hv hbud
  refine final_pair_cap (D := 149 / 320) hP hclass hm hy (.inr (by linarith only [ha]))
    (.inl ⟨rfl, ha⟩) hu hv (le_min ?_ ?_)
  · linarith only [hbud]
  · linarith only [hbud, hYa, ha]

/-- Arbitrary nonnegative cutoffs cost the excess over the pair budget. -/
theorem final_pairTrim (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (ha : 1 / 25 ≤ a) (hy : IsActualPeriod U S y Y) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2) :=
  Row5.pairCap_of_halfBudget hP.toIsProfile hy.pos.le
    (final_windowPairCap hP hclass hm ha hy) u v hu hv

/-- The full cap at the least positive period. -/
theorem final_leastWindowPairCap (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (ha : 1 / 25 ≤ a) : WindowPairCap P a :=
  final_windowPairCap hP hclass hm ha (leastPositive_actualPeriod hP (by linarith only [ha]))

end Erdos361.Reciprocal
