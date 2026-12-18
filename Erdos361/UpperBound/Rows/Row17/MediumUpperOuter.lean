module

public import Erdos361.UpperBound.Rows.Row17.MediumLowerPacking
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two outer windows in the upper middle band -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row17

open A10 (mixedLabels)

/-- The outer windows use at most half a period when the clipped bottom and restored
short-triple shell have widths at most three quarters and one quarter of a period. -/
theorem LowerCutoffs.upper_outer_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hr : max 0 (τ - 3 * a) ≤ 3 * a / 4)
    (hshort : max 0 (τ - (1 + a) / 3) ≤ (1 / 4) * a) :
    windowMass P a τ + windowMass P a (τ - 2 * a) ≤ a / 2 := by
  classical
  by_contra! hexcess
  let v₀ := windowMass P a τ
  let v₂ := windowMass P a (τ - 2 * a)
  let δ := (v₀ + v₂ - a / 2) / 2
  have hδ : 0 < δ := by dsimp [δ, v₀, v₂]; linarith only [hexcess]
  let M (n : ℕ) := ((rowResidues (S n) (D.x n) (D.T₀ n)).card : ℝ) / n +
    ((rowResidues (S n) (D.x n) (D.T₂ n)).card : ℝ) / n
  have hM : Tendsto M U (𝓝 (v₀ + v₂)) := D.mass₀.add D.mass₂
  have hstrict : ∀ᶠ n in U, (D.x n : ℝ) / n / 2 + δ < M n :=
    ((D.period.tendsto.div_const 2).add tendsto_const_nhds).eventually_lt hM (by
      dsimp [δ, v₀, v₂]; linarith only [hexcess])
  let Q (e n : ℕ) := ∃ A B : Finset (ZMod e),
    SaturatedWindowPair (S n) n (D.x n) (D.T₂ n) (D.T₀ n) e A B
  obtain ⟨J, hJ⟩ := exists_nat_gt ((a + 1) / (2 * δ))
  have hpos : ∀ᶠ n in U, 0 < D.x n := by
    filter_upwards [D.period.tendsto.eventually (lt_mem_nhds D.period.pos)] with n hn
    by_contra! he
    rw [show D.x n = 0 by omega, Nat.cast_zero, zero_div] at hn
    exact (lt_irrefl 0) hn
  have hQ : ∀ᶠ n in U, ∃ e ∈ Set.Iic J, Q e n := by
    filter_upwards [hstrict, D.budgets, hP.omits, h60, D.period.mem, hpos,
      D.period.tendsto.eventually (gt_mem_nhds (show a < a + 1 by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hbud homit h60n hxS hx hmax hn₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hx' : D.x n < 2 * ((rowResidues (S n) (D.x n) (D.T₂ n)).card +
        (rowResidues (S n) (D.x n) (D.T₀ n)).card) := by
      have hM' : (D.x n : ℝ) / n < 2 * M n := by linarith only [hn, hδ]
      dsimp only [M] at hM'
      rw [← add_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right hnR] at hM'
      exact_mod_cast (show (D.x n : ℝ) < 2 * (((rowResidues (S n) (D.x n) (D.T₂ n)).card : ℝ) +
        (rowResidues (S n) (D.x n) (D.T₀ n)).card) by simpa only [add_comm] using hM')
    have heven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans h60n)
    obtain ⟨e, A, B, hsat⟩ := halfWordSaturatedWindow hxS hx homit heven
      ((D.nested n).2.1.trans (D.nested n).2.2) (by omega : 2 * (D.T₂ n + D.T₀ n) + 1 ≤ n + D.x n) hx'
    have he : (0 : ℝ) < e := Nat.cast_pos.mpr hsat.orderPos
    have hcapacity : 2 * (((rowResidues (S n) (D.x n) (D.T₂ n)).card +
        (rowResidues (S n) (D.x n) (D.T₀ n)).card) * e) ≤ (e + 1) * D.x n := by
      calc _ ≤ 2 * (((A.card + B.card) * (D.x n / e)) * e) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right e hsat.capacity)
        _ = _ := by
          rw [Nat.mul_assoc (A.card + B.card), Nat.div_mul_cancel hsat.orderDvd,
            ← Nat.mul_assoc 2 (A.card + B.card), hsat.rank]
    have hcapacity' : 2 * (((rowResidues (S n) (D.x n) (D.T₂ n)).card +
        ((rowResidues (S n) (D.x n) (D.T₀ n)).card : ℝ)) * e) ≤ ((e : ℝ) + 1) * D.x n := by
      exact_mod_cast hcapacity
    have hcap : 2 * (e : ℝ) * M n ≤ ((e : ℝ) + 1) * ((D.x n : ℝ) / n) := by
      convert div_le_div_of_nonneg_right hcapacity' hnR.le using 1
      · dsimp only [M]
        rw [← add_div]
        ring
      · ring
    have hprod := mul_lt_mul_of_pos_left hn (show 0 < 2 * (e : ℝ) by positivity)
    have heδ : (e : ℝ) * (2 * δ) < a + 1 := by nlinarith only [hprod, hcap, hmax]
    have heJ : (e : ℝ) < J := ((lt_div_iff₀ (by positivity : 0 < 2 * δ)).mpr heδ).trans hJ
    exact ⟨e, (Nat.cast_lt.mp heJ).le, A, B, hsat⟩
  obtain ⟨e, _, hE⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iic J)).mp hQ
  obtain ⟨_, _, _, hWitness⟩ := hE.exists
  have he := hWitness.orderPos
  let : NeZero e := ⟨he.ne'⟩
  obtain ⟨A, hA⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hE
  obtain ⟨B, hAB⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hA
  obtain ⟨_, hs⟩ := hAB.exists
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hRank : (2 : ℝ) * ((A.card : ℝ) + B.card) = (e : ℝ) + 1 := by exact_mod_cast hs.rank
  have hRankA := congrArg (fun x : ℝ => x * a) hRank
  have hdiv := hAB.mono fun _ h => h.orderDvd
  have hbottom := (D.bottom_le_of_card hP he hdiv (k := A.card) (hAB.mono fun n h =>
    le_of_eq (congrArg Finset.card h.shortProjection))).trans
      (mul_le_mul_of_nonneg_left hr (show 0 ≤ (A.card : ℝ) / e by positivity))
  have hbottom' : v₂ * (e : ℝ) ≤ (A.card : ℝ) * (3 * a / 4) := by
    apply (le_div_iff₀ heR).mp
    exact hbottom.trans_eq (by ring)
  refine hexcess.not_ge (le_of_mul_le_mul_right ?_ heR)
  change (v₀ + v₂) * (e : ℝ) ≤ (a / 2) * e
  by_cases hOne : A.card = 1
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hOne
    have hc0 : c = 0 := by simpa only [hc, Finset.mem_singleton, eq_comm] using hs.zero
    have hAz : A = {0} := by rw [hc, hc0]
    have hHalf : 2 * B.card + 1 = e := by simpa [hAz, Finset.singleton_zero] using hs.halfRank
    have htop := D.top_charge_of_trim hP hshort he hdiv
      (hAB.mono fun _ h => congrArg Finset.card h.longProjection) (by
        filter_upwards [hAB, h60] with n hn h60n
        change (n : ZMod e) ∈
          ((rowResidues (S n) (D.x n) (D.T₀ n)).image (ZMod.cast : ZMod (D.x n) → ZMod e)) +
          ((rowResidues (S n) (D.x n) (D.T₀ n)).image (ZMod.cast : ZMod (D.x n) → ZMod e)) +
          ((rowResidues (S n) (D.x n) (D.T₀ n)).image (ZMod.cast : ZMod (D.x n) → ZMod e))
        rw [hn.longProjection]
        exact triple_hits_of_half_support he hs.orderOdd h60n B (hs.nested hs.zero) hHalf)
    have htop' : v₀ * (e : ℝ) ≤ ((B.card : ℝ) - 1 / 4) * a := by
      apply (le_div_iff₀ heR).mp
      exact htop.trans_eq (by ring)
    simp only [hOne, Nat.cast_one] at hbottom' hRankA
    nlinarith only [hRankA, hbottom', htop']
  · have hTwo : (2 : ℝ) ≤ A.card := by
      have hApos := Finset.card_pos.mpr ⟨0, hs.zero⟩
      exact_mod_cast (show 2 ≤ A.card by omega)
    have hTwoA := mul_le_mul_of_nonneg_right hTwo D.period.pos.le
    have htop : v₀ ≤ (B.card : ℝ) / e * a := by
      apply le_of_tendsto_of_tendsto D.mass₀ (D.period.tendsto.const_mul _)
      filter_upwards [hAB, D.period.mem, hpos] with n hn hxS hx
      have hsum := Shared.sum_card_windowFiber (T := D.T₀ n) hxS hx hn.orderDvd
      rw [hn.longProjection] at hsum
      have hcap : (rowResidues (S n) (D.x n) (D.T₀ n)).card ≤ B.card * (D.x n / e) := by
        rw [← hsum]
        exact (Finset.sum_le_sum fun c _ => Shared.card_windowFiber_le_div he hn.orderDvd _ c).trans_eq
          (by simp)
      have hmul : (rowResidues (S n) (D.x n) (D.T₀ n)).card * e ≤ B.card * D.x n := by
        simpa only [Nat.mul_assoc, Nat.div_mul_cancel hn.orderDvd] using Nat.mul_le_mul_right e hcap
      exact phase_le_of_card he hmul
    have htop' : v₀ * (e : ℝ) ≤ (B.card : ℝ) * a := by
      apply (le_div_iff₀ heR).mp
      exact htop.trans_eq (by ring)
    nlinarith only [hRankA, hTwoA, hbottom', htop']

end Erdos361.Row17
