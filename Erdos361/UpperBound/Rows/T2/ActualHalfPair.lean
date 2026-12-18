module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Saturated half-word tails from actual moving cutoffs -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T2

/-- A fixed fractional excess in an actual budgeted half pair gives a fixed odd
quotient and a physical tail at the limiting height. The eventual period is
positive and can have zero limiting scale. -/
theorem actual_halfPair_tail_of_eventual_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a H δ : ℝ} {y T W : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n : ℕ in U, 60 ∣ n) (hδ : 0 < δ)
    (hy : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n)
    (hbudget : ∀ᶠ n : ℕ in U, 2 * (T n + W n) + 1 ≤ n + y n)
    (hheight : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in U,
      (T n : ℝ) + W n - 3 * (y n : ℝ) / 2 ≤ (H + ε) * n)
    (hex : ∀ᶠ n in U, (1 / 2 + δ) * (y n : ℝ) <
      ((rowResidues (S n) (y n) (T n)).card : ℝ) + (rowResidues (S n) (y n) (W n)).card) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧
      b ≠ 0 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ ∀ c ∈ C, LabelTail U S e c H := by
  classical
  let Q e n := ∃ A B : Finset (ZMod e),
    SaturatedWindowPair (S n) n (y n) (min (T n) (W n)) (max (T n) (W n)) e A B
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (2 * δ))
  have hsat : ∀ᶠ n in U, ∃ e ∈ Set.Iic J, Q e n := by
    filter_upwards [h60, hy, hbudget, hex, hP.omits] with n hn60 hyn hnB hnEx hnO
    have heven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn60)
    have hsort : min (T n) (W n) + max (T n) (W n) = T n + W n := min_add_max _ _
    let M := fun R => (rowResidues (S n) (y n) R).card
    have hsum : M (min (T n) (W n)) + M (max (T n) (W n)) = M (T n) + M (W n) := by
      rcases le_total (T n) (W n) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, add_comm]
    have hpos : (0 : ℝ) < (y n : ℝ) := by exact_mod_cast hyn.1
    change (1 / 2 + δ) * (y n : ℝ) < (M (T n) : ℝ) + (M (W n) : ℝ) at hnEx
    have hstrict : y n < 2 * (M (min (T n) (W n)) + M (max (T n) (W n))) := by
      rw [hsum]
      exact_mod_cast (show (y n : ℝ) < 2 * ((M (T n) : ℝ) + (M (W n) : ℝ)) by
        nlinarith only [hnEx, mul_pos hδ hpos])
    obtain ⟨e, A, B, h⟩ := halfWordSaturatedWindow hyn.2 hyn.1 hnO heven
      min_le_max (by rwa [hsort]) hstrict
    have hcap : 2 * (M (T n) + M (W n)) * e ≤ (e + 1) * y n := by
      rw [← hsum]
      calc
        _ ≤ 2 * ((A.card + B.card) * (y n / e)) * e :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.capacity)
        _ = _ := by rw [Nat.mul_assoc 2, Nat.mul_assoc, Nat.div_mul_cancel h.orderDvd,
          ← Nat.mul_assoc, h.rank]
    have hcapR : 2 * ((M (T n) : ℝ) + (M (W n) : ℝ)) * e ≤ ((e : ℝ) + 1) * y n := by
      exact_mod_cast hcap
    have he : (0 : ℝ) < e := Nat.cast_pos.mpr h.orderPos
    have hmul := mul_lt_mul_of_pos_right hnEx (show 0 < 2 * (e : ℝ) by positivity)
    have hd : (e : ℝ) < 1 / (2 * δ) := by
      apply (lt_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
      apply lt_of_mul_lt_mul_right _ hpos.le
      nlinarith only [hmul, hcapR]
    exact ⟨e, (Nat.cast_lt.mp (hd.trans hJ)).le, A, B, h⟩
  obtain ⟨e, _, hevent⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iic J)).mp hsat
  obtain ⟨_, _, _, h₀⟩ := hevent.exists
  let _ : NeZero e := ⟨h₀.orderPos.ne'⟩
  obtain ⟨A, hA⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hevent
  obtain ⟨B, hAB⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hA
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨n, hn60, hbn, h⟩ := (h60.and (hb.and hAB)).exists
  have hno : ¬ e ∣ 60 := fun h' => h.targetNotDvd (h'.trans hn60)
  have hb₀ : b ≠ 0 := fun h' => h.targetNotDvd ((ZMod.natCast_eq_zero_iff n e).mp (hbn.trans h'))
  have hzero : (0 : ZMod e) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add h.zero (h.nested h.zero)
  refine ⟨e, b, A + B, A10.seven_le_of_not_dvd_sixty h.orderPos hno, h.orderOdd, hno, hb₀,
    hzero, h.halfRank, hbn ▸ h.omits, hb, fun c hc ε hε => ?_⟩
  have hε₂ : 0 < ε / 2 := by positivity
  have herr := ((tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hP.le_atTop).eventually
    (gt_mem_nhds hε₂)
  filter_upwards [hAB, hheight (ε / 2) hε₂, herr, hP.le_atTop (eventually_gt_atTop 0)] with N hHN hN heps hN₀
  intro z hz hcut
  apply hHN.tail z (hz.symm ▸ hc)
  have hErr := (div_lt_iff₀ (Nat.cast_pos.mpr hN₀)).mp heps
  rw [← Nat.cast_add, min_add_max, Nat.cast_add]
  nlinarith only [hN, hcut, hErr]

/-- A fixed fractional excess in an actual budgeted half pair gives a fixed odd
quotient under an eventual exact physical height bound. -/
theorem actual_halfPair_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a H δ : ℝ} {y T W : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hδ : 0 < δ)
    (hy : ∀ᶠ n in U, 0 < y n ∧ y n ∈ S n)
    (hbudget : ∀ᶠ n : ℕ in U, 2 * (T n + W n) + 1 ≤ n + y n)
    (hheight : ∀ᶠ n : ℕ in U, (T n : ℝ) + W n - 3 * (y n : ℝ) / 2 ≤ H * n)
    (hex : ∀ᶠ n in U, (1 / 2 + δ) * (y n : ℝ) <
      ((rowResidues (S n) (y n) (T n)).card : ℝ) + (rowResidues (S n) (y n) (W n)).card) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧
      b ≠ 0 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ ∀ c ∈ C, LabelTail U S e c H := by
  apply actual_halfPair_tail_of_eventual_height hP h60 hδ hy hbudget _ hex
  intro ε hε
  exact hheight.mono fun n hn => hn.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (Nat.cast_nonneg n))

end Erdos361.T2
