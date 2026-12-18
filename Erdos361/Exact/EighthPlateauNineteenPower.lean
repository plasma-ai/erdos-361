module

public import Erdos361.Exact.EighthPlateauGap
import Erdos361.Exact.EighthPlateauSmallReverse
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Translated copies of a projected window in the plateau gap estimate -/

@[expose] public section

open Filter Finset Topology

namespace Erdos361.Reciprocal

open Shared

private theorem nineteen_copies {S : AddSubmonoid ℕ} {x E T N k e : ℕ}
    {C : Finset (ZMod e)} (hx : x ∈ S) (hx₀ : 0 < x) (hxE : x ≤ E)
    (hET : E ≤ T) (hN : E + k * x ≤ N)
    (hd : e ∣ x) (hC : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) = C) :
    (k + 1) * (rowResidues S x E).card ≤ ∑ r ∈ C, (labelMembers S N e r).card := by
  classical
  rw [(projectedPrefixCard S x E hx hx₀).1]
  let F := (lastWindow x E).filter (· ∈ S)
  have hsize : ((range (k + 1)) ×ˢ F).card = (k + 1) * F.card := by
    rw [card_product, card_range]
  refine hsize.ge.trans ((card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 + p.1 * x) ?_ ?_).trans
    (card_biUnion_le (s := C) (t := labelMembers S N e)))
  · rintro ⟨i, z⟩ hp
    obtain ⟨hi, hz⟩ := mem_product.mp hp
    obtain ⟨hzW, hzS⟩ := mem_filter.mp hz
    obtain ⟨hzE, hz₀⟩ := mem_lastWindow.mp hzW
    have hzc : (z : ZMod e) ∈ C := by
      rw [← hC, ← ZMod.cast_natCast hd z]
      exact mem_image_of_mem _ (natCast_mem_rowResidues hzS (hzE.trans hET))
    have hix : i * x ≤ k * x := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (mem_range.mp hi))
    apply mem_biUnion.mpr
    refine ⟨_, hzc, mem_labelMembers.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · dsimp; omega
    · dsimp; omega
    · exact S.add_mem hzS (by simpa [smul_eq_mul] using S.nsmul_mem hx i)
    · simp [show (x : ZMod e) = 0 from (ZMod.natCast_eq_zero_iff _ _).mpr hd]
  · rintro ⟨i, z⟩ hi ⟨j, w⟩ hj heq
    change z + i * x = w + j * x at heq
    have hzw : z = w := eq_of_mem_lastWindow (mem_filter.mp (mem_product.mp hi).2).1
      (mem_filter.mp (mem_product.mp hj).2).1 (by
        simpa using congrArg (fun y : ℕ => (y : ZMod x)) heq)
    subst w
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hx₀ (Nat.add_left_cancel heq)) rfl

/-- Each phase in the last window contributes at least k + 1
members of its label through s. The gap caps each such label at s/2. -/
theorem eighth_plateau_nineteen_rank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    {e : ℕ} [NeZero e] {T : ℕ → ℕ} {t : ℝ} {C : Finset (ZMod e)}
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hC : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = C)
    (k : ℕ) (ht : a < t) (hb : t + k * a ≤ s) :
    (e : ℝ) * ((k : ℝ) + 1) * windowMass P a t ≤ C.card * (s / 2) := by
  let x (n : ℕ) := leastPositive (S n)
  let N (n : ℕ) := ⌊s * n⌋₊
  let E (n : ℕ) := min (T n) (N n - k * x n)
  have hs : 0 ≤ s := by linarith [D.hl]
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 t) := by
    have h := hT.min ((hN.sub (hx.tendsto.const_mul (k : ℝ))).max (tendsto_const_nhds (x := 0)))
    rw [min_eq_left (le_max_of_le_left (by linarith : t ≤ s - k * a))] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [E, Nat.cast_min, natCast_sub_eq_max, Nat.cast_mul,
      ← min_div_div_right (Nat.cast_nonneg n), ← max_div_div_right (Nat.cast_nonneg n),
      zero_div, sub_div, mul_div_assoc, x]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs e
  have hmass : (e : ℝ) * ((k : ℝ) + 1) * windowMass P a t ≤ ∑ r ∈ C, μ r := by
    apply le_of_tendsto_of_tendsto
      ((projectedPrefixLimit U S P _ a D.hP.toIsProfile hx E t hE).const_mul _)
      (tendsto_finsetSum C fun r _ => hL.mass r)
    filter_upwards [hC, hx.mem, D.hS, hx.tendsto.eventually_lt hE ht,
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hxn hp hlt hn₀
    have hxE : x n < E n := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn₀)).mp hlt
    have hNE : E n + k * x n ≤ N n := by
      have := min_le_right (T n) (N n - k * x n)
      change E n ≤ _ at this
      omega
    have hle := nineteen_copies hxn hp.2 hxE.le (min_le_left (T n) (N n - k * x n))
      hNE hn.1 hn.2
    rw [← mul_div_assoc, ← sum_div, ← mul_sum, ← Nat.cast_sum, mul_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg e)
  exact hmass.trans (by simpa using sum_le_sum (s := C) fun r _ => eighth_plateau_gap D hL r)

/-- The five reversed windows leave a prefix whose tenfold
projection must occupy too many labels. -/
theorem eighth_plateau_nineteen_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (hl : 1 / 18 ≤ a) (hu : a < 5 / 81) (hc : LongThirdCap U S P) : False := by
  let t := min s ((1 + 9 * a) / 4) - 5 * a
  have hs := D.hl
  have hs' := D.hu
  have ht : a < t := by unfold t; rw [min_def]; split <;> linarith
  have ht' : t + 5 * a ≤ s := by unfold t; linarith [min_le_left s ((1 + 9 * a) / 4)]
  have ht'' : t + 5 * a ≤ (1 + 9 * a) / 4 := by
    unfold t
    linarith [min_le_right s ((1 + 9 * a) / 4)]
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hz : a / 10 < windowMass P a t := by
    rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a)
      (by linarith), sub_zero]
    have hq := eighth_plateau_reverse D (hc hx) D.ha.le 5
      (min_le_left s ((1 + 9 * a) / 4)) (by
        norm_num
        linarith [min_le_right s ((1 + 9 * a) / 4)])
    push_cast at hq
    apply lt_of_lt_of_le _ hq
    rw [min_def]
    split <;> linarith
  obtain ⟨e, T, b, w, C, he, hno, -, hcard, -, -, -, -, -, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := 10) (β := 1 / 10) D.hP hx (D.hS.mono fun _ hn => hn.1)
      (by decide) (by decide) (by norm_num) (by linarith : 0 ≤ t) (by norm_num; linarith)
      (by linarith)
  have he8 : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hno (by decide)
  have hr : 13 * (C.card : ℝ) ≤ 2 * e := by
    have h12 : e ≠ 12 := by rintro rfl; exact hno (by decide)
    exact_mod_cast (show 13 * C.card ≤ 2 * e by omega)
  let _ : NeZero e := ⟨he.ne'⟩
  have hmass := eighth_plateau_nineteen_rank (C := C) D hT
    (hev.mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩) 5 ht (by norm_num; exact ht')
  norm_num at hmass
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  linarith only [hmass, mul_le_mul_of_nonneg_right hr (show 0 ≤ s by linarith),
    mul_lt_mul_of_pos_left hs' he', mul_lt_mul_of_pos_left hz he',
    mul_le_mul_of_nonneg_left hl he'.le, he']

end Erdos361.Reciprocal
