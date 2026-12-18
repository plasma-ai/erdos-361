module

public import Erdos361.Exact.ElevenProfileSmallDefs
import all Erdos361.UpperBound.Rows.Row20.Tiny
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Rows.Row20.SmallTripledEight
import Erdos361.UpperBound.Rows.Row20.SmallTripledEighteen
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Window bounds at the order-eleven tie

The finite quotient estimates use the loss in class zero. The remaining
arguments use only the strict excess at the geometric anchor. The finite
reversal applies even when the minimum divided by the target tends to zero.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open A15 Row20 Shared

/-- The quotient cap bounds every finite budgeted window pair, including at zero scale. -/
private theorem eleven_finite_tripled {rate : SmallTripledRate} {lo hi : ℝ}
    (hcap : ElevenSmallTripledCapsAt rate lo hi) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hloss : ¬ElevenFull U S 11)
    (hexA : benchmark < P anchor) (hal : lo ≤ a) (har : a ≤ hi) (haU : a ≤ shortStart)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in U, ∀ t u : ℕ, t ≤ ⌊anchor * n⌋₊ → u ≤ ⌊anchor * n⌋₊ →
      3 * (t + u) + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤
        (rate.value + η) * leastPositive (S n) := by
  filter_upwards [hcap U S P a hP hclass hm hloss hexA hal har η hη, hclass, hP.omits,
    finiteSmallTripledEight hP hclass (haU.trans (by norm_num [shortStart, highStart])) hexA,
    finiteSmallTripledEighteen hP hclass haU hexA] with n hn hc hno h8 h18
  have hordered (t u : ℕ) (htu : t ≤ u) (hu : u ≤ ⌊anchor * n⌋₊)
      (hb : 3 * (t + u) + 1 ≤ n + leastPositive (S n)) :
      ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤ (rate.value + η) * leastPositive (S n) := by
    by_contra! hv
    let y := leastPositive (S n)
    let k := (rowResidues (S n) y t).card + (rowResidues (S n) y u).card
    have hstrict : rate.numerator * y < rate.denominator * k := by
      have hnom := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) y)
      change (rate.value + η) * y < ((rowResidues (S n) y t).card : ℝ) +
        (rowResidues (S n) y u).card at hv
      cases rate
      · have hh : (13 : ℝ) * y < 34 * k := by
          norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hv
          dsimp [k]
          push_cast
          linarith only [hv, hnom]
        exact_mod_cast hh
      · have hh : (3 : ℝ) * y < 8 * k := by
          norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hv
          dsimp [k]
          push_cast
          linarith only [hv, hnom]
        exact_mod_cast hh
    obtain ⟨e, he, hQ, hR, hK⟩ := exists_smallTripledQuotient rate hno hc.1
      (Row2.leastPositive_mem hc.2) hc.2 hb hstrict
    by_cases horder : e = 8
    · subst e
      have h := h8 t u htu hu hb hQ (hK.trans (congrArg (· + 1) hR))
      have hrate : (4 / 11 : ℝ) ≤ rate.value + η := by
        cases rate <;> norm_num [SmallTripledRate.value, SmallTripledRate.numerator,
          SmallTripledRate.denominator] <;> linarith only [hη]
      exact hv.not_ge (h.trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
    · by_cases horder₁₈ : e = 18
      · subst e
        have h := h18 t u hb hQ hR (hK.trans (congrArg (· + 1) hR))
        have hrate : (3 / 8 : ℝ) ≤ rate.value + η := by
          cases rate <;> norm_num [SmallTripledRate.value, SmallTripledRate.numerator,
            SmallTripledRate.denominator] <;> linarith only [hη]
        exact hv.not_ge (h.trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
      · exact hv.not_ge (hn t u htu hu hb e he horder horder₁₈ hQ hR hK)
  intro t u ht hu hb
  rcases le_total t u with h | h
  · exact hordered t u h hu hb
  · simpa only [add_comm] using hordered u t h ht (by simpa only [add_comm] using hb)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The two finite reversals above the residual prefix at one third minus the anchor. -/
theorem eleven_tiny_remainder (hgate : ElevenSmallTripledCapsAt .tiny 0 (1 / 135))
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hloss : ¬ElevenFull U S 11)
    (hexA : benchmark < P anchor) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 135) :
    P anchor - P (1 / 3 - anchor) ≤
      (13 / 34) * (2 * anchor - 1 / 3 + (5 / 3 - 13 / 34) / 135) / 2 := by
  let y (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊anchor * n⌋₊
  let N (n : ℕ) := n / 3
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 a) := hP.scale
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by norm_num [anchor])))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (1 / 3)) := by
    apply tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop
    filter_upwards with n
    have h₁ : (N n : ℝ) * 3 + (n % 3 : ℕ) = n := by
      exact_mod_cast (show N n * 3 + n % 3 = n by simpa [N, mul_comm] using Nat.div_add_mod n 3)
    have h₂ : ((n % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n % 3 ≤ 2 by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % 3)]
  obtain ⟨-, hq⟩ := Row2.sub_cutoff_limit hP.le_atTop hN hT (by norm_num [anchor])
  have hqP := profileAlongCutoffs U S P hP.toIsProfile (fun n => N n - T n) _ hq
  have hTP := profileAlongCutoffs U S P hP.toIsProfile T _ hT
  have hsmall := hy.eventually (gt_mem_nhds (show a < 1 / 100 by linarith))
  have htwo : Tendsto (fun n : ℕ => (2 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hP.le_atTop
  apply le_of_forall_pos_le_add
  intro ε hε
  have hfinite := eleven_finite_tripled hgate hP hS hm hloss hexA ha₀ ha₁
    (ha₁.trans (by norm_num [shortStart])) hε
  norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hfinite
  have hb := (((hT.const_mul 2).sub (tendsto_const_nhds (x := (1 / 3 : ℝ)))).add
    (hy.const_mul (5 / 3 - 13 / 34))).const_mul (13 / 34 / 2)
  have hlimit := ((hqP.add hb).add (hT.const_mul (ε / 2))).add htwo
  have hcount := le_of_tendsto_of_tendsto hTP hlimit (by
    filter_upwards [hS, hfinite, hsmall, hP.le_atTop (eventually_ge_atTop 1000)] with n hSn hn hsmallN hn₀
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hyN : (y n : ℝ) < n / 100 := ((div_lt_iff₀ hn').mp hsmallN).trans_eq (by ring)
    have hnum : (1000 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTlo := (abs_le.mp (abs_floor_sub_le (show 0 ≤ anchor by norm_num [anchor]) n)).1
    have hThi := Nat.floor_le (mul_nonneg (show 0 ≤ anchor by norm_num [anchor]) (Nat.cast_nonneg n))
    change -(2 : ℝ) ≤ (T n : ℝ) - anchor * n at hTlo
    change (T n : ℝ) ≤ anchor * n at hThi
    have hspan : (n + y n - 1) / 3 ≤ 2 * T n := by
      have h : n + y n ≤ 6 * T n := by
        exact_mod_cast (show (n : ℝ) + y n ≤ 6 * T n by norm_num [anchor] at hTlo; linarith)
      omega
    have hfit : T n + 2 * y n ≤ (n + y n - 1) / 3 := by
      have h : 3 * T n + 6 * y n + 1 ≤ n := by
        exact_mod_cast (show 3 * (T n : ℝ) + 6 * y n + 1 ≤ n by norm_num [anchor] at hThi; linarith)
      omega
    have hc := finite_remainder (Row2.leastPositive_mem hSn.2) hSn.2 hε.le hspan hfit hn
    refine (div_le_div_of_nonneg_right hc hn'.le).trans_eq ?_
    dsimp [N]
    field_simp
    ring)
  norm_num [anchor] at hcount ⊢
  linarith

/-- A positive limiting minimum permits inward trimming of the tripled pairs. -/
theorem eleven_mesh_tripled (h : ElevenSmallTripledCapsAt .small (1 / 135) shortStart)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hloss : ¬ElevenFull U S 11)
    (hexA : benchmark < P anchor) (hal : 1 / 135 ≤ a) (har : a ≤ shortStart)
    (t u : ℝ) (ht : 0 ≤ t) (htA : t ≤ anchor) (hu : 0 ≤ u) (huA : u ≤ anchor)
    (hb : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u ≤ 3 * a / 8 := by
  have ha : 0 < a := by linarith only [hal]
  let x := fun n => leastPositive (S n)
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let t' : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hne (i : Fin 6) : 0 ≤ t' i := by fin_cases i <;> first | exact ht | exact hu
  have hsum : ∑ i, t' i ≤ 1 + a := by simp [t', Fin.sum_univ_six]; linarith only [hb]
  obtain ⟨W, hW, -, hbud, hord, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 t'
    hP.toIsProfile hx hone (by linarith only [ha]) hne hsum
  have hlim (η : ℝ) (hη : 0 < η) : windowMass P a t + windowMass P a u ≤ (3 / 8 + η) * a := by
    have hcap := eleven_finite_tripled h hP hclass hm hloss hexA hal har har hη
    apply le_of_tendsto_of_tendsto ((hmass 0).add (hmass 1)) (hx.tendsto.const_mul (3 / 8 + η))
    filter_upwards [hcap, hbud] with n hn hbn
    have heq (i j : Fin 6) (he : t' i = t' j) : W i n = W j n :=
      le_antisymm (hord i j he.le n) (hord j i he.ge n)
    rw [Fin.sum_univ_six] at hbn
    have hbn' : 3 * (W 0 n + W 1 n) + 1 ≤ n + leastPositive (S n) := by
      have h₂ := heq 2 0 rfl
      have h₃ := heq 3 1 rfl
      have h₄ := heq 4 0 rfl
      have h₅ := heq 5 1 rfl
      change W 0 n + W 1 n + W 2 n + W 3 n + W 4 n + W 5 n + 1 ≤
        n + leastPositive (S n) at hbn
      omega
    have ht' : W 0 n ≤ ⌊anchor * n⌋₊ := Nat.le_floor
      ((hW 0 n).trans (mul_le_mul_of_nonneg_right htA (Nat.cast_nonneg n)))
    have hu' : W 1 n ≤ ⌊anchor * n⌋₊ := Nat.le_floor
      ((hW 1 n).trans (mul_le_mul_of_nonneg_right huA (Nat.cast_nonneg n)))
    have hcmp := hn (W 0 n) (W 1 n) ht' hu' hbn'
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa [SmallTripledRate.value, SmallTripledRate.numerator,
      SmallTripledRate.denominator] using hcmp) (Nat.cast_nonneg n)
  by_contra! hbad
  let η := (windowMass P a t + windowMass P a u - 3 * a / 8) / (2 * a)
  have hη : 0 < η := div_pos (by linarith only [hbad]) (by positivity)
  have hEq : η * a = (windowMass P a t + windowMass P a u - 3 * a / 8) / 2 := by
    dsimp [η]
    field_simp [ha.ne']
  nlinarith only [hlim η hη, hEq, hbad]

end Erdos361.Reciprocal
