module

public import Erdos361.UpperBound.Anchors.A15.TripledTails
public import Erdos361.UpperBound.Anchors.A15.TripledWidths

import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Limiting heights for the repeated core of a violating tripled pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared

/-- The actual quotient of a fixed order has eventually constant input supports
and target. The omitted target and aperiodicity are inherited by its core. -/
theorem exists_fixed_tripled_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T V : ℕ → ℕ} {e : ℕ}
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (x n) e (T n) (V n)) :
    ∃ b : ZMod e, ∃ X Y : Finset (ZMod e), 0 ∈ X ∧ 0 ∈ Y ∧
      b ∉ tripled X Y ∧ Aperiodic (tripled X Y) ∧
      ∀ᶠ n : ℕ in U, e ∣ x n ∧ (n : ZMod e) = b ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = X ∧
        (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Y := by
  have he : 0 < e := hQ.exists.choose_spec.1
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨X, hX⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨Y, hY⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hQn, hbn, hXn, hYn⟩ := (hQ.and (hb.and (hX.and hY))).exists
  obtain ⟨-, -, hmiss, haper, -⟩ := hQn
  rw [hXn, hYn, hbn] at hmiss
  rw [hXn, hYn] at haper
  have hzero (W : ℕ) : (0 : ZMod e) ∈ (rowResidues (S n) (x n) W).image
      (ZMod.cast : ZMod (x n) → ZMod e) := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  refine ⟨b, X, Y, hXn ▸ hzero (T n), hYn ▸ hzero (V n), hmiss, haper, ?_⟩
  filter_upwards [hQ, hb, hX, hY] with n hn hbn hXn hYn
  exact ⟨hn.2.1, hbn, hXn, hYn⟩

/-- In a fixed actual quotient, the occupied input fibers and the strict
occupancy excess give both the unshortened and the shortened core tails. -/
theorem repeated_core_profile_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T V : ℕ → ℕ} {a t u zt zu rate : ℝ} {e : ℕ} (he : 0 < e)
    (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzt : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 zt))
    (hzu : Tendsto (fun n => ((rowResidues (S n) (x n) (V n)).card : ℝ) / n) U (𝓝 zu))
    {X Y : Finset (ZMod e)} (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = X ∧
      (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Y)
    (hrank : (X.card : ℝ) + Y.card - 1 ≤ rate * e) (hviol : rate * a < zt + zu)
    {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
    ProfileTail U S (1 : ZMod e) r (k * (t + u)) ∧
    (1 ≤ 2 * (k : ℝ) * (1 - ((X.card : ℝ) + Y.card - rate * e)) →
      ProfileTail U S (1 : ZMod e) r (k * (t + u - (2 - ((X.card : ℝ) + Y.card - rate * e)) * a))) := by
  let φ (n : ℕ) := x n / e
  let D (n : ℕ) := (∑ α ∈ X, windowHoles (S n) (x n) e (T n) α) +
    ∑ β ∈ Y, windowHoles (S n) (x n) e (V n) β
  let d : ℝ := ((X.card : ℝ) + Y.card) * (a / e) - (zt + zu)
  let q : ℝ := (X.card : ℝ) + Y.card - rate * e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < a / (e : ℝ) := div_pos hx.pos he'
  have hφ : Tendsto (fun n => (φ n : ℝ) / n) U (𝓝 (a / e)) := by
    refine (hx.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hQ] with n hn
    dsimp [φ]
    rw [Nat.cast_div hn.2.1 (by exact_mod_cast he.ne')]
    ring
  have hD : Tendsto (fun n => (D n : ℝ) / n) U (𝓝 d) := by
    refine ((hφ.const_mul ((X.card : ℝ) + Y.card)).sub (hzt.add hzu)).congr' ?_
    filter_upwards [hQ, hx.mem] with n hn hxn
    dsimp [D, φ]
    push_cast
    rw [← hn.2.2.1, ← hn.2.2.2, sum_windowHoles hxn hn.1 he hn.2.1, sum_windowHoles hxn hn.1 he hn.2.1]
    ring
  have hda : d < q * (a / e) := by
    have hmul : (e : ℝ) * (a / e) = a := mul_div_cancel₀ _ he'.ne'
    dsimp [d, q]
    nlinarith only [hviol, congrArg (fun y : ℝ => rate * y) hmul]
  have hq : q ≤ 1 := by dsimp [q]; linarith
  have hφD : ∀ᶠ n : ℕ in U, D n < φ n := by
    have hd : d < a / (e : ℝ) := hda.trans_le (by linarith [mul_le_mul_of_nonneg_right hq hp.le])
    filter_upwards [(hφ.sub hD).eventually (lt_mem_nhds (sub_pos.mpr hd)),
      hl (eventually_gt_atTop 0)] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h := (div_lt_div_iff_of_pos_right hn').mp (sub_pos.mp hn)
    exact_mod_cast h
  have hholes {n : ℕ} (α : ZMod e) (hα : α ∈ X) (β : ZMod e) (hβ : β ∈ Y) :
      windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (V n) β ≤ D n :=
    add_le_add (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hβ)
  have hen : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  constructor
  · intro ε hε
    have hlim := (((hT.add hV).add hen).const_mul (k : ℝ))
    simp only [add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), hQ, hx.mem, hφD,
      hl (eventually_gt_atTop 0)] with n hlimₙ hn hxn hdₙ hn₀ z hz hz'
    simp only [one_mul] at hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hcut : (k : ℝ) * ((T n : ℝ) + V n + e) / n < k * (t + u) + ε := by
      simpa only [mul_div_assoc, add_div] using hlimₙ
    have hcut' := (div_lt_iff₀ hn').mp hcut
    exact repeated_core_tail hxn he hn.2.1 hk (fun α hα β hβ => (hholes α hα β hβ).trans_lt hdₙ)
      hr z hz (by exact_mod_cast hcut'.le.trans hz')
  · intro hwidth ε hε
    have hfit : 0 < (2 * (k : ℝ)) * (a / e - d) - a / e := by
      have hcompare := mul_lt_mul_of_pos_left (sub_lt_sub_left hda (a / (e : ℝ))) (by positivity : 0 < 2 * (k : ℝ))
      have hlower := mul_le_mul_of_nonneg_right hwidth hp.le
      nlinarith only [hcompare, hlower]
    have hfitlim := (((hφ.sub hD).sub h1n).const_mul (2 * (k : ℝ))).sub hφ
    simp only [sub_zero] at hfitlim
    have hcover : ∀ᶠ n : ℕ in U, φ n ≤ k * (2 * (φ n - D n - 1)) + 1 := by
      filter_upwards [hfitlim.eventually (lt_mem_nhds hfit), hφD, hl (eventually_gt_atTop 0)] with n hn hDn hn₀
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hsub : (1 : ℕ) ≤ φ n - D n := by omega
      have hcast : ((φ n - D n - 1 : ℕ) : ℝ) = (φ n : ℝ) - D n - 1 := by
        rw [Nat.cast_sub hsub, Nat.cast_sub hDn.le, Nat.cast_one]
      have hpos : (φ n : ℝ) / n < (2 * (k : ℝ)) * (((φ n - D n - 1 : ℕ) : ℝ) / n) := by
        rw [hcast, sub_div, sub_div]
        exact sub_pos.mp hn
      apply Nat.le_trans _ (Nat.le_succ _)
      exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp (by
        simpa only [← mul_div_assoc, mul_comm (2 : ℝ) (k : ℝ), mul_assoc] using hpos :
          (φ n : ℝ) / n < ((k : ℝ) * (2 * ((φ n - D n - 1 : ℕ) : ℝ))) / n)).le
    have hend₀ := ((hT.add hV).sub (hx.tendsto.const_mul 2)).add ((hD.const_mul (e : ℝ)).add (hen.const_mul 2))
    have hend := hend₀.const_mul (k : ℝ)
    simp only [mul_zero, add_zero] at hend
    have hbound : (k : ℝ) * (t + u - 2 * a + (e : ℝ) * d) <
        (k : ℝ) * (t + u - (2 - q) * a) + ε := by
      have heq : (e : ℝ) * (a / e) = a := mul_div_cancel₀ _ he'.ne'
      have hmul := mul_lt_mul_of_pos_left hda he'
      rw [mul_left_comm (e : ℝ) q, heq] at hmul
      linarith only [mul_lt_mul_of_pos_left (show t + u - 2 * a + (e : ℝ) * d <
        t + u - (2 - q) * a by linarith only [hmul]) hk', hε]
    filter_upwards [hend.eventually (gt_mem_nhds hbound), hQ, hx.mem, hφD, hcover,
      hl (eventually_gt_atTop 0)] with n hlimₙ hn hxn hdₙ hcov hn₀ z hz hz'
    simp only [one_mul] at hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hnorm : (k : ℝ) * ((T n : ℝ) + V n - 2 * x n + e * ((D n : ℝ) + 2)) / n <
        (k : ℝ) * (t + u - (2 - q) * a) + ε := by
      convert hlimₙ using 1
      ring
    have hcut := (div_lt_iff₀ hn').mp hnorm
    exact repeated_core_shortened_tail hxn he hn.2.1 hdₙ hcov hholes hr z hz (by exact_mod_cast hcut.le.trans hz')

end Erdos361.A15
