module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed triple `(t, t, t - k a)` on any even class

On multiples of an
even `d` whose non-dividing indices other than `4` are at least `m`, the triple of windows of length
`a` through `t, t, t - k a` with `(k + 1) a < t ≤ (k + 2) a` and `3t - k a ≤ 1 + a` carries at most
`a + max(0, 5t - 1 - (3k + 4) a)/(2m)`. This is `Row18.mixedTriple_le_of_short` with the class
`210` and the index bound `8` replaced by `d` and `m`. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.T3

open Shared
open OpenMathAgents (sumFinset)

/-- **The mixed triple `(t, t, t - k a)`**. On multiples of an even `d` whose non-dividing
indices other than `4` are at least `m > 0`, a standing profile of scale `a > 0` and a cutoff
`t` with `(k + 1) a < t ≤ (k + 2) a` and `3t - k a ≤ 1 + a` has
`2 Z_a(t) + Z_a(t - k a) ≤ a + max(0, 5t - 1 - (3k + 4) a)/(2m)`. An excess `δ` saturates the
triple at the period `x` with index `e ≥ m` and purity height `H + eδ`,
`H = 1 - 3t + (k + 2) a`. The short slot carries a nonzero label: otherwise the two top slots
share a support of size `e/2` whose double misses the even target. That label's fiber lies
above the purity height and the zero fiber in `[x, (t - k a) n]`, so their holes give
`2eδ ≤ 5t - 1 - (3k + 4) a` against the total `a/e - δ`. -/
theorem mixedTriple_le_of_index {d m : ℕ} (hd2 : 2 ∣ d) (hm0 : 0 < m)
    (hm : ∀ e : ℕ, 0 < e → ¬ e ∣ d → e ≠ 4 → m ≤ e) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {k : ℕ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, d ∣ n)
    (ha : 0 < a) (ht : k * a + a < t) (htk : t ≤ k * a + 2 * a) (hsum : 3 * t - k * a ≤ 1 + a) :
    2 * windowMass P a t + windowMass P a (t - k * a) ≤
      a + max 0 (5 * t - 1 - 3 * (k * a) - 4 * a) / (2 * m) := by
  classical
  have hka : 0 ≤ (k : ℝ) * a := by positivity
  by_contra! hgt
  set δ := 2 * windowMass P a t + windowMass P a (t - k * a) - a with hδdef
  have hm0r : (0 : ℝ) < 2 * m := by positivity
  have hδm : max 0 (5 * t - 1 - 3 * (k * a) - 4 * a) < 2 * m * δ := by
    rw [← div_lt_iff₀' hm0r]
    linarith
  have hδ : 0 < δ := by
    have := div_nonneg (le_max_left 0 (5 * t - 1 - 3 * (k * a) - 4 * a)) hm0r.le
    linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![t, t, t - k * a] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * t - k * a := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, hTle, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, hsumA, hnestA⟩,
      ⟨hholes, -⟩, -, hpure⟩ :=
    T3.saturatedTriple d U S P a _ a δ tv T hP hd hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hδdef]
        ring) hδ
  have : NeZero e := ⟨he0.ne'⟩
  have hem : (m : ℝ) ≤ e := by
    exact_mod_cast hm e he0 hed (he4 hd2 htv0)
  rw [htvsum] at hpure
  -- The short slot carries a nonzero label.
  have hA1 : A 1 = A 0 := (hnestA 1 0 le_rfl).antisymm (hnestA 0 1 le_rfl)
  obtain ⟨α, hα2, hα0⟩ : ∃ α ∈ A 2, α ≠ 0 := by
    by_contra! h
    have hA2 : A 2 = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hA0 2, h⟩
    have hcard : 2 * (A 0).card = e := by
      rw [Fin.sum_univ_three, hA1, hA2, Finset.card_singleton] at hAcard
      omega
    have hbC : b ∉ A 0 + A 0 := by
      intro hb
      obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := Finset.mem_add.mp hb
      have : b ∈ sumFinset A := (OpenMathAgents.mem_sumFinset_iff A b).mpr
        ⟨![c₁, c₂, 0], fun i => by
          fin_cases i
          exacts [hc₁, hA1 ▸ hc₂, hA0 2], by simp [Fin.sum_univ_three, hc]⟩
      exact (hsumA b).mp this rfl
    obtain ⟨n, hn, hdn⟩ := (hev.and hd).exists
    have := (halfWordZMod e n (A 0) (by rw [hn.2.1]; exact hbC)).2 ⟨(A 0).card, by omega⟩
      (even_iff_two_dvd.mpr (hd2.trans hdn))
    omega
  -- The holes of the two short labels against the total.
  let H (n : ℕ) : ℝ := (1 - (3 * t - k * a) + 2 * a + e * δ) * n - θ n
  have hT2 : Tendsto (fun n => (T 2 n : ℝ) / n) U (𝓝 (t - k * a)) := hTlim 2
  have hgap := (hT2.sub hP.scale).eventually
    (lt_mem_nhds (show (0 : ℝ) < t - k * a - a by linarith))
  have hrow : ∀ᶠ n in U, 2 * ((leastPositive (S n) : ℝ) / n) -
      max 0 ((T 2 n : ℝ) / n - (leastPositive (S n) : ℝ) / n + (e : ℝ) / n) -
      max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n) ≤
        (e * ∑ i, ∑ β ∈ A i, (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n := by
    filter_upwards [hev, hpure, hgap, hl (eventually_gt_atTop 0)] with n hn hpn hgn hn0
    obtain ⟨hex, -, -, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxT : leastPositive (S n) < T 2 n := by
      rw [← sub_div, div_pos_iff_of_pos_right hn', sub_pos] at hgn
      exact_mod_cast hgn
    have hT2n : (T 2 n : ℝ) ≤ n := (hTle 2 n).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (by simp [htv]; linarith))
    -- Each fiber of the short window lies in an interval of its label.
    have hfiber (β : ZMod e) (lo : ℤ)
        (hlo : ∀ z ∈ windowFiber (S n) (leastPositive (S n)) e (T 2 n) β, lo ≤ (z : ℤ)) :
        (leastPositive (S n) : ℝ) - max 0 ((T 2 n : ℝ) - lo + e) ≤
          e * (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) := by
      have hcard := Shared.mul_card_le_of_modEq
        (F := windowFiber (S n) (leastPositive (S n)) e (T 2 n) β) (A := lo) (B := T 2 n) (e := e)
        (fun z hz => ⟨hlo z hz, by
          simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
          exact_mod_cast hz.1.1⟩)
        (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp (by
          simp only [windowFiber, Finset.mem_filter] at hz hz'
          rw [hz.2.1, hz'.2.1]))
      have hcard' : (e : ℝ) * (windowFiber (S n) (leastPositive (S n)) e (T 2 n) β).card ≤
          max 0 ((T 2 n : ℝ) - lo + e) := by
        exact_mod_cast hcard
      have hdiv : ((leastPositive (S n) / e : ℕ) : ℝ) * e = leastPositive (S n) := by
        exact_mod_cast Nat.div_mul_cancel hex
      have hholes : ((leastPositive (S n) / e : ℕ) : ℝ) -
          (windowFiber (S n) (leastPositive (S n)) e (T 2 n) β).card ≤
            windowHoles (S n) (leastPositive (S n)) e (T 2 n) β := by
        unfold windowHoles
        rcases le_total (windowFiber (S n) (leastPositive (S n)) e (T 2 n) β).card
          (leastPositive (S n) / e) with h | h
        · exact (Nat.cast_sub h).ge
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left hholes (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    -- The zero fiber lies above `x`.
    have h0 := hfiber 0 (leastPositive (S n)) fun z hz => by
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      obtain ⟨⟨-, hzT⟩, -, hzS⟩ := hz
      have hz0 : 0 < z := by omega
      exact Nat.cast_le.mpr (Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from ⟨hz0, hzS⟩))
    rw [Int.cast_natCast] at h0
    -- The nonzero fiber lies above the purity height.
    have hα := hfiber α ⌈H n⌉ fun z hz => by
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      obtain ⟨⟨hzT, -⟩, hzα, hzS⟩ := hz
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans hT2n
        exact_mod_cast this
      have hlt := hpn z hzS hzn (by rw [hzα]; exact hα0)
      exact Int.ceil_le.mpr (by exact_mod_cast hlt.le)
    have hceil : max 0 ((T 2 n : ℝ) - (⌈H n⌉ : ℤ) + e) ≤ max 0 ((T 2 n : ℝ) - H n + e) :=
      max_le_max le_rfl (by linarith [Int.le_ceil (H n)])
    -- The two short labels are among the summands.
    have hsub : ({0, α} : Finset (ZMod e)) ⊆ A 2 := by
      intro β hβ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl
      exacts [hA0 2, hα2]
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun β =>
      (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ)) fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_pair (Ne.symm hα0)] at hpair
    have hslot := Finset.single_le_sum (f := fun i => ∑ β ∈ A i,
      (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ))
      (fun i _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ 2)
    have hsum := mul_le_mul_of_nonneg_left (hpair.trans hslot) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    rw [mul_add] at hsum
    have hm₁ : max 0 ((T 2 n : ℝ) / n - (leastPositive (S n) : ℝ) / n + (e : ℝ) / n) =
        max 0 ((T 2 n : ℝ) - leastPositive (S n) + e) / n := by
      rw [← max_div_div_right hn'.le, zero_div, add_div, sub_div]
    have hm₂ : max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n) =
        max 0 ((T 2 n : ℝ) - H n + e) / n := by
      rw [← max_div_div_right hn'.le, zero_div]
      congr 1
      ring
    rw [hm₁, hm₂]
    calc 2 * ((leastPositive (S n) : ℝ) / n) - max 0 ((T 2 n : ℝ) - leastPositive (S n) + e) / n -
          max 0 ((T 2 n : ℝ) - H n + e) / n =
          (2 * (leastPositive (S n) : ℝ) - max 0 ((T 2 n : ℝ) - leastPositive (S n) + e) -
            max 0 ((T 2 n : ℝ) - H n + e)) / n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn'.le
  -- The limit.
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hl
  have hH : Tendsto (fun n => H n / n) U (𝓝 (1 - (3 * t - k * a) + 2 * a + e * δ)) := by
    have h := (hone.const_mul (1 - (3 * t - k * a) + 2 * a + e * δ)).sub hθ
    rw [mul_one, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    show (1 - (3 * t - k * a) + 2 * a + e * δ) * ((n : ℝ) / n) - θ n / n =
      ((1 - (3 * t - k * a) + 2 * a + e * δ) * n - θ n) / n
    rw [sub_div, mul_div_assoc]
  have hL := ((hP.scale.const_mul 2).sub ((tendsto_const_nhds (x := (0 : ℝ))).max
    ((hT2.sub hP.scale).add (hzero e)))).sub
    ((tendsto_const_nhds (x := (0 : ℝ))).max ((hT2.sub hH).add (hzero e)))
  have hR : Tendsto (fun n => (e * ∑ i, ∑ β ∈ A i,
      (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n) U (𝓝 (e * (a / e - δ))) := by
    simpa only [mul_div_assoc] using hholes.const_mul (e : ℝ)
  have hlim := le_of_tendsto_of_tendsto hL hR hrow
  have hea : (e : ℝ) * (a / e) = a := by field_simp
  simp only [add_zero, mul_sub, hea] at hlim
  rw [max_eq_right (show (0 : ℝ) ≤ t - k * a - a by linarith)] at hlim
  have heδ := mul_le_mul_of_nonneg_right hem hδ.le
  have hmδ : 0 < (m : ℝ) * δ := mul_pos (by exact_mod_cast hm0) hδ
  have := le_max_right 0 (5 * t - 1 - 3 * (k * a) - 4 * a)
  rcases max_cases 0 (t - k * a - (1 - (3 * t - k * a) + 2 * a + e * δ)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h] at hlim <;> linarith


end Erdos361.T3
