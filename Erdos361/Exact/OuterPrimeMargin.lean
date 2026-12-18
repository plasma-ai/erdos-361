module

public import Erdos361.Exact.OuterPrimeClass
public import Mathlib.Analysis.SpecificLimits.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear margins for the two prime-ramp counts -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal.OuterPrime

private theorem div_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => (↑(n / d) : ℝ) / n) atTop (𝓝 (1 / (d : ℝ))) := by
  apply Shared.tendsto_div_of_abs_sub_le (K := 1) le_rfl
  refine Eventually.of_forall fun n => ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (↑(n / d) : ℝ) ≤ n / (d : ℝ) := Nat.cast_div_le
  have hu : (n : ℝ) / d < ↑(n / d) + 1 := by
    rw [div_lt_iff₀ hd', mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_mul_eq_mul_div, one_mul, abs_le]
  constructor <;> linarith

private theorem eventually_less {f g : ℕ → ℕ} {x y : ℝ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 x))
    (hg : Tendsto (fun n => (g n : ℝ) / n) atTop (𝓝 y)) (hlt : x < y) :
    ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [hf.eventually_lt hg hlt, eventually_gt_atTop 0] with n h hn
  exact_mod_cast (div_lt_div_iff_of_pos_right (by exact_mod_cast hn : (0 : ℝ) < n)).mp h

private theorem add_limit {f g : ℕ → ℕ} {x y : ℝ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 x))
    (hg : Tendsto (fun n => (g n : ℝ) / n) atTop (𝓝 y)) :
    Tendsto (fun n => ((↑(f n + g n)) : ℝ) / n) atTop (𝓝 (x + y)) :=
  (hf.add hg).congr fun n => by rw [Nat.cast_add, add_div]

private theorem scale_limit (b : ℕ) {f : ℕ → ℕ} {x : ℝ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n => ((↑(b * f n)) : ℝ) / n) atTop (𝓝 (b * x)) :=
  (hf.const_mul _).congr fun n => by rw [Nat.cast_mul, mul_div_assoc]

private theorem fixed_limit (b : ℕ) :
    Tendsto (fun n : ℕ => (b : ℝ) / n) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

/-- A single choice of k makes n/k small relative to both margins.
The finite exceptional costs are then absorbed for large n. -/
theorem margin {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {s : ℝ} (hl : 1 / ((p : ℝ) - 1) < s) (hu : s < 2 / ((p : ℝ) - 1))
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, 2 ∣ n → ¬ p ∣ n → p - 1 ∣ 2 * n →
      ∃ t m a : ℕ, Data p n (M n) t m a ∧ Margin p (M n) m (n / k) := by
  let u : ℝ := 1 / ((p : ℝ) - 1)
  have hp' : (11 : ℝ) ≤ p := by exact_mod_cast hp11
  have hpos : 0 < u := one_div_pos.mpr (by linarith)
  have htop : s < 2 * u := by unfold u; rw [← mul_div_assoc, mul_one]; exact hu
  have hlim := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨k, hk, hsmall, hhi⟩ := ((eventually_gt_atTop 0).and
    (((hlim.const_mul (p : ℝ)).eventually (gt_mem_nhds (by simpa using hpos : (p : ℝ) * 0 < u))).and
      (hlim.eventually (gt_mem_nhds (by linarith : 0 < (2 * u - s) / 2))))).exists
  have hm : Tendsto (fun n : ℕ => (↑(n / (p - 1)) : ℝ) / n) atTop (𝓝 u) := by
    have h := div_limit (by omega : 0 < p - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
    exact h
  let t := p / 2
  have ht : 5 ≤ t := by unfold t; omega
  have ho : p = 2 * t + 1 := by have := hp.eq_two_or_odd; unfold t; omega
  have hW := div_limit hk
  have hL := add_limit (fixed_limit (p * width p)) hW
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually_less (fixed_limit (p * (t + 1))) hm hpos,
    eventually_less (add_limit hm (fixed_limit (width p))) hM (by simpa only [add_zero] using hl),
    eventually_less (fixed_limit p) hW (by positivity),
    eventually_less (scale_limit p hL) hm (by simpa using hsmall),
    eventually_less (add_limit hM (scale_limit 2 hL)) (scale_limit 2 hm)
      (by simp only [Nat.cast_ofNat, zero_add]; linarith)] with n hsize hroom hfloor hcost hend
  intro heven hnd hdiv
  let m := n / (p - 1)
  have htarget : ∃ a : ℕ, a ≤ 1 ∧ n = t * (2 * m + a) := by
    rw [show p - 1 = 2 * t by omega] at hdiv
    obtain ⟨v, hv⟩ := hdiv
    have hn : n = t * v := by nlinarith
    have hm' : m = v / 2 := by
      unfold m
      rw [show p - 1 = 2 * t by omega, hn, mul_comm 2 t, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel_left _ (by omega : 0 < t)]
    exact ⟨v % 2, by omega, by rw [show 2 * m + v % 2 = v by omega]; exact hn⟩
  obtain ⟨a, ha, hn⟩ := htarget
  have hw : p * p ≤ width p := by
    apply Nat.mul_le_mul_left
    nlinarith
  exact ⟨t, m, a, ⟨hp, ht, ho, hnd, heven, ha, hn, hsize,
    (Nat.add_le_add_left hw _).trans hroom.le, by omega⟩,
    ⟨hroom.le, hfloor.le, hcost.le, hend⟩⟩

end Erdos361.Reciprocal.OuterPrime
