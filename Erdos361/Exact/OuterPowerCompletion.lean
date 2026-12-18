module

public import Erdos361.Exact.CriticalMultiples
public import Mathlib.Analysis.SpecificLimits.Basic
import all Erdos361.Exact.OuterExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completion from a dense prefix of multiples

The short residue argument needs a margin for q − g terms. The
completion itself only uses the prefix length and the number of
missing multiples, and permits other terms outside the prefix.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Complete any sufficiently large multiple deficit using distinct
prefix multiples. The same density threshold works for all ambient sets. -/
theorem outer_power_completes {q k L : ℕ} (hq : 0 < q) (hk : 0 < k) (hL : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ N : ℕ, n ≤ k * N →
      ∀ A : Finset ℕ, Avoids A n → ((multiplesInInterval N q \ A).card : ℝ) ≤ ε * n →
      ∀ B ⊆ A \ multiplesInInterval N q, ∀ W : ℕ, (∑ b ∈ B, b) + W = n →
        q ∣ W → n ≤ L * W → False := by
  let T := 2 * k
  let C := L * q * T * (4 * T + 3)
  have hC : 0 < C := by unfold C T; positivity
  refine ⟨1 / (2 * (C : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (k * q), eventually_ge_atTop (2 * C)] with n hn hn'
  intro N hlo A hav hH B hB W hsum hdiv hwidth
  let H := (multiplesInInterval N q \ A).card
  have hholes : C * (H + 1) ≤ n := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hH
    have h : H * (2 * C) ≤ n := by exact_mod_cast hH
    linarith only [h, hn']
  have hdef : n - (∑ b ∈ B, b) = W := by omega
  apply forbid_deficit_of_multiples (k := T) hq hav hB (hdef.symm ▸ hdiv) _ _ (by omega)
  · rw [hdef]
    apply Nat.le_of_mul_le_mul_left _ hL
    refine le_trans ?_ (hholes.trans hwidth)
    have hcost : 2 * (H + 2 * T) + 3 ≤ (4 * T + 3) * (H + 1) := by
      linarith [Nat.zero_le (T * H)]
    exact (Nat.mul_le_mul_left L (Nat.mul_le_mul_left q (Nat.mul_le_mul_left T hcost))).trans_eq
      (by unfold C; ring)
  · have hN : q ≤ N := Nat.le_of_mul_le_mul_left (hn.trans hlo) hk
    have hP : 1 ≤ N / q := Nat.div_pos hN hq
    have hreach : N ≤ q * (2 * (N / q)) :=
      (Nat.lt_mul_div_succ N hq).le.trans (Nat.mul_le_mul_left _ (by omega))
    exact hlo.trans ((Nat.mul_le_mul_left k hreach).trans_eq (by unfold T; ring))

/-- A fixed integer k supplies both margins. There is also room for
all terms of the signed-residue and complementary witnesses. -/
theorem outer_power_margin {q g : ℕ} {N : ℕ → ℕ} {s : ℝ}
    (hlt : g < q) (hs : 0 < s) (hu : s < 1 / 2) (hgap : ((q - g : ℕ) : ℝ) * s < 1)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, n ≤ k * N n ∧ (q - g) * N n + n / k ≤ n ∧
      n ≤ 2 * k * (n - (q - g) * N n) ∧ 2 * N n + 1 ≤ n ∧ q * q ≤ N n := by
  obtain ⟨k, hk, hm⟩ := outer_margin (q := q - g + 1) (by omega) hs
    (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact hgap) hN
  refine ⟨k, hk, ?_⟩
  filter_upwards [hm, hN.eventually (gt_mem_nhds hu), eventually_ge_atTop k,
      eventually_ge_atTop (k * (q * q))] with n hm' hn hn' hq
  obtain ⟨hlo, hhi⟩ := hm'
  rw [Nat.add_sub_cancel] at hhi
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans_le hn')
  refine ⟨hlo, hhi, ?_, ?_, Nat.le_of_mul_le_mul_left (hq.trans hlo) hk⟩
  · have hP : 1 ≤ n / k := Nat.div_pos hn' hk
    rw [Nat.mul_comm 2 k, Nat.mul_assoc]
    exact (Nat.lt_mul_div_succ n hk).le.trans (Nat.mul_le_mul_left k (by omega))
  · have h : 2 * N n < n := by
      exact_mod_cast (show 2 * (N n : ℝ) < n by linarith [(div_lt_iff₀ hn₀).mp hn])
    omega

end Erdos361.Reciprocal
