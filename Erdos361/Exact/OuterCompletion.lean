module

public import Erdos361.Exact.CriticalMultiples
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos361.Exact.OuterDensity
import Erdos361.Exact.ResidueLower
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact counts below the least-nondivisor boundary

A dense prefix supplies all sufficiently large multiple deficits. The
other terms may lie outside the prefix, which permits the same argument
at the reflected cutoff.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A competitive prefix excludes every subset outside the prefix
multiples that leaves a multiple deficit of at least n / L. -/
theorem outer_forbid_prefix {q k L : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (hL : 0 < L) :
    ∀ᶠ n in atTop, q = leastNondivisor n → ∀ N : ℕ, n ≤ k * N → (q - 1) * N + n / k ≤ n →
      ∀ A ⊆ Finset.Icc 1 N, N / q ≤ A.card → ∀ D : Finset ℕ, A ⊆ D → Avoids D n →
      ∀ B ⊆ D \ multiplesInInterval N q, ∀ W : ℕ, (∑ b ∈ B, b) + W = n →
        q ∣ W → n ≤ L * W → False := by
  let T := 2 * k
  let C := L * q * T * (4 * T + 3)
  have hq0 : 0 < q := by omega
  have hC : 0 < C := by unfold C T; positivity
  filter_upwards [outer_density hq hk hC, eventually_ge_atTop (k * q)] with n hd hn
  intro heq N hlo hmargin A hA hcard D hAD hav B hB W hsum hdiv hwidth
  have havoid : Avoids A n := fun X hX =>
    hav X (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hX).trans hAD))
  let H := (multiplesInInterval N q \ D).card
  have hholes : C * (H + 1) ≤ n := by
    have hle : H ≤ (multiplesInInterval N q \ A).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxm, hxD⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxm, fun hxA => hxD (hAD hxA)⟩
    exact (Nat.mul_le_mul_left C (Nat.succ_le_succ hle)).trans
      (hd heq N hlo hmargin A hA havoid hcard)
  have hdef : n - (∑ b ∈ B, b) = W := by omega
  apply forbid_deficit_of_multiples (k := T) hq0 hav hB (hdef.symm ▸ hdiv) _ _ (by omega)
  · rw [hdef]
    apply Nat.le_of_mul_le_mul_left _ hL
    refine le_trans ?_ (hholes.trans hwidth)
    have hcost : 2 * (H + 2 * T) + 3 ≤ (4 * T + 3) * (H + 1) := by
      linarith [Nat.zero_le (T * H)]
    exact (Nat.mul_le_mul_left L (Nat.mul_le_mul_left q (Nat.mul_le_mul_left T hcost))).trans_eq
      (by unfold C; ring)
  · have hN : q ≤ N := Nat.le_of_mul_le_mul_left (hn.trans hlo) hk
    have hP : 1 ≤ N / q := Nat.div_pos hN hq0
    have hreach : N ≤ q * (2 * (N / q)) :=
      (Nat.lt_mul_div_succ N hq0).le.trans (Nat.mul_le_mul_left _ (by omega))
    exact hlo.trans ((Nat.mul_le_mul_left k hreach).trans_eq (by unfold T; ring))

/-- In particular, the completion applies to any set of nonmultiples
in the prefix. -/
theorem outer_forbid {q k L : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (hL : 0 < L) :
    ∀ᶠ n in atTop, q = leastNondivisor n → ∀ N : ℕ, n ≤ k * N → (q - 1) * N + n / k ≤ n →
      ∀ A ⊆ Finset.Icc 1 N, Avoids A n → N / q ≤ A.card → ∀ B ⊆ A, (∀ b ∈ B, ¬ q ∣ b) →
      ∀ W : ℕ, (∑ b ∈ B, b) + W = n → q ∣ W → n ≤ L * W → False := by
  filter_upwards [outer_forbid_prefix hq hk hL] with n hf
  intro heq N hlo hmargin A hA ha hcard B hB hdiv
  apply hf heq N hlo hmargin A hA hcard A Finset.Subset.rfl ha B
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨hB hx, fun h => hdiv x hx ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact dvd_mul_right q i

/-- The least-nondivisor formula for every endpoint separated from zero
and the boundary n / (q - 1) by a fixed positive margin. -/
theorem outer_lower_exact {q k : ℕ} (hq : 2 ≤ q) (hk : 0 < k) :
    ∀ᶠ n in atTop, q = leastNondivisor n → ∀ N : ℕ, n ≤ k * N → (q - 1) * N + n / k ≤ n →
      intervalMaximumSize N n = N / q + q - 2 := by
  filter_upwards [outer_forbid hq hk (by positivity : 0 < 2 * k),
    eventually_ge_atTop (k * (q * q)), eventually_ge_atTop k] with n hf hn hnk
  intro heq N hlo hmargin
  have hN : q * q ≤ N := Nat.le_of_mul_le_mul_left (hn.trans hlo) hk
  have hnd : ¬ q ∣ n := heq.symm ▸ leastNondivisor_not_dvd (hk.trans_le hnk)
  refine le_antisymm (intervalMaximumSize_le ?_) (signed_residue_lower hq hnd hN)
  intro A hA hav
  by_cases hcard : N / q ≤ A.card
  · apply residue_upper heq hA
    intro B hB hsize hmod
    have hBA := hB.trans (Finset.filter_subset _ A)
    have hsum : (∑ b ∈ B, b) ≤ (q - 1) * N := by
      have h := Finset.sum_le_card_nsmul B (fun b => b) N
        (fun _ hb => (Finset.mem_Icc.mp (hA (hBA hb))).2)
      rw [smul_eq_mul] at h
      exact h.trans (Nat.mul_le_mul_right N (by omega))
    have hle : (∑ b ∈ B, b) ≤ n := hsum.trans ((Nat.le_add_right _ _).trans hmargin)
    apply hf heq N hlo hmargin A hA hav hcard B hBA (fun _ hb => (Finset.mem_filter.mp (hB hb)).2)
      (n - (∑ b ∈ B, b)) (Nat.add_sub_of_le hle) ((Nat.modEq_iff_dvd' hle).mp hmod)
    have hP : 1 ≤ n / k := Nat.div_pos hnk hk
    rw [Nat.mul_comm 2 k, Nat.mul_assoc]
    exact (Nat.lt_mul_div_succ n hk).le.trans (Nat.mul_le_mul_left k (by omega))
  · omega

end Erdos361.Reciprocal
