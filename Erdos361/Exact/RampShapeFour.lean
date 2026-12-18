module

public import Erdos361.Exact.CriticalMultiples
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.CriticalLimitBound
import Erdos361.Exact.RigidLev
import Mathlib.Tactic.Linarith

/-!
# Excluding the progression modulo four

At the upper endpoint of the ramp nearly all multiples of four
cannot belong to a submonoid omitting a target divisible by twelve.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem ramp_forbid_four {S : AddSubmonoid ℕ} {n : ℕ} {C : Finset ℕ}
    (hn : 1000 ≤ n) (hdiv : 12 ∣ n) (hmiss : n ∉ S)
    (hC : ∀ x ∈ C, x ∈ S) (hcard : n ≤ 13 * C.card)
    (hsmall : 1000 * (C \ multiplesInInterval (n / 3) 4).card ≤ n) : False := by
  have havoid : Avoids C n := by
    intro B hB heq
    apply hmiss
    rw [← heq]
    exact S.sum_mem fun x hx => hC x (Finset.mem_powerset.mp hB hx)
  have hsum := Finset.card_sdiff_add_card (multiplesInInterval (n / 3) 4) C
  rw [Finset.union_comm, ← Finset.card_sdiff_add_card,
    multiplesInInterval_card _ (by decide : 0 < 4)] at hsum
  apply forbid_deficit_of_multiples (q := 4) (k := 4) (N := n / 3) (B := ∅)
    (by decide) havoid (Finset.empty_subset _)
  · simp only [Finset.sum_empty, Nat.sub_zero]
    omega
  · rw [Finset.sum_empty]
    omega
  · omega
  · simp

/-- At the critical density a positive proportion of the monoid
prefix lies outside the multiples of four. Its gcd equals one. -/
theorem ramp_four {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P 0) (hdiv : ∀ᶠ n in (U : Filter ℕ), 12 ∣ n)
    (hm : 1 / 12 ≤ P (1 / 3)) :
    (∀ᶠ n in (U : Filter ℕ), ((Finset.Icc 1 (n / 3)).filter (· ∈ S n)).gcd id = 1) ∧
    ¬ Tendsto (fun n => ((((Finset.Icc 1 (n / 3)).filter (· ∈ S n)) \
      multiplesInInterval (n / 3) 4).card : ℝ) / n) U (𝓝 0) := by
  let C (n : ℕ) := (Finset.Icc 1 (n / 3)).filter (· ∈ S n)
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P (1 / 3))) := by
    have hflo (n : ℕ) : ⌊1 / (3 : ℝ) * n⌋₊ = n / 3 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
    simpa only [prefixDensity, hflo, C, semigroupPrefixCard] using hP.tendsto (1 / 3)
  have hlarge : ∀ᶠ n in (U : Filter ℕ),
      n < 1000 * (C n \ multiplesInInterval (n / 3) 4).card := by
    filter_upwards [hdiv, hP.omits, hP.le_atTop (eventually_ge_atTop 1000),
      hlim.eventually (lt_mem_nhds (by linarith : 1 / 13 < P (1 / 3)))] with n hd hmiss hn hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hn'] at hc
    exact lt_of_not_ge (ramp_forbid_four hn hd hmiss
      (fun x (hx : x ∈ C n) => (Finset.mem_filter.mp hx).2)
      (by exact_mod_cast (show (n : ℝ) ≤ 13 * (C n).card by linarith)))
  constructor
  · apply (rigid_lev (S := S) hP.le_atTop (by decide : 2 ≤ 3) (by norm_num; exact hm)
      hlim _).2.1
    filter_upwards [hdiv, hP.omits, hlarge] with n hd hmiss hn
    refine ⟨?_, hmiss, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
    · intro j hj hj3
      have h : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl <;> omega
    · intro hg
      have hsub : C n ⊆ multiplesInInterval (n / 3) 4 := by
        intro x hx
        have hx4 : 3 + 1 ∣ x := hg ▸ Finset.gcd_dvd (f := id) hx
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_image.mpr ⟨x / 4, Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hl hx4) (by decide), Nat.div_le_div_right hu⟩,
          Nat.mul_div_cancel' hx4⟩
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub] at hn
  · intro h
    obtain ⟨n, hn, hle⟩ := (hlarge.and
      (eventual_linear_bound (by decide : 0 < 1) hP.le_atTop h 1000 0)).exists
    exact hn.not_ge (by simpa using hle)

end Erdos361.Reciprocal
