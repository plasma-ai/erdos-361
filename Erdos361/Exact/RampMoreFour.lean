module

public import Erdos361.Exact.CriticalMultiples
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.CriticalLimitBound
import Erdos361.Exact.RigidLev
import Mathlib.Tactic.Linarith

/-!
# Excluding the multiples of four beyond one third

The density above one third supplies a nonmultiple of four. Subtract
zero, one or two copies to leave a multiple of four at least n/4.
A dense progression through one third completes this deficit.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem ramp_four_subset {N : ℕ} {C : Finset ℕ} (hC : C ⊆ Finset.Icc 1 N)
    (hdiv : ∀ x ∈ C, 4 ∣ x) : C ⊆ multiplesInInterval N 4 := by
  intro x hx
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hC hx)
  have hx4 := hdiv x hx
  exact Finset.mem_image.mpr ⟨x / 4, Finset.mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hl hx4) (by decide), Nat.div_le_div_right hu⟩,
    Nat.mul_div_cancel' hx4⟩

private theorem ramp_more_forbid_four {S : AddSubmonoid ℕ} {n N : ℕ} {C : Finset ℕ}
    (hn : 100000 ≤ n) (hdiv : 6 ∣ n) (hmiss : n ∉ S)
    (hN : 8 * N ≤ 3 * n) (hbig : N < 4 * semigroupPrefixCard S N)
    (hC : ∀ x ∈ C, x ∈ S) (hcard : n ≤ 13 * C.card)
    (hsmall : 1000 * (C \ multiplesInInterval (n / 3) 4).card ≤ n) : False := by
  obtain ⟨z, hz, hzN, hz4⟩ : ∃ z ∈ S, z ≤ N ∧ ¬ 4 ∣ z := by
    by_contra! h
    let D := (Finset.Icc 1 N).filter (· ∈ S)
    have hsub : D ⊆ multiplesInInterval N 4 := by
      apply ramp_four_subset (Finset.filter_subset _ _)
      intro x hx
      obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hx
      exact h x hs (Finset.mem_Icc.mp hi).2
    have hle := Finset.card_le_card hsub
    rw [multiplesInInterval_card _ (by decide : 0 < 4)] at hle
    change N < 4 * D.card at hbig
    omega
  obtain ⟨t, ht, htN, ht4⟩ : ∃ t ∈ S, 4 * t ≤ 3 * n ∧ 4 ∣ n - t := by
    by_cases h4 : 4 ∣ n
    · exact ⟨0, S.zero_mem, by omega, by omega⟩
    by_cases h2 : z % 4 = 2
    · exact ⟨z, hz, by omega, by omega⟩
    exact ⟨z + z, S.add_mem hz hz, by omega, by omega⟩
  have havoid : Avoids C (n - t) := by
    intro B hB heq
    apply hmiss
    have hmem : n - t ∈ S := heq ▸ S.sum_mem fun x hx => hC x (Finset.mem_powerset.mp hB hx)
    simpa only [Nat.sub_add_cancel (show t ≤ n by omega)] using S.add_mem hmem ht
  have hsum := Finset.card_sdiff_add_card (multiplesInInterval (n / 3) 4) C
  rw [Finset.union_comm, ← Finset.card_sdiff_add_card,
    multiplesInInterval_card _ (by decide : 0 < 4)] at hsum
  apply forbid_deficit_of_multiples (q := 4) (k := 4) (N := n / 3) (B := ∅)
    (by decide) havoid (Finset.empty_subset _)
  · simpa
  · rw [Finset.sum_empty]
    omega
  · omega
  · simp

/-- A quarter-density excess beyond one third excludes the pure
progression at one third and forces gcd one there. -/
theorem ramp_more_four {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {c : ℝ} (hP : StandingProfile U S P 0) (hdiv : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n)
    (hm : 1 / 12 ≤ P (1 / 3)) (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8) (hm' : c / 4 < P c) :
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
    filter_upwards [hdiv, hP.omits, hP.le_atTop (eventually_ge_atTop 100000),
      hlim.eventually (lt_mem_nhds (by linarith : 1 / 13 < P (1 / 3))),
      (hP.tendsto c).eventually (lt_mem_nhds hm')] with n hd hmiss hn hcard hbig
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hn'] at hcard
    rw [prefixDensity, lt_div_iff₀ hn'] at hbig
    have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ c) hn'.le)
    have hN : 8 * ⌊c * n⌋₊ ≤ 3 * n := by
      exact_mod_cast (show 8 * (⌊c * n⌋₊ : ℝ) ≤ 3 * n by
        linarith [mul_le_mul_of_nonneg_right hc' hn'.le])
    have hlarge : ⌊c * n⌋₊ < 4 * semigroupPrefixCard (S n) ⌊c * n⌋₊ := by
      exact_mod_cast (show (⌊c * n⌋₊ : ℝ) < 4 * semigroupPrefixCard (S n) ⌊c * n⌋₊ by linarith)
    exact lt_of_not_ge (ramp_more_forbid_four hn hd hmiss hN hlarge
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
        apply ramp_four_subset (Finset.filter_subset _ _)
        intro x hx
        change 3 + 1 ∣ x
        exact hg ▸ Finset.gcd_dvd (f := id) hx
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub] at hn
  · intro h
    obtain ⟨n, hn, hle⟩ := (hlarge.and
      (eventual_linear_bound (by decide : 0 < 1) hP.le_atTop h 1000 0)).exists
    exact hn.not_ge (by simpa using hle)

end Erdos361.Reciprocal
