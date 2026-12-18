module

public import Erdos361.Exact.Davis
public import Erdos361.Exact.CriticalShape
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos361.Exact.Critical
import Erdos361.Exact.CriticalLimitMixed
import Erdos361.Exact.CriticalLimitMultiples
import Erdos361.Exact.CriticalProfile
import Erdos361.Exact.OffCritical
import Erdos361.Exact.RigidTwo
import Erdos361.Exact.RigidZero
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Exact values at all reciprocal cutoffs

For each fixed positive integer k one threshold suffices for both
endpoint conventions. In the critical case every integer from 1 through
k divides n. Then the two endpoints share the same optimum.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Any putative larger set eventually meets one of the finite upper
bound criteria. A failure gives a limiting profile on the bad targets. -/
theorem critical_shapes {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, k < leastNondivisor n → ∀ A ⊆ Finset.Icc 1 (n / k), Avoids A n →
      n / k - intervalFloor k n + k - 2 < A.card → CriticalShape k (n / k) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | k < leastNondivisor n ∧ ∃ A ⊆ Finset.Icc 1 (n / k), Avoids A n ∧
    n / k - intervalFloor k n + k - 2 < A.card ∧ ¬ CriticalShape k (n / k) n A}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hgood := hG.mono fun n h => And.intro h.1 (And.intro (hA n h) (hs n h))
  obtain ⟨S, B, P, hP, hm, hS, hgcd, hB, hloss⟩ :=
    critical_profile hk hU hgood (hG.mono fun n h => ⟨hav n h, hbad n h⟩)
  have htwo := zero_rigidity hk hP hS hm
  have hshape : ∀ᶠ n in (U : Filter ℕ), CriticalShape k (n / k) n (A n) := by
    rcases rigid_two hk hP hm hS htwo hgcd with hmul | ⟨hk3, hcop, hmix⟩
    · exact critical_multiples_limit hk hU hgood hB hloss hmul
    · exact critical_mixed_limit hk3 hU hgood hB hloss hcop hmix
  obtain ⟨n, hn, h⟩ := (hG.and hshape).exists
  exact hbad n hn h

/-- Davis's critical branch at the book's strict endpoint and the
catalog's inclusive endpoint, with no hypothesis on the shape. -/
theorem davis_critical {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, k < leastNondivisor n →
      strictMaximumSize k n = n / k - intervalFloor k n + k - 2 ∧
      maximumSize (1 / (k : ℚ)) n = n / k - intervalFloor k n + k - 2 := by
  filter_upwards [critical_shapes hk,
    eventually_ge_atTop (max (k * k * k + 1) (2 * k * (k + 1)))] with n hs hn
  intro hq
  simpa only [davisValue, ite_eq_right (by omega : k ≠ 1), ite_eq_right (Nat.not_le_of_gt hq)]
    using davis_critical_of_shapes hk hn hq (hs hq)

/-- Davis's Theorem 1 for every fixed positive k. The strict cutoff
uses (n-1)/k and the inclusive cutoff uses n/k, both rounded down. -/
theorem davis_exact (k : ℕ) (hk : 0 < k) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      strictMaximumSize k n = davisValue k n ((n - 1) / k) ∧
      maximumSize (1 / (k : ℚ)) n = davisValue k n (n / k) := by
  by_cases hk1 : k = 1
  · subst k
    exact ⟨1, Nat.one_pos, fun n hn => by simpa [davisValue] using one_cutoff hn⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨N, hN, hoff⟩ := davis_off_critical k hk2
  obtain ⟨M, hcrit⟩ := eventually_atTop.1 (davis_critical hk2)
  refine ⟨max N M, hN.trans_le (le_max_left ..), ?_⟩
  intro n hn
  rcases le_or_gt (leastNondivisor n) k with hq | hq
  · exact hoff n (le_of_max_le_left hn) hq
  · simpa only [davisValue, ite_eq_right hk1, ite_eq_right (Nat.not_le_of_gt hq)]
      using hcrit n (le_of_max_le_right hn) hq

/-- The inclusive result stated with the real argument used in the catalog. -/
theorem maximumSizeReal_reciprocal_exact (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, maximumSizeReal (1 / (k : ℝ)) n = davisValue k n (n / k) := by
  obtain ⟨N, _, hN⟩ := davis_exact k hk
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← (hN n hn).2, maximumSize_eq_intervalMaximumSize]
  unfold maximumSizeReal
  rw [div_mul_eq_mul_div, one_mul, Nat.floor_div_eq_div]
  rfl

end Erdos361.Reciprocal
