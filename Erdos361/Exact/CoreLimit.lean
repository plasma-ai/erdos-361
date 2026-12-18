module

public import Erdos361.Exact.MonoidCore
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # A single family of monoid cores with vanishing relative loss -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Choose a largest subset contained in a monoid that omits each positive
target. This choice works simultaneously for all error tolerances. -/
theorem monoid_core_limit {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Finset.Icc 1 (M n) ∧ Avoids (A n) n) :
    ∃ (S : ℕ → AddSubmonoid ℕ) (B : ℕ → Finset ℕ),
      (∀ᶠ n in (U : Filter ℕ), n ∉ S n ∧ B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n) ∧
      Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0) := by
  classical
  let cores (n : ℕ) := (A n).powerset.filter fun B =>
    ∃ S : AddSubmonoid ℕ, (0 < n → n ∉ S) ∧ ∀ x ∈ B, x ∈ S
  have hne (n : ℕ) : (cores n).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      ⊥, ?_, by simp⟩⟩
    intro hn
    simpa using hn.ne'
  choose B hB hmax using fun n => (cores n).exists_max_image Finset.card (hne n)
  have hBA (n : ℕ) : B n ⊆ A n :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp (hB n)).1
  choose S hmiss hmem using fun n => (Finset.mem_filter.mp (hB n)).2
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hU (eventually_gt_atTop 0)
  refine ⟨S, B, hpos.mono (fun n hn => ⟨hmiss n hn, hBA n, hmem n⟩), ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    apply Eventually.of_forall
    intro n
    have hcard : ((B n).card : ℝ) ≤ (A n).card := by exact_mod_cast Finset.card_le_card (hBA n)
    exact hε.trans_le (div_nonneg (sub_nonneg.mpr hcard) (Nat.cast_nonneg n))
  · intro ε hε
    obtain ⟨N, hcore⟩ := exists_monoid_core (ε / 2) (by linarith)
    filter_upwards [hgood, hpos, hU (eventually_ge_atTop N)] with n hg hn hN
    obtain ⟨T, C, hT, hCA, hCT, hloss⟩ := hcore n hN (M n) hg.1 (A n) hg.2.1 hg.2.2
    have hC : C ∈ cores n :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCA, T, fun _ => hT, hCT⟩
    have hcard : (C.card : ℝ) ≤ (B n).card := by exact_mod_cast hmax n C hC
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_lt_iff₀ hn').mpr
    linarith [mul_pos hε hn']

end Erdos361.Reciprocal
