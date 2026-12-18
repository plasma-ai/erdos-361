module

public import Erdos361.Exact.CriticalLimitBound
public import Erdos361.Exact.CriticalShape
public import Erdos361.Exact.IntervalLower
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Passing from the limiting multiples shape to the finite bound

A set larger than the proposed answer has at least as many elements
as the progression. Its missing multiples are therefore bounded by
the core loss plus the monoid terms outside the progression.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem multiples_card_le {k n : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (hq : k < leastNondivisor n) (hA : n / k - intervalFloor k n + k - 2 < A.card) :
    (multiplesInInterval (n / k) (k + 1)).card ≤ A.card := by
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hn := Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor (by omega : 0 < k) hq)
  have hfloor : (k + 1) * intervalFloor k n ≤ n :=
    (Nat.mul_div_le _ _).trans (Nat.sub_le n _)
  have hsum : n / k / (k + 1) + intervalFloor k n ≤ n / k := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Nat.mul_add, Nat.succ_mul k (n / k), hn]
    exact (Nat.add_le_add (Nat.mul_div_le _ _) hfloor).trans_eq (Nat.add_comm _ _)
  rw [multiplesInInterval_card _ hpos]
  omega

/-- If the monoid contains only o(n) nonmultiples in the relevant interval,
the original set satisfies the finite multiples alternative eventually. -/
theorem critical_multiples_limit {U : Ultrafilter ℕ} {k : ℕ} {S : ℕ → AddSubmonoid ℕ}
    {A B : ℕ → Finset ℕ} (hk : 2 ≤ k) (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧
      A n ⊆ Finset.Icc 1 (n / k) ∧ n / k - intervalFloor k n + k - 2 < (A n).card)
    (hB : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hout : Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
      multiplesInInterval (n / k) (k + 1)).card : ℝ) / n) U (𝓝 0)) :
    ∀ᶠ n in (U : Filter ℕ), CriticalShape k (n / k) n (A n) := by
  let C (n : ℕ) := (Finset.Icc 1 (n / k)).filter (· ∈ S n)
  let P (n : ℕ) := multiplesInInterval (n / k) (k + 1)
  have hcard : ∀ᶠ n in (U : Filter ℕ), (P n).card ≤ (A n).card :=
    hgood.mono fun _ hg => multiples_card_le hk hg.1 hg.2.2
  have hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n := by
    filter_upwards [hgood, hB] with n hg hb
    exact ⟨hb.1, fun x hx => Finset.mem_filter.mpr ⟨hg.2.1 (hb.1 hx), hb.2 x hx⟩⟩
  have hholes := model_holes_limit hcard hsub hloss hout
  have hD : 0 < k * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
  filter_upwards [eventual_linear_bound hD hU hholes (100 * k) (100 * k * k)] with n hn
  rw [← Nat.div_div_eq_div_mul] at hn
  exact CriticalShape.multiples ((Nat.le_add_left _ _).trans hn) ((Nat.le_add_right _ _).trans hn)

/-- A prefix with gcd k + 1 has no elements outside the multiples model. -/
theorem critical_gcd_limit {U : Ultrafilter ℕ} {k : ℕ} {S : ℕ → AddSubmonoid ℕ}
    {A B : ℕ → Finset ℕ} (hk : 2 ≤ k) (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧
      A n ⊆ Finset.Icc 1 (n / k) ∧ n / k - intervalFloor k n + k - 2 < (A n).card)
    (hB : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hgcd : ∀ᶠ n in (U : Filter ℕ), ((Finset.Icc 1 (n / k)).filter (· ∈ S n)).gcd id = k + 1) :
    ∀ᶠ n in (U : Filter ℕ), CriticalShape k (n / k) n (A n) := by
  apply critical_multiples_limit hk hU hgood hB hloss
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [hgcd] with n hg
  have hsub : ((Finset.Icc 1 (n / k)).filter (· ∈ S n)) ⊆
      multiplesInInterval (n / k) (k + 1) := by
    intro x hx
    have hdiv : k + 1 ∣ x := hg ▸ Finset.gcd_dvd (f := id) hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_image.mpr ⟨x / (k + 1), Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hx1 hdiv) (Nat.succ_pos k), Nat.div_le_div_right hxN⟩,
      Nat.mul_div_cancel' hdiv⟩
  simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]

end Erdos361.Reciprocal
