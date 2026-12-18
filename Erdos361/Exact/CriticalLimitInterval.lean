module

public import Erdos361.Exact.CriticalShape
public import Erdos361.Exact.IntervalLower
public import Erdos361.UpperBound.Shared.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# From a vanishing low prefix to the reciprocal interval count

Through n/(k+1), each member of A either belongs to the discarded part
of the core or occurs in the monoid prefix. A competing set has at
least as many such low members as holes in the high interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem critical_interval_holes {n k : ℕ} {A B : Finset ℕ} {S : AddSubmonoid ℕ}
    (hk : 2 ≤ k) (hA : A ⊆ Finset.Icc 1 (n / k))
    (hsize : n / k - intervalFloor k n + k - 2 < A.card)
    (hBA : B ⊆ A) (hS : ∀ x ∈ B, x ∈ S) :
    n / k - n / (k + 1) - (A ∩ Finset.Ioc (n / (k + 1)) (n / k)).card ≤
      A.card - B.card + semigroupPrefixCard S (n / (k + 1)) := by
  classical
  have hsub : B ⊆ (Finset.Icc 1 (n / (k + 1))).filter (· ∈ S) ∪
      (A ∩ Finset.Ioc (n / (k + 1)) (n / k)) := by
    intro x hx
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (hA (hBA hx))
    by_cases h : x ≤ n / (k + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hl, h⟩, hS x hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨hBA hx, Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge h, hr⟩⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hD : intervalFloor k n ≤ n / (k + 1) := Nat.div_le_div_right (Nat.sub_le _ _)
  unfold semigroupPrefixCard
  omega

/-- If the monoid profile vanishes through 1/(k+1), the room inequality
for the interval alternative holds eventually along the ultrafilter. -/
theorem critical_interval_limit {U : Ultrafilter ℕ} {k : ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {A B : ℕ → Finset ℕ} (hk : 2 ≤ k) (hP : StandingProfile U S P a)
    (hgood : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ A n ⊆ Finset.Icc 1 (n / k) ∧
      n / k - intervalFloor k n + k - 2 < (A n).card)
    (hB : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hlow : P (1 / ((k : ℝ) + 1)) = 0) :
    ∀ᶠ n in (U : Filter ℕ), CriticalShape k (n / k) n (A n) := by
  have hprefix : Tendsto (fun n => (semigroupPrefixCard (S n) (n / (k + 1)) : ℝ) / n)
      U (𝓝 0) := by
    have h := hP.tendsto (1 / ((k : ℝ) + 1))
    rw [hlow] at h
    simpa only [prefixDensity, div_mul_eq_mul_div, one_mul, ← Nat.cast_add_one,
      Nat.floor_div_eq_div] using h
  -- Multiply the room requirement by k(k+1). Its cost is linear in the hole count.
  let L := k * (k + 1) * ((k + 1) * (k * k) + k)
  let D := k * (k + 1) * ((k + 1) * (k * (k * k + 2)) + k * (k + 1) / 2)
  have hcost : Tendsto (fun n => ((L : ℝ) * ((A n).card - ((B n).card : ℝ) +
      semigroupPrefixCard (S n) (n / (k + 1))) + D) / n) U (𝓝 0) := by
    have hD := (tendsto_const_div_atTop_nhds_zero_nat (D : ℝ)).mono_left hP.le_atTop
    simpa only [add_div, mul_div_assoc, zero_add, mul_zero] using
      (((hloss.add hprefix).const_mul (L : ℝ)).add hD)
  filter_upwards [hgood, hB, hcost.eventually (gt_mem_nhds zero_lt_one),
    hP.le_atTop (eventually_gt_atTop 0)] with n hg hb hc hnpos
  have hn : k * (n / k) = n :=
    Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor (by omega) hg.1)
  let H := n / k - n / (k + 1) - (A n ∩ Finset.Ioc (n / (k + 1)) (n / k)).card
  have hH : H ≤ _ := critical_interval_holes hk hg.2.1 hg.2.2 hb.1 hb.2
  have hbudget : L * H + D ≤ n := by
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left L hH) D)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have h := ((div_lt_iff₀ hnR).mp hc).le
    rw [one_mul] at h
    rw [← Nat.cast_sub (Finset.card_le_card hb.1)] at h
    exact_mod_cast h
  apply CriticalShape.interval
  let W := k * (k * (H + k) + 2)
  have hwidth : (k + 1) * ((k + 1) * W + k * H + k * (k + 1) / 2) ≤ n / k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    unfold L D at hbudget
    unfold W
    linarith only [hbudget, hn]
  change n / (k + 1) + (k + 1) * W + k * H + k * (k + 1) / 2 ≤ n / k
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  linarith only [hwidth, Nat.mul_div_le n (k + 1), hn]

end Erdos361.Reciprocal
