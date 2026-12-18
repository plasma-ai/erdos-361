module

public import Erdos361.Exact.CriticalShape
public import Erdos361.Exact.IntervalLower
public import Erdos361.Exact.CriticalLimitBound
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# From the mixed limiting shape to finite hole bounds

At the inclusive endpoint the two progressions together have at most
as many terms as a counterexample. Each missing term can therefore be
charged either to a discarded member or to a point outside the model.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- Removing the greatest term of a progression shortens its range by
at least the common difference. -/
private theorem progression_length {Q : Finset ℕ} {d n u M : ℕ}
    (hu : u ≤ M) (hQ : ∀ x ∈ Q, u < x ∧ x + d ≤ M ∧ d ∣ x + n) :
    d * Q.card + u ≤ M := by
  induction Q using Finset.induction_on_max generalizing M with
  | empty => simpa using hu
  | insert a Q hmax ih =>
    obtain ⟨ha, hM, hdiv⟩ := hQ a (Finset.mem_insert_self a Q)
    have hstep (x : ℕ) (hx : x ∈ Q) : u < x ∧ x + d ≤ a ∧ d ∣ x + n := by
      obtain ⟨hl, _, hd⟩ := hQ x (Finset.mem_insert_of_mem hx)
      have h := Nat.dvd_sub hdiv hd
      rw [Nat.add_sub_add_right] at h
      have hxa := hmax x hx
      have := Nat.le_of_dvd (show 0 < a - x by omega) h
      exact ⟨hl, by omega, hd⟩
    have hnot : a ∉ Q := fun h => (Nat.lt_irrefl a) (hmax a h)
    rw [Finset.card_insert_of_notMem hnot, Nat.mul_succ]
    have := ih ha.le hstep
    omega

private theorem mixed_model_card {k N n : ℕ} (hk : 3 ≤ k) (hn : n = k * N) :
    (multiplesInInterval N (k + 2) ∪
      ((Finset.Ioc (n / (k + 1)) N).filter fun x => (k + 2) ∣ x + n)).card ≤
      N - n / (k + 1) + 1 := by
  let u := n / (k + 1)
  let Q := (Finset.Ioc u N).filter fun x => (k + 2) ∣ x + n
  have hu : (k + 1) * u ≤ n := Nat.mul_div_le _ _
  have huN : u ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
    rw [Nat.succ_mul] at hu
    exact (Nat.le_add_right _ _).trans (hu.trans_eq hn)
  have hQ : (k + 2) * Q.card + u ≤ N + (k + 2) := by
    apply progression_length (n := n) (by omega)
    intro x hx
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hmem
    exact ⟨hl, by omega, hd⟩
  apply (Finset.card_union_le _ _).trans
  rw [multiplesInInterval_card N (show 0 < k + 2 by omega)]
  change N / (k + 2) + Q.card ≤ N - u + 1
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k + 2)
  have hsub := congrArg ((k + 2) * ·) (Nat.sub_add_cancel huN)
  linarith only [Nat.mul_div_le N (k + 2), hQ, hsub, hu, hn]

/-- A core with negligible mass outside the mixed model supplies enough
multiples and enough nearby terms of residue −n for the finite count. -/
theorem critical_mixed_limit {U : Ultrafilter ℕ} {k : ℕ} {S : ℕ → AddSubmonoid ℕ}
    {A B : ℕ → Finset ℕ} (hk : 3 ≤ k) (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧
      A n ⊆ Finset.Icc 1 (n / k) ∧ n / k - intervalFloor k n + k - 2 < (A n).card)
    (hB : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hcop : ∀ᶠ n in (U : Filter ℕ), Nat.Coprime n (k + 2))
    (hout : Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
      (multiplesInInterval (n / k) (k + 2) ∪
        ((Finset.Ioc (n / (k + 1)) (n / k)).filter fun x => (k + 2) ∣ x + n))).card : ℝ) / n)
      U (𝓝 0)) :
    ∀ᶠ n in (U : Filter ℕ), CriticalShape k (n / k) n (A n) := by
  let C (n : ℕ) := (Finset.Icc 1 (n / k)).filter (· ∈ S n)
  let P (n : ℕ) := multiplesInInterval (n / k) (k + 2)
  let Q (n : ℕ) := (Finset.Ioc (n / (k + 1)) (n / k)).filter fun x => (k + 2) ∣ x + n
  let D (n : ℕ) := P n ∪ Q n
  have hk0 : 0 < k := by omega
  have hcard : ∀ᶠ n in (U : Filter ℕ), (D n).card ≤ (A n).card := by
    filter_upwards [hgood] with n hg
    obtain ⟨hq, _, hsize⟩ := hg
    have hn := (Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor hk0 hq)).symm
    have hfloor : intervalFloor k n ≤ n / (k + 1) := Nat.div_le_div_right (Nat.sub_le _ _)
    exact (mixed_model_card hk hn).trans (by omega)
  have hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n := by
    filter_upwards [hgood, hB] with n hg hb
    exact ⟨hb.1, fun x hx => Finset.mem_filter.mpr ⟨hg.2.1 (hb.1 hx), hb.2 x hx⟩⟩
  have hh := model_holes_limit hcard hsub hloss hout
  let c := 4 * (k + 1) * (k + 2)
  let d := 8 * (k + 1) * (k + 1) * (k + 2)
  have h1 := eventual_linear_bound hk0 hU hh (c * (2 * k) * 2) (c * (2 * k * (2 * (4 * k) + 3)))
  have h2 := eventual_linear_bound hk0 hU hh d (d * (k + 2))
  filter_upwards [hcop, h1, h2, hU (eventually_ge_atTop ((k + 1) * (k + 2) * k))]
    with n hc hmul hnear hN
  refine CriticalShape.mixed hk hc ((Nat.le_div_iff_mul_le hk0).mpr hN) ?_ ?_
  · have hle : (P n \ A n).card ≤ (D n \ A n).card :=
      Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _))
    change c * (2 * k * (2 * ((P n \ A n).card + 4 * k) + 3)) ≤ n / k
    linarith only [hmul, Nat.mul_le_mul_left (c * (2 * k) * 2) hle]
  · have hle : (Q n \ A n).card ≤ (D n \ A n).card :=
      Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.subset_union_right (Finset.Subset.refl _))
    change d * ((Q n \ A n).card + k + 2) ≤ n / k
    linarith only [hnear, Nat.mul_le_mul_left d hle]

end Erdos361.Reciprocal
