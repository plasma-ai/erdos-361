module

public import Erdos361.GcdTableAssembly
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limiting profile

Any two gcd tables can be compared at a common representative beyond both
cutoffs. The tables at tolerances tending to zero are therefore uniformly
Cauchy, and the same comparison gives uniqueness of their limiting profile.
-/

open Filter
open scoped Topology

@[expose] public section

namespace Erdos361

/-- Both gcd classes of `n` have a common representative beyond the cutoffs. -/
private theorem exists_ge_with_same_gcd (n N M Q R : ℕ) (hQ : 0 < Q) (hR : 0 < R) :
    ∃ m : ℕ, N ≤ m ∧ M ≤ m ∧ m.gcd Q = n.gcd Q ∧ m.gcd R = n.gcd R := by
  let m := n + Q * R * (N + M)
  have hm : N + M ≤ m :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ hR)).trans (Nat.le_add_left ..)
  refine ⟨m, by omega, by omega, ?_, ?_⟩
  · dsimp only [m]
    rw [Nat.mul_assoc, Nat.gcd_add_mul_left_left]
  · dsimp only [m]
    rw [Nat.mul_comm Q R, Nat.mul_assoc, Nat.gcd_add_mul_left_left]

/-- Rational gcd tables give a unique profile for the normalized maximum. -/
theorem limiting_profile_proved (c : ℝ) (hc : 0 < c) :
    ∃! profile : ℕ → ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 0 < Q ∧ ∃ table : ℕ → ℚ, ∀ n : ℕ,
        |profile n - table (n.gcd Q)| ≤ ε) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |(maximumSizeReal c n : ℝ) / n - profile n| ≤ ε := by
  let f (n : ℕ) : ℝ := (maximumSizeReal c n : ℝ) / n
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Q N hQ _ table htable using
    fun k : ℕ => real_gcd_table_approximation_proved c (δ k) hc (hδpos k)
  let g (k n : ℕ) : ℝ := table k (n.gcd (Q k))
  have happrox (k n : ℕ) (hn : N k ≤ n) : |f n - g k n| ≤ δ k := htable k n hn
  have hcompare (j k n : ℕ) : |g j n - g k n| ≤ δ j + δ k := by
    obtain ⟨m, hmj, hmk, hgj, hgk⟩ :=
      exists_ge_with_same_gcd n (N j) (N k) (Q j) (Q k) (hQ j) (hQ k)
    have hj : g j m = g j n := by simp only [g, hgj]
    have hk : g k m = g k n := by simp only [g, hgk]
    rw [← hj, ← hk]
    exact (abs_sub_le _ (f m) _).trans
      (add_le_add (by rw [abs_sub_comm]; exact happrox j m hmj) (happrox k m hmk))
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, δ k < ε / 2 :=
    eventually_atTop.mp (hδ.eventually_lt_const (half_pos hε))
  have hcauchy (n : ℕ) : CauchySeq (fun k => g k n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := hsmall ε hε
    refine ⟨K, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact (hcompare j k n).trans_lt (by linarith only [hK j hj, hK k hk])
  choose profile hprofile using fun n : ℕ => cauchySeq_tendsto_of_complete (hcauchy n)
  have hprofile_table (k n : ℕ) : |profile n - g k n| ≤ δ k := by
    have hbound : dist (profile n) (g k n) ≤ δ k := by
      refine le_of_tendsto_of_tendsto' ((hprofile n).dist tendsto_const_nhds)
        (show Tendsto (fun j => δ j + δ k) atTop (𝓝 (δ k)) by
          simpa only [zero_add] using hδ.add_const (δ k)) fun j => ?_
      simpa only [Real.dist_eq] using hcompare j k n
    simpa only [Real.dist_eq] using hbound
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ N' : ℕ, ∀ n ≥ N', |f n - profile n| ≤ ε := by
    obtain ⟨k, hk⟩ := hsmall ε hε
    refine ⟨N k, fun n hn => (abs_sub_le _ (g k n) _).trans ?_⟩
    have hp := hprofile_table k n
    rw [abs_sub_comm] at hp
    linarith only [happrox k n hn, hp, hk k le_rfl]
  refine ⟨profile, ⟨?_, htail⟩, ?_⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := hsmall ε hε
    exact ⟨Q k, hQ k, table k, fun n =>
      (hprofile_table k n).trans (by linarith only [hk k le_rfl, hε])⟩
  · rintro other ⟨hother_table, hother_tail⟩
    funext n
    by_contra hne
    have hpos : 0 < |other n - profile n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε := |other n - profile n| / 7
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨k, hk⟩ := hsmall ε hε
    obtain ⟨R, hR, b, hb⟩ := hother_table ε hε
    obtain ⟨M, hM⟩ := hother_tail ε hε
    obtain ⟨L, hL⟩ := htail ε hε
    obtain ⟨m, hmL, hmM, hgcd, hbgcd⟩ :=
      exists_ge_with_same_gcd n L M (Q k) R (hQ k) hR
    let a : ℝ := b (n.gcd R)
    have hmn : g k m = g k n := by simp only [g, hgcd]
    have hbn : |other n - a| ≤ ε := hb n
    have hbm : |other m - a| ≤ ε := by simpa only [hbgcd] using hb m
    have hgm : |profile m - g k n| ≤ δ k := by simpa only [hmn] using hprofile_table k m
    have hleft : |other n - other m| ≤ 2 * ε := (abs_sub_le _ a _).trans (by
      rw [abs_sub_comm a (other m)]
      exact (add_le_add hbn hbm).trans_eq (two_mul ε).symm)
    have hmid : |other m - profile m| ≤ 2 * ε := (abs_sub_le _ (f m) _).trans (by
      rw [abs_sub_comm (other m) (f m)]
      exact (add_le_add (hM m hmM) (hL m hmL)).trans_eq (two_mul ε).symm)
    have hright : |profile m - profile n| ≤ 2 * ε := (abs_sub_le _ (g k n) _).trans (by
      rw [abs_sub_comm (g k n) (profile n)]
      linarith only [hgm, hprofile_table k n, hk k le_rfl, hε])
    have hdiff : |other n - profile n| ≤ 6 * ε := calc
      _ ≤ |other n - other m| + |other m - profile n| := abs_sub_le _ _ _
      _ ≤ |other n - other m| + (|other m - profile m| + |profile m - profile n|) :=
        add_le_add_right (abs_sub_le (other m) (profile m) (profile n)) _
      _ ≤ 6 * ε := by linarith only [hleft, hmid, hright]
    dsimp [ε] at hdiff
    linarith only [hdiff, hpos]

end Erdos361
