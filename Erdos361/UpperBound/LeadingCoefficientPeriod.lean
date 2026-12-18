module

public import Erdos361.UpperBound.FullStatementBridge
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.SplitIfs

/-! # The least gcd period of the leading coefficient -/

@[expose] public section

namespace Erdos361

/-- The positive indices whose nondivisible scores exceed the all-divisible base. -/
noncomputable def activeConstructionIndices (s : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (constructionCutoff s)).filter
    (fun d => lowCutoffCandidate s 0 < constructionScore s 1 d)

/-- The least gcd period is the lcm of the active indices at the reflected cutoff.
The coefficient is constant for cutoffs at least one. -/
noncomputable def leadingCoefficientPeriod (c : ℝ) : ℕ :=
  if c < 1 then (activeConstructionIndices (min c (1 - c))).lcm id else 1

theorem leadingCoefficientPeriod_pos (c : ℝ) : 0 < leadingCoefficientPeriod c := by
  unfold leadingCoefficientPeriod
  split_ifs
  · apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr fun d hd =>
      Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  · exact Nat.one_pos

private theorem constructionScore_zero_le (s : ℝ) (n d : ℕ) :
    constructionScore s 0 d ≤ constructionScore s n d := by
  by_cases hd : d = 0
  · simp [constructionScore, hd]
  · simp only [constructionScore, hd, ite_false, dvd_zero, ite_true]
    split_ifs <;> first | exact le_rfl | exact le_max_left _ _

private theorem constructionScore_eq_zero_of_dvd {s : ℝ} {n d : ℕ} (hd : d ∣ n) :
    constructionScore s n d = constructionScore s 0 d := by
  simp only [constructionScore, hd, dvd_zero, ite_true]

private theorem constructionScore_eq_one_of_not_dvd {s : ℝ} {n d : ℕ} (hd : ¬ d ∣ n) :
    constructionScore s n d = constructionScore s 1 d := by
  have h₁ : ¬ d ∣ 1 := by
    intro h
    obtain rfl := Nat.dvd_one.mp h
    exact hd (one_dvd n)
  simp only [constructionScore, hd, h₁, ite_false]

private theorem lowCutoffCandidate_zero_le (s : ℝ) (n : ℕ) :
    lowCutoffCandidate s 0 ≤ lowCutoffCandidate s n := by
  unfold lowCutoffCandidate
  apply Finset.sup'_le
  intro d hd
  exact (constructionScore_zero_le s n d).trans (Finset.le_sup' _ hd)

private theorem lowCutoffCandidate_le_of_dvd_iff {s : ℝ} {m n : ℕ}
    (htest : ∀ d ∈ activeConstructionIndices s, d ∣ m ↔ d ∣ n) :
    lowCutoffCandidate s m ≤ lowCutoffCandidate s n := by
  classical
  refine Finset.sup'_le _ _ fun d hd => ?_
  have hbase : constructionScore s 0 d ≤ lowCutoffCandidate s n :=
    (Finset.le_sup' (f := constructionScore s 0) hd).trans (lowCutoffCandidate_zero_le s n)
  by_cases hdm : d ∣ m
  · rw [constructionScore_eq_zero_of_dvd hdm]
    exact hbase
  by_cases hzero : d = 0
  · simpa only [constructionScore, hzero, ite_true] using hbase
  rw [constructionScore_eq_one_of_not_dvd hdm]
  by_cases hactive : lowCutoffCandidate s 0 < constructionScore s 1 d
  · have hmem : d ∈ activeConstructionIndices s := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hzero, Finset.mem_range_succ_iff.mp hd⟩, hactive⟩
    have hdn : ¬ d ∣ n := fun h => hdm ((htest d hmem).mpr h)
    rw [← constructionScore_eq_one_of_not_dvd hdn]
    exact Finset.le_sup' _ hd
  · exact (le_of_not_gt hactive).trans (lowCutoffCandidate_zero_le s n)

private theorem lowCutoffCandidate_eq_of_dvd_iff {s : ℝ} {m n : ℕ}
    (htest : ∀ d ∈ activeConstructionIndices s, d ∣ m ↔ d ∣ n) :
    lowCutoffCandidate s m = lowCutoffCandidate s n :=
  le_antisymm (lowCutoffCandidate_le_of_dvd_iff htest)
    (lowCutoffCandidate_le_of_dvd_iff fun d hd => (htest d hd).symm)

private theorem activeConstructionIndices_dvd {s : ℝ} {d n : ℕ}
    (hd : d ∈ activeConstructionIndices s) (hbase : lowCutoffCandidate s n = lowCutoffCandidate s 0) :
    d ∣ n := by
  classical
  by_contra hnd
  obtain ⟨hd, hscore⟩ := Finset.mem_filter.mp hd
  have hle : constructionScore s n d ≤ lowCutoffCandidate s n :=
    Finset.le_sup' _ (Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hd).2)
  rw [constructionScore_eq_one_of_not_dvd hnd, hbase] at hle
  exact hscore.not_ge hle

/-- The leading coefficient depends on the target through the gcd with the active period. -/
theorem leadingCoefficient_gcd_period {c : ℝ} (hc : 0 < c) (n : ℕ) :
    leadingCoefficient c (n.gcd (leadingCoefficientPeriod c)) = leadingCoefficient c n := by
  rw [leadingCoefficient_eq_leadingCandidate hc, leadingCoefficient_eq_leadingCandidate hc]
  by_cases h : c < 1
  · simp only [leadingCandidate, leadingCoefficientPeriod, h, ite_true]
    apply congrArg (· + max 0 (c - 1 / 2))
    apply lowCutoffCandidate_eq_of_dvd_iff
    intro d hd
    have hdiv := Finset.dvd_lcm (f := id) hd
    exact ⟨fun h => h.trans (Nat.gcd_dvd_left ..), fun h => Nat.dvd_gcd h hdiv⟩
  · simp only [leadingCandidate, h, ite_false]

/-- Any target with the all-divisible coefficient is divisible by the active period. -/
theorem leadingCoefficientPeriod_dvd_of_eq_zero {c : ℝ} (hc : 0 < c) {n : ℕ}
    (heq : leadingCoefficient c n = leadingCoefficient c 0) : leadingCoefficientPeriod c ∣ n := by
  by_cases h : c < 1
  · rw [leadingCoefficient_eq_leadingCandidate hc, leadingCoefficient_eq_leadingCandidate hc] at heq
    simp only [leadingCandidate, h, ite_true] at heq
    simp only [leadingCoefficientPeriod, h, ite_true]
    apply Finset.lcm_dvd
    intro d hd
    exact activeConstructionIndices_dvd hd (add_right_cancel heq)
  · simpa only [leadingCoefficientPeriod, h, ite_false] using one_dvd n

/-- Every gcd period is a multiple of the active period. -/
theorem leadingCoefficientPeriod_dvd {c : ℝ} (hc : 0 < c) {q : ℕ}
    (hq : ∀ n : ℕ, leadingCoefficient c (n.gcd q) = leadingCoefficient c n) :
    leadingCoefficientPeriod c ∣ q :=
  leadingCoefficientPeriod_dvd_of_eq_zero hc (by simpa only [Nat.gcd_zero_left] using hq 0)

/-- The active period is the least positive gcd period. -/
theorem leadingCoefficientPeriod_isLeast {c : ℝ} (hc : 0 < c) :
    IsLeast {q : ℕ | 0 < q ∧ ∀ n : ℕ, leadingCoefficient c (n.gcd q) = leadingCoefficient c n}
      (leadingCoefficientPeriod c) := by
  refine ⟨⟨leadingCoefficientPeriod_pos c, leadingCoefficient_gcd_period hc⟩, ?_⟩
  intro q hq
  exact Nat.le_of_dvd hq.1 (leadingCoefficientPeriod_dvd hc hq.2)

end Erdos361
