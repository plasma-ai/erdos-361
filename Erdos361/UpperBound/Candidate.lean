module

public import Erdos361.Statement
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The explicit candidate leading coefficient for forbidden subset sums -/

@[expose] public section

namespace Erdos361

/-- Total length below the cutoff of the first k open reciprocal bands. -/
noncomputable def reciprocalSeedScore (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ))

/-- Average length of the p intervals assigned to residue classes. -/
noncomputable def primeRampScore (p : ℕ) (s : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p, max 0 (s - (j : ℝ) / (p - 1 : ℕ))) / p

/-- The integer cutoff on the indices of all three construction families. -/
noncomputable def constructionCutoff (s : ℝ) : ℕ :=
  ⌈64 * (⌈64 / s⌉₊ : ℝ) / s⌉₊

/-- At each positive index the reciprocal seed is always available. -/
noncomputable def constructionScore (s : ℝ) (n d : ℕ) : ℝ := by
  classical
  exact if d = 0 then 0 else if d ∣ n then reciprocalSeedScore d s
    else if d.Prime then max (reciprocalSeedScore d s) (primeRampScore d s)
    else if ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ d = p ^ a then max (reciprocalSeedScore d s) (s / d)
    else reciprocalSeedScore d s

/-- Finite maximum of all candidate scores at the reduced cutoff. -/
noncomputable def lowCutoffCandidate (s : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (constructionCutoff s + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (constructionScore s n)

/-- Extends the reduced cutoff by reflection and the exact large-cutoff formula. -/
noncomputable def leadingCandidate (c : ℝ) (n : ℕ) : ℝ :=
  if c < 1 then lowCutoffCandidate (min c (1 - c)) n + max 0 (c - 1 / 2)
  else c - 1 / 2

/-- Candidate asymptotic for every fixed positive real cutoff, with the inclusive endpoint. -/
def GeneralLeadingTerm : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(maximumSizeReal c n : ℝ) / n - leadingCandidate c n| ≤ ε

/-- A common multiple of all positive indices used at the given reduced cutoff. -/
noncomputable def constructionPeriod (s : ℝ) : ℕ :=
  (Finset.Icc 1 (constructionCutoff s)).lcm id

theorem constructionPeriod_pos (s : ℝ) : 0 < constructionPeriod s := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun d hd => Nat.ne_of_gt (Finset.mem_Icc.mp hd).1

/-- The candidate depends only on the gcd of the target with its fixed period. -/
theorem lowCutoffCandidate_gcd (s : ℝ) (n : ℕ) :
    lowCutoffCandidate s (n.gcd (constructionPeriod s)) = lowCutoffCandidate s n := by
  classical
  unfold lowCutoffCandidate
  apply Finset.sup'_congr _ rfl
  intro d hd
  by_cases hzero : d = 0
  · simp [constructionScore, hzero]
  · have hmem : d ∈ Finset.Icc 1 (constructionCutoff s) :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hzero, Finset.mem_range_succ_iff.mp hd⟩
    have hperiod : d ∣ constructionPeriod s := Finset.dvd_lcm (f := id) hmem
    have htest : d ∣ n.gcd (constructionPeriod s) ↔ d ∣ n :=
      ⟨fun h => h.trans (Nat.gcd_dvd_left ..), fun h => Nat.dvd_gcd h hperiod⟩
    simp only [constructionScore, htest]

/-- The candidate at any real cutoff has only finitely many values. -/
theorem leadingCandidate_finite_range (c : ℝ) : (Set.range (leadingCandidate c)).Finite := by
  classical
  by_cases h : c < 1
  · let s := min c (1 - c)
    let Q := constructionPeriod s
    apply ((Finset.range (Q + 1)).image (leadingCandidate c)).finite_toSet.subset
    rintro _ ⟨n, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨n.gcd Q, Finset.mem_range_succ_iff.mpr ?_, ?_⟩
    · exact Nat.le_of_dvd (constructionPeriod_pos s) (Nat.gcd_dvd_right ..)
    · simpa only [leadingCandidate, ite_eq_left h] using
        congrArg (· + max 0 (c - 1 / 2)) (lowCutoffCandidate_gcd s n)
  · have heq : leadingCandidate c = fun _ => c - 1 / 2 := by
      funext n
      simp [leadingCandidate, h]
    rw [heq]
    exact Set.finite_range_const

end Erdos361
