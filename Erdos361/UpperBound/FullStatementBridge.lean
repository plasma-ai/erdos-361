module

public import Erdos361.UpperBound.FullStatement
public import Erdos361.UpperBound.SeedTail
public import Mathlib.Order.LiminfLimsup
import Erdos361.RealParameters
import Erdos361.Reciprocal.Statement
import Erdos361.UpperBound.LowerBound
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The leading coefficient as a finite maximum

`H_s(n)` is a supremum over every construction index, and `lowCutoffCandidate s n` is the
maximum over the indices up to `constructionCutoff s`. `lowCutoffCandidate_isGreatest`
shows that they agree for `0 < s ≤ 1 / 2`, so `L_c(n)` equals `leadingCandidate c n` for
every `c > 0` and `LeadingTerm` is equivalent to `GeneralLeadingTerm`.

At `c = 1 / k` with `k` a positive integer the coefficient `L_c(n)` is
`reciprocalCoefficient k n` for every positive `n`, so `LeadingTerm` holds at reciprocal cutoffs
by `Reciprocal.reciprocal_leading_term`. The coefficient `L_c(n)` depends only on `gcd(n, Q)`
for an explicit `Q`, takes finitely many values, and its least value is the lower limit of
`f_c(n) / n` if `LeadingTerm` holds.
-/

@[expose] public section

namespace Erdos361

/-- The band density equals the reciprocal seed score. -/
theorem bandDensity_eq_reciprocalSeedScore (k : ℕ) (s : ℝ) :
    bandDensity k s = reciprocalSeedScore k s := by
  simp only [bandDensity, reciprocalSeedScore, Nat.cast_add, Nat.cast_one]

/-- The ramp density equals the prime-ramp score at every positive index. -/
theorem rampDensity_eq_primeRampScore {p : ℕ} (hp : 1 ≤ p) (s : ℝ) :
    rampDensity p s = primeRampScore p s := by
  simp only [rampDensity, primeRampScore, Nat.cast_sub hp, Nat.cast_one]

/-- The construction score at each index bounds every density at that index. -/
private theorem exists_le_constructionScore {s x : ℝ} {n : ℕ}
    (hx : x ∈ constructionDensities s n) : ∃ d : ℕ, x ≤ constructionScore s n d := by
  classical
  rcases hx with (⟨k, hk, rfl⟩ | ⟨p, hp, hpn, rfl⟩) | ⟨p, e, hp, he, hpe, rfl⟩
  · refine ⟨k, ?_⟩
    rw [bandDensity_eq_reciprocalSeedScore]
    unfold constructionScore
    split_ifs <;> first | exact le_rfl | exact le_max_left .. | omega
  · refine ⟨p, ?_⟩
    rw [rampDensity_eq_primeRampScore hp.one_lt.le]
    unfold constructionScore
    rw [ite_eq_right hp.ne_zero, ite_eq_right hpn, ite_eq_left hp]
    exact le_max_right ..
  · refine ⟨p ^ e, ?_⟩
    unfold constructionScore
    rw [ite_eq_right (pow_pos hp.pos e).ne', ite_eq_right hpe,
      ite_eq_right (Nat.Prime.not_prime_pow he), ite_eq_left ⟨p, e, hp, he, rfl⟩, Nat.cast_pow]
    exact le_max_right ..

/-- For `0 < s ≤ 1 / 2`, the finite maximum is the largest construction density. -/
theorem constructionDensities_isGreatest_lowCutoffCandidate {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 2) (n : ℕ) :
    IsGreatest (constructionDensities s n) (lowCutoffCandidate s n) := by
  classical
  refine ⟨?_, fun x hx => ?_⟩
  · have band (d : ℕ) (hd : 0 < d) : reciprocalSeedScore d s ∈ constructionDensities s n :=
      Or.inl (Or.inl ⟨d, hd, (bandDensity_eq_reciprocalSeedScore d s).symm⟩)
    obtain ⟨d, hd⟩ := (lowCutoffCandidate_isGreatest hs hs' n).1
    rw [← hd]
    unfold constructionScore
    split_ifs with h₀ hdiv hprime hpow
    · refine Or.inl (Or.inl ⟨1, one_pos, ?_⟩)
      simp only [bandDensity, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      rw [max_eq_left]
      linarith [min_le_left s 1]
    · exact band d (Nat.pos_of_ne_zero h₀)
    · rcases max_choice (reciprocalSeedScore d s) (primeRampScore d s) with h | h <;> rw [h]
      · exact band d (Nat.pos_of_ne_zero h₀)
      · exact Or.inl (Or.inr ⟨d, hprime, hdiv,
          (rampDensity_eq_primeRampScore hprime.one_lt.le s).symm⟩)
    · rcases max_choice (reciprocalSeedScore d s) (s / d) with h | h <;> rw [h]
      · exact band d (Nat.pos_of_ne_zero h₀)
      · obtain ⟨p, e, hp, he, rfl⟩ := hpow
        exact Or.inr ⟨p, e, hp, he, hdiv, by rw [Nat.cast_pow]⟩
    · exact band d (Nat.pos_of_ne_zero h₀)
  · obtain ⟨d, hd⟩ := exists_le_constructionScore hx
    exact hd.trans (constructionScore_le_lowCutoffCandidate hs hs' n d)

/-- The supremum `H_s(n)` equals `lowCutoffCandidate s n`. -/
theorem constructionCoefficient_eq_lowCutoffCandidate {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (n : ℕ) : constructionCoefficient s n = lowCutoffCandidate s n :=
  (constructionDensities_isGreatest_lowCutoffCandidate hs hs' n).csSup_eq

/-- For `0 < s ≤ 1 / 2`, one of the constructions attains the supremum `H_s(n)`. -/
theorem constructionCoefficient_isGreatest {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (n : ℕ) :
    IsGreatest (constructionDensities s n) (constructionCoefficient s n) := by
  rw [constructionCoefficient_eq_lowCutoffCandidate hs hs' n]
  exact constructionDensities_isGreatest_lowCutoffCandidate hs hs' n

/-- At every positive cutoff, `L_c(n)` equals `leadingCandidate c n`. -/
theorem leadingCoefficient_eq_leadingCandidate {c : ℝ} (hc : 0 < c) (n : ℕ) :
    leadingCoefficient c n = leadingCandidate c n := by
  unfold leadingCoefficient leadingCandidate
  by_cases hlow : c ≤ 1 / 2
  · rw [ite_eq_left hlow, ite_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith), add_zero, constructionCoefficient_eq_lowCutoffCandidate hc hlow]
  by_cases hhigh : c < 1
  · rw [ite_eq_right hlow, ite_eq_left hhigh, ite_eq_left hhigh, min_eq_right (by linarith),
      max_eq_right (by linarith),
      constructionCoefficient_eq_lowCutoffCandidate (by linarith) (by linarith), add_comm]
  · rw [ite_eq_right hlow, ite_eq_right hhigh, ite_eq_right hhigh]

/-- The supremum and finite-maximum formulations of the leading term are equivalent. -/
theorem leadingTerm_iff_generalLeadingTerm : LeadingTerm ↔ GeneralLeadingTerm := by
  constructor
  · intro h c hc ε hε
    obtain ⟨N, _, hN⟩ := h c ε hc hε
    exact ⟨N, fun n hn => by
      simpa only [leadingCoefficient_eq_leadingCandidate hc] using hN n hn⟩
  · intro h c ε hc hε
    obtain ⟨N, hN⟩ := h c hc ε hε
    exact ⟨N + 1, N.succ_pos, fun n hn => by
      simpa only [leadingCoefficient_eq_leadingCandidate hc] using hN n (by omega)⟩

/-- The least non-divisor of a positive integer is a prime power. -/
private theorem exists_prime_pow_eq_leastNondivisor {n : ℕ} (hn : 0 < n) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ leastNondivisor n = p ^ e := by
  obtain ⟨q, hq⟩ : ∃ q, leastNondivisor n = q := ⟨_, rfl⟩
  have hq2 : 2 ≤ q := hq ▸ Reciprocal.two_le_leastNondivisor n
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hpq := Nat.minFac_dvd q
  generalize q.minFac = p at hp hpq
  obtain ⟨e, m, hpm, hqm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show q ≠ 0 by omega) p hp.ne_one
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [pow_zero, one_mul] at hqm
      exact absurd (hqm ▸ hpq) hpm
    · exact he
  refine ⟨p, e, hp, he, ?_⟩
  rw [hq]
  by_contra hne
  have hm : 2 ≤ m := by
    by_contra! hm
    rcases Nat.lt_or_ge m 1 with hm₀ | hm₁
    · obtain rfl : m = 0 := by omega
      rw [mul_zero] at hqm
      omega
    · obtain rfl : m = 1 := by omega
      exact hne (by rw [hqm, mul_one])
  have ha : 2 ≤ p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
  have h₁ := Reciprocal.dvd_of_lt_leastNondivisor (pow_pos hp.pos e)
    (show p ^ e < leastNondivisor n by rw [hq, hqm]; nlinarith)
  have h₂ := Reciprocal.dvd_of_lt_leastNondivisor (show 0 < m by omega)
    (show m < leastNondivisor n by rw [hq, hqm]; nlinarith)
  have hcop : Nat.Coprime (p ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  exact Reciprocal.leastNondivisor_not_dvd hn (hq ▸ hqm ▸ hcop.mul_dvd_of_dvd_of_dvd h₁ h₂)

/-- At `s = 1 / k`, the band of order `k` and the construction at the least non-divisor
reach the reciprocal coefficient. -/
private theorem reciprocalCoefficient_le_lowCutoffCandidate {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) : (reciprocalCoefficient k n : ℝ) ≤ lowCutoffCandidate (1 / k) n := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (0 : ℝ) < 1 / k := by positivity
  have hs' : (1 : ℝ) / k ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hkR
  have top := (constructionDensities_isGreatest_lowCutoffCandidate hs hs' n).2
  rcases le_or_gt (k + 1) (leastNondivisor n) with hq | hq
  · apply le_trans _ (top (Or.inl (Or.inl ⟨k, by omega, rfl⟩)))
    have h₁ : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : ℕ =>
      max 0 (min (1 / (k : ℝ)) ((j : ℝ) / k) - (j : ℝ) / (k + 1))) (fun j _ => le_max_left ..) h₁)
    rw [reciprocalCoefficient, min_eq_right hq]
    simp only [Nat.cast_one, min_self]
    refine le_trans (le_of_eq ?_) (le_max_right ..)
    push_cast
    field_simp
    ring
  · obtain ⟨p, e, hp, he, hpe⟩ := exists_prime_pow_eq_leastNondivisor hn
    have hnd : ¬ p ^ e ∣ n := hpe ▸ Reciprocal.leastNondivisor_not_dvd hn
    have hmin : min (leastNondivisor n) (k + 1) = p ^ e := by rw [min_eq_left hq.le, hpe]
    rw [reciprocalCoefficient, hmin]
    rcases Nat.lt_or_ge e 2 with he₁ | he₂
    · obtain rfl : e = 1 := by omega
      rw [pow_one] at hnd ⊢
      apply le_trans _ (top (Or.inl (Or.inr ⟨p, hp, hnd, rfl⟩)))
      have h₀ : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      have hsum := Finset.single_le_sum (f := fun j : ℕ =>
        max 0 (1 / (k : ℝ) - (j : ℝ) / (p - 1))) (fun j _ => le_max_left ..) h₀
      simp only [Nat.cast_zero, zero_div, sub_zero, max_eq_right hs.le] at hsum
      rw [rampDensity]
      push_cast
      rw [← div_div]
      exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg p)
    · apply le_trans _ (top (Or.inr ⟨p, e, hp, he₂, hnd, rfl⟩))
      push_cast
      rw [div_div]

/-- `min (q(n), k + 1)` depends only on which of `1, …, k + 1` divide `n`. -/
private theorem min_leastNondivisor_le {k a b : ℕ} (ha : 0 < a)
    (h : ∀ d, 0 < d → d ≤ k + 1 → d ∣ b → d ∣ a) :
    min (leastNondivisor b) (k + 1) ≤ min (leastNondivisor a) (k + 1) := by
  rcases le_or_gt (k + 1) (leastNondivisor a) with hq | hq
  · rw [min_eq_right hq]
    exact min_le_right ..
  · have h₂ := Reciprocal.two_le_leastNondivisor a
    have hnd : ¬ leastNondivisor a ∣ b := fun hdvd =>
      Reciprocal.leastNondivisor_not_dvd ha (h _ (by omega) hq.le hdvd)
    have hle : leastNondivisor b ≤ leastNondivisor a :=
      Nat.find_min' (exists_nondivisor b) ⟨h₂, Or.inr hnd⟩
    rw [min_eq_left hq.le]
    exact (min_le_left ..).trans hle

/-- The reciprocal coefficient is constant on residue classes modulo `(k + 1)!`. -/
private theorem reciprocalCoefficient_add_factorial {k n : ℕ} (hn : 0 < n) (t : ℕ) :
    reciprocalCoefficient k (n + t * (k + 1).factorial) = reciprocalCoefficient k n := by
  have hdvd (d : ℕ) (hd : 0 < d) (hdk : d ≤ k + 1) :
      d ∣ n + t * (k + 1).factorial ↔ d ∣ n :=
    Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hd hdk) t)
  unfold reciprocalCoefficient
  rw [le_antisymm (min_leastNondivisor_le hn fun d hd hdk => (hdvd d hd hdk).mp)
    (min_leastNondivisor_le (by positivity) fun d hd hdk => (hdvd d hd hdk).mpr)]

/-- At `s = 1 / k`, no construction exceeds the reciprocal coefficient. Compare the construction
lower bound with the reciprocal upper bound along a progression on which both coefficients are
constant. -/
private theorem lowCutoffCandidate_le_reciprocalCoefficient {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) : lowCutoffCandidate (1 / k) n ≤ (reciprocalCoefficient k n : ℝ) := by
  by_contra! hgap
  have hδ : 0 < lowCutoffCandidate (1 / k) n - reciprocalCoefficient k n := sub_pos.mpr hgap
  obtain ⟨ε, hε, hεδ⟩ := exists_rat_btwn
    (show (0 : ℝ) < (lowCutoffCandidate (1 / k) n - reciprocalCoefficient k n) / 3 by positivity)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hε
  obtain ⟨N₁, hN₁⟩ := lowCutoffCandidate_asymptotic_lower (s := 1 / (k : ℝ)) (by positivity)
    (show 0 < (lowCutoffCandidate (1 / k) n - reciprocalCoefficient k n) / 3 by positivity)
  obtain ⟨N₂, _, hN₂⟩ := Reciprocal.reciprocal_leading_term_upper k ε (by omega) hεq
  let Q := constructionPeriod (1 / (k : ℝ))
  let F := (k + 1).factorial
  have hQF : 0 < Q * F := Nat.mul_pos (constructionPeriod_pos _) (Nat.factorial_pos _)
  let m := n + (N₁ + N₂) * F * Q
  have hm : N₁ + N₂ ≤ m := by
    have := Nat.le_mul_of_pos_right (N₁ + N₂) hQF
    change N₁ + N₂ ≤ n + (N₁ + N₂) * F * Q
    rw [mul_assoc, mul_comm F]
    omega
  have hL : lowCutoffCandidate (1 / k) m = lowCutoffCandidate (1 / k) n := by
    rw [← lowCutoffCandidate_gcd _ m, Nat.gcd_add_mul_right_left, lowCutoffCandidate_gcd]
  have hR : reciprocalCoefficient k m = reciprocalCoefficient k n := by
    rw [← reciprocalCoefficient_add_factorial hn ((N₁ + N₂) * Q)]
    congr 1
    change n + (N₁ + N₂) * F * Q = n + (N₁ + N₂) * Q * F
    ring
  have hreal : maximumSizeReal (1 / (k : ℝ)) m = maximumSize (1 / (k : ℚ)) m := by
    rw [show 1 / (k : ℝ) = ((1 / (k : ℚ) : ℚ) : ℝ) by push_cast; rfl, maximumSizeReal_ratCast]
  have hlower := hN₁ m (by omega)
  have hupper := (Rat.cast_le (K := ℝ)).mpr (hN₂ m (by omega))
  push_cast at hupper
  rw [hL, hreal] at hlower
  rw [hR] at hupper
  linarith

/-- At `c = 1 / k`, the leading coefficient is the reciprocal coefficient
`1 / (k · min (q(n), k + 1))` for every positive `n`. -/
theorem leadingCoefficient_reciprocal {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    leadingCoefficient (1 / k) n = (reciprocalCoefficient k n : ℝ) := by
  rcases Nat.lt_or_ge k 2 with hk₁ | hk₂
  · obtain rfl : k = 1 := by omega
    have hmin : min (leastNondivisor n) (1 + 1) = 2 :=
      min_eq_right (Reciprocal.two_le_leastNondivisor n)
    simp only [leadingCoefficient, reciprocalCoefficient, hmin]
    norm_num
  · have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
    have hs : (0 : ℝ) < 1 / k := by positivity
    have hs' : (1 : ℝ) / k ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hkR
    rw [leadingCoefficient, ite_eq_left hs', constructionCoefficient_eq_lowCutoffCandidate hs hs']
    exact le_antisymm (lowCutoffCandidate_le_reciprocalCoefficient hk₂ hn)
      (reciprocalCoefficient_le_lowCutoffCandidate hk₂ hn)

/-- At `c = 1 / k` the leading term follows from `Reciprocal.reciprocal_leading_term`. -/
theorem leadingTerm_reciprocal (k : ℕ) (ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      |(maximumSizeReal (1 / k) n : ℝ) / n - leadingCoefficient (1 / k) n| ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn hε
  obtain ⟨N, hN, hbound⟩ := Reciprocal.reciprocal_leading_term k δ hk (by exact_mod_cast hδ)
  refine ⟨N, hN, fun n hn => ?_⟩
  have hreal : maximumSizeReal (1 / (k : ℝ)) n = maximumSize (1 / (k : ℚ)) n := by
    rw [show 1 / (k : ℝ) = ((1 / (k : ℚ) : ℚ) : ℝ) by push_cast; rfl, maximumSizeReal_ratCast]
  rw [hreal, leadingCoefficient_reciprocal hk (hN.trans_le hn)]
  have h := (Rat.cast_le (K := ℝ)).mpr (hbound n hn)
  push_cast at h
  exact h.trans hδε.le

/-- Taking the gcd with the construction period preserves the leading coefficient. -/
private theorem leadingCoefficient_gcd_constructionPeriod {c : ℝ} (hc : 0 < c) (n : ℕ) :
    leadingCoefficient c (n.gcd (constructionPeriod (min c (1 - c)))) =
      leadingCoefficient c n := by
  rw [leadingCoefficient_eq_leadingCandidate hc, leadingCoefficient_eq_leadingCandidate hc]
  unfold leadingCandidate
  split_ifs
  · rw [lowCutoffCandidate_gcd]
  · rfl

/-- `L_c(n)` depends on `n` only through `gcd(n, Q)`, where `Q = lcm(1, …, K)`,
`K = ⌈64 ⌈64 / s⌉ / s⌉` and `s = min(c, 1 - c)`. -/
theorem leadingCoefficient_gcd {c : ℝ} (hc : 0 < c) (n : ℕ) :
    let s := min c (1 - c)
    leadingCoefficient c (n.gcd ((Finset.Icc 1 ⌈64 * (⌈64 / s⌉₊ : ℝ) / s⌉₊).lcm id)) =
      leadingCoefficient c n :=
  leadingCoefficient_gcd_constructionPeriod hc n

/-- `L_c(n)` takes only finitely many values. -/
theorem leadingCoefficient_finite_range {c : ℝ} (hc : 0 < c) :
    (Set.range (leadingCoefficient c)).Finite := by
  rw [funext (leadingCoefficient_eq_leadingCandidate hc)]
  exact leadingCandidate_finite_range c

/-- If the full statement holds, the lower limit of `f_c(n) / n` is the least value
of `L_c`. -/
theorem liminf_eq_min_leadingCoefficient (h : LeadingTerm) {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, IsLeast (Set.range (leadingCoefficient c)) (leadingCoefficient c m) ∧
      Filter.liminf (fun n : ℕ => (maximumSizeReal c n : ℝ) / n) Filter.atTop =
        leadingCoefficient c m := by
  have hfinite := leadingCoefficient_finite_range hc
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
    Set.exists_min_image _ id hfinite (Set.range_nonempty (leadingCoefficient c))
  have hleast : IsLeast (Set.range (leadingCoefficient c)) (leadingCoefficient c m) :=
    ⟨⟨m, rfl⟩, fun _ hx => hm _ hx⟩
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  let Q := constructionPeriod (min c (1 - c))
  have hQ : 0 < Q := constructionPeriod_pos _
  have hperiod (t : ℕ) : leadingCoefficient c (m + t * Q) = leadingCoefficient c m := by
    rw [← leadingCoefficient_gcd_constructionPeriod hc (m + t * Q), Nat.gcd_add_mul_right_left,
      leadingCoefficient_gcd_constructionPeriod hc]
  obtain ⟨N₀, _, hN₀⟩ := h c 1 hc one_pos
  have hupper : ∀ᶠ n in Filter.atTop, (maximumSizeReal c n : ℝ) / n ≤ B + 1 :=
    Filter.eventually_atTop.mpr ⟨N₀, fun n hn => by
      linarith [(abs_le.mp (hN₀ n hn)).2, hB ⟨n, rfl⟩]⟩
  have hlower : ∀ᶠ n in Filter.atTop, leadingCoefficient c m - 1 ≤ (maximumSizeReal c n : ℝ) / n :=
    Filter.eventually_atTop.mpr ⟨N₀, fun n hn => by
      linarith [(abs_le.mp (hN₀ n hn)).1, hleast.2 ⟨n, rfl⟩]⟩
  refine ⟨m, hleast, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  · obtain ⟨N, _, hN⟩ := h c ε hc hε
    apply Filter.liminf_le_of_frequently_le _ (Filter.isBoundedUnder_of_eventually_ge hlower)
    refine Filter.frequently_atTop.mpr fun a => ⟨m + (a + N) * Q, ?_, ?_⟩
    · have := Nat.le_mul_of_pos_right (a + N) hQ
      omega
    · have hbound := (abs_le.mp (hN (m + (a + N) * Q) (by
        have := Nat.le_mul_of_pos_right (a + N) hQ
        omega))).2
      rw [hperiod] at hbound
      linarith
  · obtain ⟨N, _, hN⟩ := h c ε hc hε
    have hle : leadingCoefficient c m - ε ≤
        Filter.liminf (fun n : ℕ => (maximumSizeReal c n : ℝ) / n) Filter.atTop :=
      Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_eventually_le _ hupper)
        (Filter.eventually_atTop.mpr ⟨N, fun n hn => by
          linarith [(abs_le.mp (hN n hn)).1, hleast.2 ⟨n, rfl⟩]⟩)
    linarith

end Erdos361
