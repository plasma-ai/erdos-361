module

public import Erdos361.UpperBound.LinearRange
public import Erdos361.UpperBound.Outer.Band
import Erdos361.UpperBound.SeedTail
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds for the candidate

The candidate is at least the base of the reciprocal band, and at least `s / g` for every
positive `g` that does not divide `n`. The second bound settles every target with a small
non-divisor by the linear bound. -/

@[expose] public section

namespace Erdos361

/-- A positive non-divisor of a positive integer has a prime-power divisor that is also a
non-divisor. -/
theorem exists_prime_pow_dvd_not_dvd {g n : ℕ} (hg : 0 < g) (hn : 0 < n) (hgn : ¬ g ∣ n) :
    ∃ p v : ℕ, p.Prime ∧ 0 < v ∧ p ^ v ∣ g ∧ ¬ p ^ v ∣ n := by
  obtain ⟨p, hp⟩ : ∃ p, n.factorization p < g.factorization p := by
    by_contra! h
    exact hgn ((Nat.factorization_le_iff_dvd hg.ne' hn.ne').mp (Finsupp.le_def.mpr h))
  have hprime : p.Prime := by
    by_contra hnot
    rw [Nat.factorization_eq_zero_of_not_prime g hnot] at hp
    omega
  refine ⟨p, g.factorization p, hprime, by omega,
    (hprime.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl, ?_⟩
  rw [hprime.pow_dvd_iff_le_factorization hn.ne']
  omega

/-- The reciprocal seed bounds the construction score at every positive index. -/
theorem reciprocalSeedScore_le_constructionScore (s : ℝ) (n : ℕ) {d : ℕ} (hd : d ≠ 0) :
    reciprocalSeedScore d s ≤ constructionScore s n d := by
  unfold constructionScore
  simp only [hd, ↓reduceIte]
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

/-- The first band of the reciprocal seed of index `d`. -/
theorem le_reciprocalSeedScore {d : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    min s (1 / d) - 1 / ((d : ℝ) + 1) ≤ reciprocalSeedScore d s := by
  unfold reciprocalSeedScore
  have hmem : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => le_max_left 0 _) hmem)
  push_cast
  exact le_max_right _ _

/-- On the band of index `k`, the base is at most the candidate. -/
theorem bandBase_le_lowCutoffCandidate {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hs2 : s ≤ 1 / 2) (n : ℕ) :
    bandBase k s ≤ lowCutoffCandidate s n := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hscore (d : ℕ) (hd : 1 ≤ d) :
      min s (1 / d) - 1 / ((d : ℝ) + 1) ≤ lowCutoffCandidate s n :=
    (le_reciprocalSeedScore hd s).trans ((reciprocalSeedScore_le_constructionScore s n
      (by omega)).trans (constructionScore_le_lowCutoffCandidate hs0 hs2 n d))
  apply max_le
  · have h := hscore (k + 1) (by omega)
    push_cast at h
    rw [min_eq_right hs] at h
    have hstep : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) =
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
      ring
    linarith
  · have h := hscore k hk
    rwa [min_eq_left hs'] at h

/-- The candidate is at least `s / g` for every positive `g` that does not divide `n`. -/
theorem div_le_lowCutoffCandidate {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) {n g : ℕ}
    (hn : 0 < n) (hg : 0 < g) (hgn : ¬ g ∣ n) : s / g ≤ lowCutoffCandidate s n := by
  obtain ⟨p, v, hp, hv, hpg, hpn⟩ := exists_prime_pow_dvd_not_dvd hg hn hgn
  have hpv : 0 < p ^ v := pow_pos hp.pos v
  have hle : s / g ≤ s / ((p ^ v : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hs.le (by exact_mod_cast hpv)
      (by exact_mod_cast Nat.le_of_dvd hg hpg)
  refine hle.trans (le_trans ?_ (constructionScore_le_lowCutoffCandidate hs hs2 n (p ^ v)))
  unfold constructionScore
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | hv2
  · -- A prime non-divisor `p` has the ramp, whose first interval alone gives `s / p`.
    rw [pow_one] at hpn ⊢
    simp only [hp.ne_zero, hpn, hp, ↓reduceIte]
    refine le_trans ?_ (le_max_right _ _)
    unfold primeRampScore
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    calc s = max 0 (s - ((0 : ℕ) : ℝ) / (p - 1 : ℕ)) := by simp [hs.le]
      _ ≤ ∑ j ∈ Finset.range p, max 0 (s - (j : ℝ) / (p - 1 : ℕ)) :=
        Finset.single_le_sum (f := fun j : ℕ => max 0 (s - (j : ℝ) / (p - 1 : ℕ)))
          (fun j _ => le_max_left 0 _) (Finset.mem_range.mpr hp.pos)
  · -- A proper prime power has the score `s / p ^ v`.
    have hnp : ¬ (p ^ v).Prime := Nat.Prime.not_prime_pow hv2
    have hex : ∃ q a : ℕ, q.Prime ∧ 2 ≤ a ∧ p ^ v = q ^ a := ⟨p, v, hp, hv2, rfl⟩
    simp only [hpv.ne', hpn, hnp, hex, ↓reduceIte]
    exact le_max_right _ _

/-- The weight of two classes modulo a prime power `d = p ^ v ≥ k + 2` that does not divide `n`,
on the band of index `k ≥ 5`. For `1 ≤ h ≤ p ^ v - p ^ (v - 1)`, the weight
`(s + (s - 1 / h)₊) / d` is at most the candidate. When `s ≤ 1 / h`, the weight is `s / d` and
the missing-divisor bound applies. For `s > 1 / h`, a prime `d` uses the ramp and a proper power
uses the band base. -/
theorem twoClassWeight_le_lowCutoffCandidate {k : ℕ} (hk : 5 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) {p v n h : ℕ} (hp : p.Prime) (hv : 1 ≤ v)
    (hkd : k + 2 ≤ p ^ v) (hdn : ¬ p ^ v ∣ n) (hn : 0 < n) (hh : 1 ≤ h)
    (hhd : h ≤ p ^ v - p ^ (v - 1)) :
    (s + max 0 (s - 1 / h)) / (p ^ v : ℕ) ≤ lowCutoffCandidate s n := by
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs2 : s ≤ 1 / 2 :=
    hs'.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hdpos : 0 < p ^ v := pow_pos hp.pos v
  -- With `(s - 1 / h)₊ = 0` the weight is `s / d`.
  rcases le_total (s - 1 / h) 0 with hneg | hpos
  · rw [max_eq_left hneg, add_zero]
    exact div_le_lowCutoffCandidate hs0 hs2 hn hdpos hdn
  rw [max_eq_right hpos]
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | hv2
  · -- A prime `d = p` has the ramp, whose first two intervals give the weight.
    rw [pow_one] at hkd hdn ⊢
    rw [pow_one, Nat.sub_self, pow_zero] at hhd
    refine le_trans ?_ (constructionScore_le_lowCutoffCandidate hs0 hs2 n p)
    unfold constructionScore
    simp only [hp.ne_zero, hdn, hp, ↓reduceIte]
    refine le_trans ?_ (le_max_right _ _)
    unfold primeRampScore
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    have hinv : 1 / ((p - 1 : ℕ) : ℝ) ≤ 1 / h :=
      one_div_le_one_div_of_le hhR (by exact_mod_cast hhd)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range p := by
      intro j hj
      have := hp.two_le
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    calc s + (s - 1 / h)
        ≤ max 0 (s - ((0 : ℕ) : ℝ) / (p - 1 : ℕ)) + max 0 (s - ((1 : ℕ) : ℝ) / (p - 1 : ℕ)) := by
          rw [Nat.cast_zero, zero_div, sub_zero, max_eq_right hs0.le, Nat.cast_one]
          have := le_max_right 0 (s - 1 / ((p - 1 : ℕ) : ℝ))
          linarith
      _ = ∑ j ∈ ({0, 1} : Finset ℕ), max 0 (s - (j : ℝ) / (p - 1 : ℕ)) :=
          (Finset.sum_pair (f := fun j : ℕ => max 0 (s - (j : ℝ) / (p - 1 : ℕ)))
            (show (0 : ℕ) ≠ 1 by norm_num)).symm
      _ ≤ ∑ j ∈ Finset.range p, max 0 (s - (j : ℝ) / (p - 1 : ℕ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => le_max_left 0 _
  · -- A proper power `d = p q` with `q = p ^ (v - 1) ≥ 3` has `h ≤ d - 3`, and the base wins.
    obtain ⟨d, hd⟩ : ∃ d, d = p ^ v := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = p ^ (v - 1) := ⟨_, rfl⟩
    rw [← hd] at hkd hdn hhd ⊢
    rw [← hq] at hhd
    have hdq : d = p * q := by rw [hd, hq, ← pow_succ', Nat.sub_add_cancel hv]
    have hpq : p ≤ q := hq ▸ Nat.le_self_pow (by omega) p
    have hq3 : 3 ≤ q := by
      by_contra hlt
      have : p * q ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hqd : q ≤ d := hdq ▸ Nat.le_mul_of_pos_left q hp.pos
    have hhd3 : h + 3 ≤ d := by omega
    have hd3R : (h : ℝ) + 3 ≤ d := by exact_mod_cast hhd3
    have hdR : (k : ℝ) + 2 ≤ d := by exact_mod_cast hkd
    have hinv : 1 / ((d : ℝ) - 3) ≤ 1 / h := one_div_le_one_div_of_le hhR (by linarith)
    -- `(2k + 6 - d)(d - 3) ≤ (k + 1)(k + 2)`, since the two factors have the odd sum `2k + 3`.
    have hodd : (1 : ℝ) ≤ (2 * (k : ℝ) + 9 - 2 * d) ^ 2 := by
      have hz : 2 * (k : ℤ) + 9 - 2 * d ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ (2 * (k : ℤ) + 9 - 2 * d) ^ 2 := by
        rcases lt_or_gt_of_ne hz with hlt | hgt <;> nlinarith
      exact_mod_cast h1
    have hkey : (2 * (k : ℝ) + 6 - d) * ((d : ℝ) - 3) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      nlinarith
    set P := ((k : ℝ) + 1) * ((k : ℝ) + 2)
    have hP : 0 < P := by positivity
    have hB1 : 1 / P ≤ bandBase k s := le_max_left _ _
    have hB2 : s - 1 / ((k : ℝ) + 1) ≤ bandBase k s := le_max_right _ _
    have hident : ((d : ℝ) - 2) * (1 / P) - 2 * (1 / ((k : ℝ) + 1)) + 1 / ((d : ℝ) - 3) =
        (P - (2 * (k : ℝ) + 6 - d) * ((d : ℝ) - 3)) / (P * ((d : ℝ) - 3)) := by
      have hd3 : (d : ℝ) - 3 ≠ 0 := by linarith
      simp only [P]
      field_simp
      ring
    have hnonneg : 0 ≤ (P - (2 * (k : ℝ) + 6 - d) * ((d : ℝ) - 3)) / (P * ((d : ℝ) - 3)) :=
      div_nonneg (by linarith) (mul_nonneg hP.le (by linarith))
    have hmul : ((d : ℝ) - 2) * (1 / P) ≤ ((d : ℝ) - 2) * bandBase k s :=
      mul_le_mul_of_nonneg_left hB1 (by linarith)
    refine le_trans ?_ (bandBase_le_lowCutoffCandidate (by omega) hs hs' hs2 n)
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- If some positive `q` with `(q - 1) s ≤ 1` does not divide `n`, a submonoid omitting `n`
has at most `n L + 1` positive members through `⌊s n⌋`, where `L` is the candidate. -/
theorem semigroupPrefixCard_le_of_not_dvd {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) {n q : ℕ}
    (hq : 0 < q) (hqn : ¬ q ∣ n) (hqs : ((q : ℝ) - 1) * s ≤ 1) {S : AddSubmonoid ℕ}
    (hn : n ∉ S) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 1 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨q₀, hq₀def⟩ : ∃ q₀, q₀ = leastNondivisor n := ⟨_, rfl⟩
  have hq₀ : 2 ≤ q₀ := hq₀def ▸ Reciprocal.two_le_leastNondivisor n
  have hq₀n : ¬ q₀ ∣ n := hq₀def ▸ Reciprocal.leastNondivisor_not_dvd hn0
  have hq₀q : q₀ ≤ q := by
    by_contra hlt
    exact hqn (Reciprocal.dvd_of_lt_leastNondivisor hq (by omega))
  set E := ⌊s * n⌋₊
  set c := semigroupPrefixCard S E
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hq₀R : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hq₀qR : (q₀ : ℝ) ≤ q := by exact_mod_cast hq₀q
  have hE : (q₀ - 1) * E ≤ n := by
    have hcast : (((q₀ - 1) * E : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
      have h1 : ((q₀ : ℝ) - 1) * E ≤ ((q : ℝ) - 1) * E :=
        mul_le_mul_of_nonneg_right (by linarith) hE0
      have h2 : ((q : ℝ) - 1) * E ≤ ((q : ℝ) - 1) * (s * n) :=
        mul_le_mul_of_nonneg_left hER (by linarith)
      nlinarith
    exact_mod_cast hcast
  have hlin := semigroupPrefixCard_linear hq₀
    (fun d hd hdq => Reciprocal.dvd_of_lt_leastNondivisor hd (hq₀def ▸ hdq)) hE S hn
  have hdiv := div_le_lowCutoffCandidate hs hs2 hn0 (by omega) hq₀n
  -- `q₀ (c - 1) ≤ E ≤ s n`, so `c - 1 ≤ n (s / q₀) ≤ n L`.
  have hlinR : (q₀ : ℝ) * ((c - 1 : ℕ) : ℝ) ≤ s * n := by
    have : ((q₀ * (c - 1) : ℕ) : ℝ) ≤ E := by exact_mod_cast hlin
    push_cast at this
    linarith
  have hc : (c : ℝ) ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show c ≤ c - 1 + 1 by omega)
  have hstep : ((c - 1 : ℕ) : ℝ) ≤ n * (s / q₀) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith
  have hscale : (n : ℝ) * (s / q₀) ≤ n * lowCutoffCandidate s n :=
    mul_le_mul_of_nonneg_left hdiv hnR.le
  linarith

end Erdos361
