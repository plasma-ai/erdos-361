module

public import Erdos361.UpperBound.Candidate
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Erdos361

/-- Take the residue class of `-j*n` strictly above the height `j*n/(p-1)`. -/
noncomputable def primeRampSet (p n E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 E).filter fun x =>
    ∃ j < p, p ∣ x + j * n ∧ j * n < (p - 1) * x

/-- Any subset summing to `n` would have index sum strictly below `p-1`
and congruent to `p-1` modulo `p`. -/
theorem primeRampSet_avoids {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (E : ℕ) :
    Avoids (primeRampSet p n E) n := by
  classical
  intro B hB hsum
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero p))
  have hne : B.Nonempty := by
    by_contra! hempty
    simp [hempty] at hsum
    omega
  have hmem (x : ℕ) (hx : x ∈ B) :
      ∃ j < p, p ∣ x + j * n ∧ j * n < (p - 1) * x :=
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hx)).2
  let j (x : ℕ) := if hx : x ∈ B then (hmem x hx).choose else 0
  have hj (x : ℕ) (hx : x ∈ B) :
      p ∣ x + j x * n ∧ j x * n < (p - 1) * x := by
    simpa [j, hx] using (hmem x hx).choose_spec.2
  have hdiv : p ∣ (1 + ∑ x ∈ B, j x) * n := by
    have h := Finset.dvd_sum (fun x hx => (hj x hx).1)
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, add_mul, one_mul] using h
  have hlt : (∑ x ∈ B, j x) * n < (p - 1) * n := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hne (fun x hx => (hj x hx).2)
  have hlow := Nat.lt_of_mul_lt_mul_right hlt
  have hhigh := Nat.le_of_dvd (by omega : 0 < 1 + ∑ x ∈ B, j x)
    ((hp.dvd_mul.mp hdiv).resolve_right hn)
  omega

/-- An unconditional finite lower bound for the extremal function on every
class missing a prime divisor. -/
theorem primeRampSet_card_le_maximumSizeReal (c : ℝ) {p n : ℕ}
    (hp : p.Prime) (hn : ¬ p ∣ n) :
    (primeRampSet p n ⌊c * n⌋₊).card ≤ maximumSizeReal c n := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.filter_subset _ _), primeRampSet_avoids hp hn _⟩)

private theorem interval_residue_lower (a b v : ℕ) {p : ℕ} (hp : 0 < p) :
    b ≤ a + (((Finset.Ioc a b).filter fun x => x ≡ v [MOD p]).card + 1) * p := by
  let C := ((Finset.Ioc a b).filter fun x => x ≡ v [MOD p]).card
  let l := ((a : ℚ) - v) / p
  let u := ((b : ℚ) - v) / p
  have hi : ⌊u⌋ - ⌊l⌋ ≤ (C : ℤ) := by
    rw [show (C : ℤ) = max (⌊u⌋ - ⌊l⌋) 0 from Nat.Ioc_filter_modEq_card a b hp v]
    exact le_max_left _ _
  have hq : ((⌊u⌋ : ℤ) : ℚ) - ⌊l⌋ ≤ C := by exact_mod_cast hi
  have hu := Int.lt_floor_add_one u
  have hl := Int.floor_le l
  have hdiff : ((b : ℚ) - a) / p ≤ (C : ℚ) + 1 := by
    have h : ((b : ℚ) - a) / p = u - l := by dsimp [u, l]; ring
    rw [h]
    linarith
  have h := (div_le_iff₀ (by exact_mod_cast hp : 0 < (p : ℚ))).mp hdiff
  have h' : (b : ℚ) ≤ a + ((C : ℚ) + 1) * p := by linarith
  exact_mod_cast h'

/-- The prime-ramp weights give an explicit lower bound with rounding loss
at most one point per residue class and one additional point. -/
theorem primeRamp_lower (s : ℝ) {p n : ℕ}
    (hp : p.Prime) (hn : ¬ p ∣ n) :
    ((∑ j ∈ Finset.range p, max 0 (s - (j : ℝ) / (p - 1 : ℕ))) / p) * n
      ≤ maximumSizeReal s n + (p : ℝ) + 1 := by
  classical
  let E := ⌊s * n⌋₊
  let L (j : ℕ) := ⌊(j : ℝ) / (p - 1 : ℕ) * n⌋₊
  let v (j : ℕ) := (p - 1) * (j * n)
  let A (j : ℕ) := (Finset.Ioc (L j) E).filter fun x => x ≡ v j [MOD p]
  have hpp : 0 < p - 1 := by have := hp.two_le; omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpred : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast hpp
  have hdiv (j x : ℕ) (hx : x ∈ A j) : p ∣ x + j * n := by
    have hm := (Finset.mem_filter.mp hx).2
    have hv : v j + j * n = p * (j * n) := by
      rw [← Nat.succ_pred_eq_of_pos hp.pos]
      dsimp [v]
      simp [Nat.succ_mul]
    exact Nat.modEq_zero_iff_dvd.mp ((hm.add_right (j*n)).trans (hv ▸ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p _))))
  have hdis : ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    have h := (Nat.modEq_zero_iff_dvd.mpr (hdiv i x hxi)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hdiv j x hxj)).symm
    have h' := Nat.ModEq.add_left_cancel' x h
    exact hij ((Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hn) h').eq_of_lt_of_lt
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
  have hsub : (Finset.range p).biUnion A ⊆ primeRampSet p n E := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hxj).1
    have h0 : 0 ≤ (j : ℝ) / (p - 1 : ℕ) * n := by positivity
    have hlt := (Nat.floor_lt h0).mp hlo
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpred, mul_comm (x : ℝ)] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi⟩,
      j, Finset.mem_range.mp hj, hdiv j x hxj, by exact_mod_cast hlt⟩
  have hcard : (∑ j ∈ Finset.range p, (A j).card) ≤ maximumSizeReal s n := by
    rw [← Finset.card_biUnion hdis]
    exact (Finset.card_le_card hsub).trans (primeRampSet_card_le_maximumSizeReal s hp hn)
  have he := Nat.lt_floor_add_one (s * n)
  have hterm (j : ℕ) :
      max 0 (s - (j : ℝ) / (p - 1 : ℕ)) * n ≤ ((A j).card + 1 : ℝ) * p + 1 := by
    have h := interval_residue_lower (L j) E (v j) hp.pos
    have h' : (E : ℝ) ≤ (L j : ℝ) + ((A j).card + 1 : ℝ) * p := by exact_mod_cast h
    have hl : (L j : ℝ) ≤ (j : ℝ) / (p - 1 : ℕ) * n :=
      Nat.floor_le (by positivity)
    dsimp [E] at h'
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg n), zero_mul]
    exact max_le (by positivity) (by linarith)
  have hsums := Finset.sum_le_sum (s := Finset.range p) fun j _ => hterm j
  have hrcard : (∑ j ∈ Finset.range p, ((A j).card : ℝ)) ≤ (maximumSizeReal s n : ℝ) := by
    exact_mod_cast hcard
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hsums
  rw [div_mul_eq_mul_div, div_le_iff₀ hpR]
  nlinarith [mul_le_mul_of_nonneg_right hrcard hpR.le]

/-- Along every target missing a fixed prime, the normalized maximum has the
prime-ramp score as an asymptotic lower bound. -/
theorem primeRamp_asymptotic_lower (s : ℝ) {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ p ∣ n →
      (∑ j ∈ Finset.range p, max 0 (s - (j : ℝ) / (p - 1 : ℕ))) / p - ε
        ≤ (maximumSizeReal s n : ℝ) / n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((p : ℝ) + 1) / ε)
  refine ⟨N + 1, ?_⟩
  intro n hn hmiss
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hεn := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hNn)
  rw [le_div_iff₀ hnpos]
  linarith [primeRamp_lower s hp hmiss]

/-- Reflecting the equally spaced residue heights adds the same offset at
every prime. The identity holds for every grid of at least two points. -/
theorem primeRampScore_reflect {p : ℕ} (hp : 2 ≤ p) (s : ℝ) :
    primeRampScore p (1 - s) = primeRampScore p s + (1 / 2 - s) := by
  have hpred : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpair (j : ℕ) (hj : j ∈ Finset.range p) :
      max 0 (1 - s - ((p - 1 - j : ℕ) : ℝ) / (p - 1 : ℕ)) =
        max 0 (s - j / (p - 1 : ℕ)) + (j / (p - 1 : ℕ) - s) := by
    rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega : j ≤ p - 1)]
    have h : 1 - s - (((p - 1 : ℕ) : ℝ) - j) / (p - 1 : ℕ) =
        j / (p - 1 : ℕ) - s := by field_simp; ring
    rw [h]
    rcases le_total ((j : ℝ) / (p - 1 : ℕ)) s with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_add]
  have hgrid : (∑ j ∈ Finset.range p, (j : ℝ) / (p - 1 : ℕ)) = p / 2 := by
    have h : (∑ j ∈ Finset.range p, (j : ℝ)) * 2 = p * ((p - 1 : ℕ) : ℝ) :=
      by rw [← Nat.cast_sum]; exact_mod_cast Finset.sum_range_id_mul_two p
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    field_simp
    linarith
  unfold primeRampScore
  rw [← Finset.sum_range_reflect
    (fun j : ℕ => max 0 (1 - s - (j : ℝ) / (p - 1 : ℕ))) p]
  rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib, hgrid]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Summing the areas below the decreasing linear profile bounds the prime-ramp
score uniformly at large indices. -/
theorem primeRampScore_tail {p : ℕ} (hp : 2 ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    primeRampScore p s ≤ s ^ 2 / 2 + s / p := by
  let d := p - 1
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hdp : d + 1 = p := by dsimp [d]; omega
  let height (j : ℕ) : ℝ := max 0 (s - j / d)
  have hz : height 0 = s := by simp [height, hs]
  have step (j : ℕ) : (2 / (d : ℝ)) * height (j+1) ≤
      height j ^ 2 - height (j+1) ^ 2 := by
    by_cases h : 0 ≤ s - ((j + 1 : ℕ) : ℝ) / d
    · have hdiff : height j = height (j+1) + 1/d := by
        have hji : (j : ℝ) / d ≤ ((j+1 : ℕ) : ℝ) / d :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hd.le
        simp only [height, max_eq_right h, max_eq_right (show 0 ≤ s - (j:ℝ)/d by linarith)]
        push_cast
        ring
      rw [hdiff, show (2 : ℝ) / d = 2 * (1 / d) by ring]
      nlinarith [sq_nonneg (1 / (d : ℝ))]
    · rw [show height (j+1) = 0 by exact max_eq_left (le_of_not_ge h)]
      simpa using sq_nonneg (height j)
  have hsum := Finset.sum_le_sum (s := Finset.range d) fun i _ => step i
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => height i ^ 2) d, hz] at hsum
  have hs2 : (2 / (d : ℝ)) * (∑ j ∈ Finset.range d, height (j+1)) ≤ s ^ 2 := by
    linarith [sq_nonneg (height d)]
  have hd2 : (2 : ℝ) * (∑ j ∈ Finset.range d, height (j+1)) ≤ s ^ 2 * d := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hs2
    exact hs2
  have hall : (∑ j ∈ Finset.range p, height j) =
      (∑ j ∈ Finset.range d, height (j+1)) + s := by
    rw [← hdp, Finset.sum_range_succ', hz]
  change (∑ j ∈ Finset.range p, height j) / p ≤ s ^ 2 / 2 + s / p
  rw [hall, div_le_iff₀ hpR, add_mul, div_mul_cancel₀ _ hpR.ne']
  have hle : (d : ℝ) ≤ p := by exact_mod_cast (Nat.sub_le p 1)
  nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg s)]

end Erdos361
