module

public import Erdos361.UpperBound.General.Rank
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-! # Aggregation and admissibility for half-support ranks -/

@[expose] public section

open scoped BigOperators

namespace Erdos361

/-- The first ranks that have no partner at total rank `Q` in the occupied prefix. -/
def unpairedRankCount (ν Q : ℕ) : ℕ := min ν (Q - ν - 1)

/-- **Combining rank bounds.** Individual rank bounds on the unpaired segment and pair bounds on
the remaining ranks give the mass envelope. The zero label has a separate width. -/
theorem labelMass_le_rankEnvelope {e ν Q : ℕ} {P s a₀ ell : ℝ} (lam lower : ℕ → ℝ)
    (hQ : ν + 1 ≤ Q) (hbase : ∀ j ∈ Finset.Icc 1 ν, a₀ ≤ lam j)
    (hsingle : ∀ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), lower j ≤ lam j)
    (hpair : ∀ j ∈ Finset.Icc 1 ν, ∀ j' ∈ Finset.Icc 1 ν, j + j' = Q → ell ≤ lam j + lam j')
    (hmass : (e : ℝ) * P ≤ s - a₀ + ∑ j ∈ Finset.Icc 1 ν, (s - lam j)) :
    (e : ℝ) * P ≤ s - a₀ + ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), (s - max a₀ (lower j)) +
        ((ν - unpairedRankCount ν Q : ℕ) : ℝ) * (s - max a₀ (ell / 2)) := by
  let m := unpairedRankCount ν Q
  let I := Finset.Ioc m ν
  have hm : m ≤ ν := min_le_left _ _
  have hI (j : ℕ) (hj : j ∈ I) : Q - j ∈ I := by
    have hj' := Finset.mem_Ioc.mp hj
    have hmlt : m < ν := hj'.1.trans_le hj'.2
    have hmEq : m = Q - ν - 1 := by
      dsimp [m, unpairedRankCount] at hmlt ⊢
      have hle : Q - ν - 1 ≤ ν := by
        by_contra! h
        rw [min_eq_left h.le] at hmlt
        omega
      exact min_eq_right hle
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hreflect : ∑ j ∈ I, lam (Q - j) = ∑ j ∈ I, lam j := by
    apply Finset.sum_bij (fun j _ => Q - j) (fun j hj => hI j hj)
    · intro j hj j' hj' heq
      have h₁ := (Finset.mem_Ioc.mp hj).2
      have h₂ := (Finset.mem_Ioc.mp hj').2
      omega
    · intro j hj
      have hj' := (Finset.mem_Ioc.mp hj).2
      exact ⟨Q - j, hI j hj, by omega⟩
    · intro j hj
      rfl
  have hIsub : I ⊆ Finset.Icc 1 ν := fun j hj => by
    have hj' := Finset.mem_Ioc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩
  have hcount : I.card = ν - m := Nat.card_Ioc _ _
  have hsumBase := Finset.sum_le_sum (s := I) fun j hj => hbase j (hIsub hj)
  have hsumPair := Finset.sum_le_sum (s := I) fun j hj => hpair j (hIsub hj) (Q - j)
    (hIsub (hI j hj)) (by have := (Finset.mem_Ioc.mp hj).2; omega)
  rw [Finset.sum_add_distrib, hreflect] at hsumPair
  simp only [Finset.sum_const, nsmul_eq_mul, hcount] at hsumBase hsumPair
  have hpaired : ∑ j ∈ I, (s - lam j) ≤ ((ν - m : ℕ) : ℝ) * (s - max a₀ (ell / 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcount, mul_sub]
    apply sub_le_sub_left
    rcases le_total a₀ (ell / 2) with hle | hle
    · rw [max_eq_right hle]
      linarith
    · rwa [max_eq_left hle]
  have hunpaired : ∑ j ∈ Finset.Icc 1 m, (s - lam j) ≤
      ∑ j ∈ Finset.Icc 1 m, (s - max a₀ (lower j)) := Finset.sum_le_sum fun j hj => by
    have hj' := Finset.mem_Icc.mp hj
    exact sub_le_sub_left (max_le (hbase j (Finset.mem_Icc.mpr ⟨hj'.1, hj'.2.trans hm⟩))
      (hsingle j hj)) _
  have hunion : Finset.Icc 1 m ∪ I = Finset.Icc 1 ν := by
    ext j
    simp only [I, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega

  have hdisj : Disjoint (Finset.Icc 1 m) I := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact (not_le_of_gt (Finset.mem_Ioc.mp hj').1) (Finset.mem_Icc.mp hj).2
  rw [← hunion, Finset.sum_union hdisj] at hmass
  exact hmass.trans (by linarith only [hunpaired, hpaired])

/-- **Coefficients.** Given the integral bound for the unpaired sum, normalize the zero-class
width and paired contribution to get the large-order envelope. -/
theorem labelMass_le_integralRankEnvelope {e E₀ ν Q : ℕ} {P s a₀ ell β integral unpaired : ℝ}
    (hE₀ : 0 < E₀) (hE : E₀ ≤ e) (hQ : ν + 1 ≤ Q) (hβ : (Q : ℝ) - 1 ≤ β * e)
    (hbase : a₀ ≤ ell / 2) (hcutoff : ell / 2 ≤ s)
    (hintegral : unpaired / e ≤ integral)
    (hmass : (e : ℝ) * P ≤ s - a₀ + unpaired +
      ((ν - unpairedRankCount ν Q : ℕ) : ℝ) * (s - ell / 2)) :
    let z := (unpairedRankCount ν Q : ℝ) / e
    0 ≤ z ∧ z ≤ β / 2 ∧ P ≤ (s - a₀) / E₀ + integral + (β - 2 * z) * (s - ell / 2) := by
  let m := unpairedRankCount ν Q
  let z := (m : ℝ) / e
  have hm : m ≤ ν := min_le_left _ _
  have hm' : m ≤ Q - ν - 1 := min_le_right _ _
  have he : (0 : ℝ) < e := by exact_mod_cast hE₀.trans_le hE
  have he₀ : (0 : ℝ) < E₀ := by exact_mod_cast hE₀
  have hsum : (ν : ℝ) + m + 1 ≤ Q := by
    exact_mod_cast (by omega : ν + m + 1 ≤ Q)
  have hmν : (m : ℝ) ≤ ν := by exact_mod_cast hm
  have hz : z * e = m := div_mul_cancel₀ _ he.ne'
  have hzle : z ≤ β / 2 := by
    change (m : ℝ) / e ≤ β / 2
    rw [div_le_iff₀ he]
    nlinarith only [hβ, hsum, hmν]
  have hpaired : ((ν - m : ℕ) : ℝ) / e ≤ β - 2 * z := by
    rw [div_le_iff₀ he, Nat.cast_sub hm, sub_mul, mul_assoc, hz]
    linarith only [hβ, hsum]
  refine ⟨div_nonneg (Nat.cast_nonneg m) he.le, hzle, ?_⟩
  have hzero : (s - a₀) / e ≤ (s - a₀) / E₀ :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr (hbase.trans hcutoff)) he₀ (by exact_mod_cast hE)
  have hpaired' := mul_le_mul_of_nonneg_right hpaired (sub_nonneg.mpr hcutoff)
  have hdiv := div_le_div_of_nonneg_right hmass he.le
  change (e : ℝ) * P / e ≤ (s - a₀ + unpaired + ((ν - m : ℕ) : ℝ) * (s - ell / 2)) / e at hdiv
  rw [mul_comm (e : ℝ) P, mul_div_cancel_right₀ _ he.ne', add_div, add_div,
    mul_comm ((ν - m : ℕ) : ℝ), mul_div_assoc, mul_comm (s - ell / 2)] at hdiv
  linarith only [hdiv, hzero, hintegral, hpaired']

/-- A repeat arity passes an order test when its ceiling threshold fits the normalized rank.
The comparison is stated with integers by cross-multiplication. -/
theorem halfSupportRank_le_repeat_of_threshold {e d j k : ℕ} (he : 0 < e) (hk : 0 < k)
    (h : e * ((halfSupportRank e d + k - 1) / k) ≤ j * d) :
    halfSupportRank e d ≤ k * (j * d / e) := by
  have hfloor : (halfSupportRank e d + k - 1) / k ≤ j * d / e :=
    (Nat.le_div_iff_mul_le he).mpr (by simpa only [Nat.mul_comm] using h)
  have hsplit := Nat.div_add_mod (halfSupportRank e d + k - 1) k
  have hrem := Nat.mod_lt (halfSupportRank e d + k - 1) hk
  have hceil : halfSupportRank e d ≤ k * ((halfSupportRank e d + k - 1) / k) := by omega
  exact hceil.trans (Nat.mul_le_mul_left _ hfloor)

/-- A pair of ranks passes an order test when their combined quotient budget covers the rank
plus the possible loss of one from taking the two floors separately. -/
theorem halfSupportRank_le_pair_of_threshold {e d i j : ℕ} (he : 0 < e)
    (h : e * (halfSupportRank e d + 1) ≤ (i + j) * d) :
    halfSupportRank e d ≤ i * d / e + j * d / e := by
  have hfloor : halfSupportRank e d + 1 ≤ (i + j) * d / e :=
    (Nat.le_div_iff_mul_le he).mpr (by simpa only [Nat.mul_comm] using h)
  rw [Nat.add_mul] at hfloor
  have := Nat.add_div_le_div_add_div_add_one (i * d) (j * d) e
  omega

/-- A total rank of at least `5e/9` passes at every tested divisor at least nine. In a class
that forces all smaller odd divisors, this gives the large-order paired-rank choice. -/
theorem halfSupportRank_le_pair_of_fiveNinths {e d i j : ℕ} (he : 0 < e) (hd : 9 ≤ d)
    (hshare : 5 * e ≤ 9 * (i + j)) : halfSupportRank e d ≤ i * d / e + j * d / e := by
  by_cases htop : d = e
  · subst d
    have hi : i * e / e = i := by rw [Nat.mul_comm, Nat.mul_div_cancel_left _ he]
    have hj : j * e / e = j := by rw [Nat.mul_comm, Nat.mul_div_cancel_left _ he]
    rw [halfSupportRank, ite_eq_left rfl, hi, hj]
    omega
  · have hneed : 9 * (halfSupportRank e d + 1) ≤ 5 * d := by
      rw [halfSupportRank, ite_eq_right htop]
      omega
    apply halfSupportRank_le_pair_of_threshold he
    have hscaled : 9 * (e * (halfSupportRank e d + 1)) ≤ 9 * ((i + j) * d) := calc
      _ = e * (9 * (halfSupportRank e d + 1)) := by ac_rfl
      _ ≤ e * (5 * d) := Nat.mul_le_mul_left e hneed
      _ = (5 * e) * d := by ac_rfl
      _ ≤ (9 * (i + j)) * d := Nat.mul_le_mul_right d hshare
      _ = _ := by ac_rfl
    omega

/-- On a class divisible by `105`, the rounded-up `5e/9` total passes every divisor with
nonzero target label of an odd order. -/
theorem halfSupportRank_le_pair_of_105_dvd {e d i j n : ℕ} (he : 0 < e) (heOdd : Odd e)
    (h105 : 105 ∣ n) (hd : 1 < d) (hde : d ∣ e) (hdn : ¬ d ∣ n)
    (hpair : i + j = (5 * e + 8) / 9) : halfSupportRank e d ≤ i * d / e + j * d / e := by
  have hd₉ : 9 ≤ d := by
    by_contra! hsmall
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat heOdd hde
    have hcases : d = 3 ∨ d = 5 ∨ d = 7 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hdn ((by decide : 3 ∣ 105).trans h105)
    · exact hdn ((by decide : 5 ∣ 105).trans h105)
    · exact hdn ((by decide : 7 ∣ 105).trans h105)
  apply halfSupportRank_le_pair_of_fiveNinths he hd₉
  have hsplit := Nat.div_add_mod (5 * e + 8) 9
  have hrem := Nat.mod_lt (5 * e + 8) (by decide : 0 < 9)
  omega

end Erdos361
