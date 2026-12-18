module

public import Erdos361.Certificates.Row3Rank.Checker
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker of the doubled-pair rank bound

The rank condition gives lower bounds for a single rank by repeating it and
for two ranks by pairing them. A passing index bounds the unpaired widths by its arities and the
paired widths by averaging over the reflection `j ↦ Q₀ - j`.

For large indices, the knots bound the integral expression on every cell.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Rank

open scoped BigOperators

/-- The rank claim in the hypotheses of the rank bound, with `ℓ₀ = 11099/20000`. -/
def RankBound (e ν : ℕ) (lam : ℕ → ℚ) : Prop :=
  ∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
    (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
    11099 / 20000 ≤ ∑ i, lam (js i)

/-- A word of `k` copies of a rank gives a lower bound for its scale. -/
theorem rank_copies {e ν : ℕ} {lam : ℕ → ℚ} (hrank : RankBound e ν lam) {k j : ℕ}
    (hj : 1 ≤ j) (hjν : j ≤ ν)
    (h : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ k * (j * d / e)) :
    11099 / 20000 ≤ (k : ℚ) * lam j := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.nsmul_eq_mul] using
    hrank k (fun _ => j) (fun _ => ⟨hj, hjν⟩) (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using h)

/-- A word of two ranks gives a lower bound for the sum of their scales. -/
theorem rank_pair {e ν : ℕ} {lam : ℕ → ℚ} (hrank : RankBound e ν lam) {j j' : ℕ}
    (hj : 1 ≤ j) (hjν : j ≤ ν) (hj' : 1 ≤ j') (hj'ν : j' ≤ ν)
    (h : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ j * d / e + j' * d / e) :
    (11099 : ℚ) / 20000 ≤ lam j + lam j' := by
  let js : Fin 2 → ℕ := fun i => if i = 0 then j else j'
  simpa [js, Fin.sum_univ_two] using
    hrank 2 js (fun i => by
      dsimp [js]
      split
      · exact ⟨hj, hjν⟩
      · exact ⟨hj', hj'ν⟩) (by
      simpa [js, Fin.sum_univ_two] using h)

/-- The reflection `j ↦ q - j` permutes the paired ranks, whose mean scale is at least
`ℓ₀/2 = 11099/40000`. -/
theorem sum_paired {ν q : ℕ} (lam : ℕ → ℚ) (hq : ν < q)
    (hpair : ∀ j j', 1 ≤ j → j ≤ ν → 1 ≤ j' → j' ≤ ν → j + j' = q →
      (11099 : ℚ) / 20000 ≤ lam j + lam j') :
    (∑ j ∈ Finset.Icc (q - ν) ν, ((67 : ℚ) / 220 - lam j)) ≤
      (↑(2 * ν + 1 - q) : ℚ) * (67 / 220 - 11099 / 40000) := by
  let I := Finset.Icc (q - ν) ν
  let w : ℕ → ℚ := fun j => 67 / 220 - lam j
  have hmem (j : ℕ) (hj : j ∈ I) : q - j ∈ I := by
    have h := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinv (j : ℕ) (hj : j ∈ I) : q - (q - j) = j := by
    have h := (Finset.mem_Icc.mp hj).2
    omega
  have hsum : ∑ j ∈ I, w (q - j) = ∑ j ∈ I, w j :=
    Finset.sum_nbij' (q - ·) (q - ·) hmem hmem hinv hinv (fun _ _ => rfl)
  have h := Finset.sum_le_sum (s := I) (g := fun _ => (2 : ℚ) * (67 / 220 - 11099 / 40000))
    (f := fun j => w j + w (q - j)) fun j hj => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
      have hp := hpair j (q - j) (by omega) hhi (by omega) (by omega) (by omega)
      dsimp [w]
      linarith
  have hcard : I.card = 2 * ν + 1 - q := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, hcard, nsmul_eq_mul] at h
  change (∑ j ∈ I, w j) ≤ _
  linarith

/-- Split the ranks at the last unpaired rank, and bound the paired count by `q - 1 - 2m`. -/
theorem sum_split {ν q : ℕ} (lam : ℕ → ℚ) (hq : ν < q)
    (hpair : ∀ j j', 1 ≤ j → j ≤ ν → 1 ≤ j' → j' ≤ ν → j + j' = q →
      (11099 : ℚ) / 20000 ≤ lam j + lam j') :
    let m := min ν (q - ν - 1)
    2 * m + 1 ≤ q ∧
      (∑ j ∈ Finset.Icc 1 ν, ((67 : ℚ) / 220 - lam j)) ≤
        (∑ j ∈ Finset.Icc 1 m, ((67 : ℚ) / 220 - lam j)) +
          (↑(q - 1 - 2 * m) : ℚ) * (67 / 220 - 11099 / 40000) := by
  dsimp only
  by_cases h : ν ≤ q - ν - 1
  · rw [min_eq_left h]
    refine ⟨by omega, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by norm_num))⟩
  · rw [min_eq_right (by omega)]
    refine ⟨by omega, ?_⟩
    have hu : Finset.Icc 1 (q - ν - 1) ∪ Finset.Icc (q - ν) ν = Finset.Icc 1 ν := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hd : Disjoint (Finset.Icc 1 (q - ν - 1)) (Finset.Icc (q - ν) ν) :=
      Finset.disjoint_left.mpr fun j hj hj' => by
        have := (Finset.mem_Icc.mp hj).2
        have := (Finset.mem_Icc.mp hj').1
        omega
    rw [← hu, Finset.sum_union hd]
    have hp := sum_paired lam hq hpair
    rw [show 2 * ν + 1 - q = q - 1 - 2 * (q - ν - 1) by omega] at hp
    exact add_le_add (le_refl _) hp

namespace Kernel

/-- The list of divisors contains every divisor in the rank claim. -/
theorem mem_divisors {e d : ℕ} (he : 0 < e) (hd : 1 < d) (hde : d ∣ e) (hdM : ¬ d ∣ 15015) :
    d ∈ divisors e := by
  have hle := Nat.le_of_dvd he hde
  simp only [divisors, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Nat.beq_eq,
    Bool.not_eq_true', Nat.dvd_iff_mod_eq_zero, Nat.sub_eq] at *
  exact ⟨⟨by omega, by omega⟩, hde, beq_eq_false_iff_ne.mpr hdM⟩

/-- The natural-number height test agrees with the height in the rank claim. -/
theorem height_eq (e d : ℕ) :
    height e d = if d = e then (e + 1) / 2 else (d - 1) / 2 := by
  rw [height, cond_beq]
  rfl

/-- A passing pair test gives the divisor inequalities for any two ranks with the specified sum. -/
theorem pairsOK_sound {e h q : ℕ} (he : 0 < e)
    (hp : pairsOK e (divisors e) h q = true)
    {j j' : ℕ} (hj : j ≤ h) (hj' : j' ≤ h) (hjj' : j + j' = q) :
    ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ j * d / e + j' * d / e := by
  intro d hd hde hdM
  have hm : j ∈ List.range' (q - h) (2 * h + 1 - q) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hjp := List.all_eq_true.mp hp j hm
  have hdp := List.all_eq_true.mp hjp d (mem_divisors he hd hde hdM)
  change Nat.ble (height e d) (j * d / e + (q - j) * d / e) = true at hdp
  rwa [Nat.ble_eq, height_eq, show q - j = j' by omega] at hdp

/-- Every entry in a passing list is zero or passes the copies test for its rank. -/
theorem aritiesOK_sound {e : ℕ} {D : List ℕ} {j : ℕ} {ks : List ℕ}
    (h : aritiesOK e D j ks = true) {i : ℕ} (hi : i < ks.length) :
    ks[i] = 0 ∨ copies e D ks[i] (j + i) = true := by
  induction ks generalizing j i with
  | nil => simp at hi
  | cons k ks ih =>
    simp only [aritiesOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa only [List.getElem_cons_succ, Nat.succ_add, Nat.add_succ] using
        ih h.2 (show i < ks.length by simpa using hi)

/-- A passing copies test gives the divisor inequalities for that repeated rank. -/
theorem copies_sound {e k j : ℕ} (he : 0 < e)
    (h : copies e (divisors e) k j = true) :
    ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ k * (j * d / e) := by
  intro d hd hde hdM
  have hdp := List.all_eq_true.mp h d (mem_divisors he hd hde hdM)
  change Nat.ble (height e d) (k * (j * d / e)) = true at hdp
  rwa [Nat.ble_eq, height_eq] at hdp

/-- A passing list bounds every eligible prefix, with the starting width added. -/
theorem boundsOK_sound {num den e q m acc : ℕ} {ks : List ℕ}
    (h : boundsOK num den e q m acc ks = true) {n : ℕ}
    (hn : n ≤ ks.length) (hq : 2 * (m + n) + 1 ≤ q) :
    boundOK num den e q (m + n) (acc + ((ks.take n).map width).sum) = true := by
  induction ks generalizing m acc n with
  | nil =>
    have : n = 0 := by simpa using hn
    subst n
    simp only [boundsOK, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at h
    simpa using h.resolve_left (by omega)
  | cons k ks ih =>
    simp only [boundsOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq,
      Nat.mul_eq] at h
    cases n with
    | zero => simpa using h.1.resolve_left (by omega)
    | succ n =>
      simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.succ_add,
        Nat.add_succ, Nat.add_assoc] using
        ih h.2 (show n ≤ ks.length by simpa using hn)
          (show 2 * (m.succ + n) + 1 ≤ q by omega)

/-- The integer bound is the rational bound after multiplying through by the units. -/
theorem boundOK_sound {num den e q m acc : ℕ} (he : 0 < e) (hd : 0 < den)
    (h : boundOK num den e q m acc = true) :
    ((67 / 220 - 1099 / 20000) + (acc : ℚ) / unit +
      (↑(q - 1 - 2 * m) : ℚ) * (67 / 220 - 11099 / 40000)) / e ≤ (num : ℚ) / den := by
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  apply (div_le_div_iff₀ he' hd').mpr
  let p := q - 1 - 2 * m
  unfold boundOK at h
  rw [Nat.ble_eq] at h
  change (138375720 + acc + p * 15007860) * den ≤
    num * (554400000 * e) at h
  have h' : (138375720 + (acc : ℚ) + (p : ℚ) * 15007860) * den ≤
      (num : ℚ) * (554400000 * e) := by
    exact_mod_cast h
  change ((67 / 220 - 1099 / 20000) + (acc : ℚ) / 554400000 +
    (p : ℚ) * (67 / 220 - 11099 / 40000)) * den ≤ (num : ℚ) * e
  linarith only [h']

end Kernel

open Kernel

/-- The width at a rank is bounded by the integer width recorded for its arity. -/
private theorem width_le {e ν k j : ℕ} {lam : ℕ → ℚ} (he : 0 < e)
    (hrank : RankBound e ν lam) (hj : 1 ≤ j) (hjν : j ≤ ν) (ha : 1099 / 20000 ≤ lam j)
    (hk : k = 0 ∨ copies e (divisors e) k j = true) :
    (unit : ℚ) * (67 / 220 - lam j) ≤ (width k : ℚ) := by
  by_cases hk₀ : k = 0
  · subst k
    change (554400000 : ℚ) * (67 / 220 - lam j) ≤ 138375720
    linarith
  · have hc := rank_copies hrank hj hjν (copies_sound he (hk.resolve_left hk₀))
    have hk' : (0 : ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
    have hdiv : (↑(l0U / k) : ℚ) * (k : ℚ) ≤ 307664280 := by
      exact_mod_cast Nat.div_mul_le_self l0U k
    have hle : (↑(l0U / k) : ℚ) ≤ 554400000 * lam j := by
      apply le_of_mul_le_mul_right _ hk'
      calc (↑(l0U / k) : ℚ) * (k : ℚ) ≤ 307664280 := hdiv
        _ = (554400000 : ℚ) * (11099 / 20000) := by norm_num
        _ ≤ 554400000 * lam j * k := by
          rw [mul_assoc, mul_comm (lam j) (k : ℚ)]
          exact mul_le_mul_of_nonneg_left hc (by norm_num)
    rw [width, cond_beq, ite_eq_right hk₀]
    have hwidth : (sU : ℚ) - (↑(l0U / k) : ℚ) ≤ (↑(sU - l0U / k) : ℚ) := by
      by_cases hs : l0U / k ≤ sU
      · rw [Nat.cast_sub hs]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hs), Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hs))
    apply le_trans _ hwidth
    change (554400000 : ℚ) * (67 / 220 - lam j) ≤ 168840000 - (↑(l0U / k) : ℚ)
    linarith

/-- The sum over the first ranks is bounded by the sum of the corresponding entry widths. -/
private theorem prefix_le {e ν : ℕ} {lam : ℕ → ℚ} {ks : List ℕ} (he : 0 < e)
    (hrank : RankBound e ν lam) (ha : ∀ j, 1 ≤ j → j ≤ ν → 1099 / 20000 ≤ lam j)
    (hk : aritiesOK e (divisors e) 1 ks = true) {m : ℕ} (hm : m ≤ ν) (hl : m ≤ ks.length) :
    (unit : ℚ) * (∑ j ∈ Finset.Icc 1 m, (67 / 220 - lam j)) ≤
      (↑(((ks.take m).map width).sum) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < ks.length := by omega
    have htake : ks.take (m + 1) = ks.take m ++ [ks[m]] := (List.take_concat_get' ks m hm').symm
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have h := width_le he hrank (j := m + 1) (by omega) hm (ha _ (by omega) hm)
      (by simpa only [Nat.add_comm 1 m] using aritiesOK_sound hk hm')
    rw [htake, hIcc, Finset.sum_insert hnot, mul_add]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero, Nat.cast_add]
    exact (add_le_add h (ih (by omega) (by omega))).trans_eq (add_comm _ _)

/-- A passing index bounds the objective for every choice of ranks and scales at that index. -/
theorem indexOK_sound {num den : ℕ} {r : Index} (hr : indexOK num den r = true)
    (he : 0 < r.e) (hd : 0 < den) {ν : ℕ} {lam : ℕ → ℚ} (hν : 2 * ν + 1 ≤ r.e)
    (ha : ∀ j, 1 ≤ j → j ≤ ν → 1099 / 20000 ≤ lam j) (hrank : RankBound r.e ν lam) :
    (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / r.e ≤
      (num : ℚ) / den := by
  simp only [indexOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq] at hr
  obtain ⟨⟨⟨⟨hq, hlen⟩, hp⟩, hk⟩, hb⟩ := hr
  change (r.e - 1) / 2 + 1 ≤ r.q0 at hq
  change r.arities.length = (r.e - 1) / 2 at hlen
  have hν' : ν ≤ (r.e - 1) / 2 := by omega
  have hsplit := sum_split lam (show ν < r.q0 by omega) fun j j' hj hjν hj' hj'ν hsum =>
    rank_pair hrank hj hjν hj' hj'ν
      (pairsOK_sound he hp (hjν.trans hν') (hj'ν.trans hν') hsum)
  let m := min ν (r.q0 - ν - 1)
  change 2 * m + 1 ≤ r.q0 ∧ _ at hsplit
  have hm : m ≤ ν := min_le_left _ _
  have hml : m ≤ r.arities.length := by omega
  have hu : (0 : ℚ) < unit := by norm_num [unit]
  have hw : (∑ j ∈ Finset.Icc 1 m, ((67 : ℚ) / 220 - lam j)) ≤
      (↑(((r.arities.take m).map width).sum) : ℚ) / unit := by
    apply (le_div_iff₀ hu).mpr
    rw [mul_comm]
    exact prefix_le he hrank ha hk hm hml
  have hc := boundsOK_sound hb hml (by simpa only [Nat.zero_add] using hsplit.1)
  simp only [Nat.zero_add] at hc
  have hbound := boundOK_sound he hd hc
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hbound
  rw [add_assoc]
  exact add_le_add (le_refl _) (hsplit.2.trans (add_le_add hw (le_refl _)))

/-- The integral of the increments of `G` above its initial value `a₀ = 1099/20000`. -/
def hingeSum (z : ℚ) : ℚ :=
  (Kernel.steps.map fun p : ℕ × ℕ =>
    ((p.2 : ℚ) / 4514400000) * max 0 (z - p.1 / (Kernel.knotUnit : ℚ))).sum

/-- The step-integral bound `F` of the large indices `e ≥ 513`. -/
def rankBound (z : ℚ) : ℚ :=
  (67 / 220 - 1099 / 20000) / 513 + z * (67 / 220 - 1099 / 20000) - hingeSum z +
    (5 / 9 - 2 * z) * (67 / 220 - 11099 / 40000)

/-- The integral, written with the rational thresholds and increments of `G`. -/
theorem hingeSum_eq (z : ℚ) :
    hingeSum z = 2307 / 160000 * max 0 (z - 1 / 9) + 11099 / 480000 * max 0 (z - 2 / 17) +
      11099 / 600000 * max 0 (z - 3 / 23) + 11099 / 400000 * max 0 (z - 3 / 19) +
      11099 / 240000 * max 0 (z - 2 / 9) + 11099 / 120000 * max 0 (z - 5 / 19) := by
  norm_num [hingeSum, Kernel.steps, Kernel.knotUnit]
  ring

private theorem cast_scaledHinges (x : ℕ) (ps : List (ℕ × ℕ)) :
    (133722 * 4514400000 : ℚ) *
        (ps.map fun p : ℕ × ℕ =>
          ((p.2 : ℚ) / 4514400000) * max 0 ((x : ℚ) / 133722 - p.1 / 133722)).sum =
      (Kernel.hinges x ps : ℚ) := by
  induction ps with
  | nil => simp [Kernel.hinges]
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, mul_add, ih, Kernel.hinges, Nat.add_eq, Nat.mul_eq,
      Nat.sub_eq]
    push_cast
    rcases le_total p.1 x with h | h
    · have hq : (p.1 : ℚ) ≤ x := by exact_mod_cast h
      rw [Nat.cast_sub h, max_eq_right (by linarith : 0 ≤ (x : ℚ) / 133722 - p.1 / 133722)]
      ring
    · have hq : (x : ℚ) ≤ p.1 := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h,
        max_eq_left (by linarith : (x : ℚ) / 133722 - p.1 / 133722 ≤ 0)]
      simp

private theorem knotOK_sound {num x : ℕ} (h : Kernel.knotOK num x = true) :
    rankBound ((x : ℚ) / Kernel.knotUnit) ≤ (num : ℚ) / 4514400000 := by
  unfold Kernel.knotOK at h
  simp only [Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Kernel.knotUnit] at h
  have hq :
      (293712349680 : ℚ) + x * 1126773720 + 74290 * 122206860 ≤
        133722 * num + (2 * x * 122206860 + Kernel.hinges x Kernel.steps) := by
    exact_mod_cast h
  have heq :
      (133722 * 4514400000 : ℚ) * rankBound ((x : ℚ) / Kernel.knotUnit) =
        293712349680 + x * 1126773720 + 74290 * 122206860 -
          (2 * x * 122206860 + Kernel.hinges x Kernel.steps) := by
    simp only [rankBound, hingeSum, Kernel.knotUnit, Nat.cast_ofNat]
    linear_combination -(cast_scaledHinges x Kernel.steps)
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4514400000),
    ← mul_le_mul_iff_right₀ (by norm_num : (0 : ℚ) < 133722)]
  linarith only [hq, heq]

private theorem hinges_interpolate {lo hi z t : ℚ} {ps : List (ℕ × ℕ)}
    (hlo : lo ≤ z) (hhi : z ≤ hi) (hz : z = (1 - t) * lo + t * hi)
    (hs : ∀ p ∈ ps,
      (p.1 : ℚ) / Kernel.knotUnit ≤ lo ∨ hi ≤ (p.1 : ℚ) / Kernel.knotUnit) :
    let f (v : ℚ) := (ps.map fun p : ℕ × ℕ =>
      ((p.2 : ℚ) / 4514400000) * max 0 (v - p.1 / (Kernel.knotUnit : ℚ))).sum
    f z = (1 - t) * f lo + t * f hi := by
  dsimp only
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))]
    have h :
        max 0 (z - p.1 / (Kernel.knotUnit : ℚ)) =
          (1 - t) * max 0 (lo - p.1 / (Kernel.knotUnit : ℚ)) +
            t * max 0 (hi - p.1 / (Kernel.knotUnit : ℚ)) := by
      rcases hs p List.mem_cons_self with hp | hp
      · rw [max_eq_right (sub_nonneg.mpr (hp.trans hlo)), max_eq_right (sub_nonneg.mpr hp),
          max_eq_right (sub_nonneg.mpr (hp.trans (hlo.trans hhi))), hz]
        ring
      · simp only [max_eq_left (sub_nonpos.mpr (hhi.trans hp)),
          max_eq_left (sub_nonpos.mpr (hlo.trans (hhi.trans hp))),
          max_eq_left (sub_nonpos.mpr hp), mul_zero, add_zero]
    rw [h]
    ring

private theorem cellOK_sound {num lo hi : ℕ} {z : ℚ}
    (hc : Kernel.cellOK lo hi = true) (hlo : (lo : ℚ) / Kernel.knotUnit ≤ z)
    (hhi : z ≤ (hi : ℚ) / Kernel.knotUnit) (hkl : Kernel.knotOK num lo = true)
    (hkr : Kernel.knotOK num hi = true) : rankBound z ≤ (num : ℚ) / 4514400000 := by
  simp only [Kernel.cellOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq] at hc
  let l : ℚ := (lo : ℚ) / Kernel.knotUnit
  let r : ℚ := (hi : ℚ) / Kernel.knotUnit
  have hZ : (0 : ℚ) < Kernel.knotUnit := by norm_num [Kernel.knotUnit]
  have hlr : l < r := (div_lt_div_iff_of_pos_right hZ).mpr (by exact_mod_cast hc.1)
  let t := (z - l) / (r - l)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hlr.le)
  have ht1 : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hlr)).mpr (by linarith)
  have hz : z = (1 - t) * l + t * r := by
    have heq := div_mul_cancel₀ (z - l) (ne_of_gt (sub_pos.mpr hlr))
    change t * (r - l) = z - l at heq
    linarith only [heq]
  have hs : ∀ p ∈ Kernel.steps, (p.1 : ℚ) / Kernel.knotUnit ≤ l ∨
      r ≤ (p.1 : ℚ) / Kernel.knotUnit := by
    intro p hp
    rcases hc.2 p hp with h | h
    · exact Or.inl (div_le_div_of_nonneg_right (by exact_mod_cast h) hZ.le)
    · exact Or.inr (div_le_div_of_nonneg_right (by exact_mod_cast h) hZ.le)
  have hh : hingeSum z = (1 - t) * hingeSum l + t * hingeSum r :=
    hinges_interpolate hlo hhi hz hs
  have hF : rankBound z = (1 - t) * rankBound l + t * rankBound r := by
    unfold rankBound
    rw [hh, hz]
    ring
  rw [hF]
  calc
    _ ≤ (1 - t) * ((num : ℚ) / 4514400000) + t * ((num : ℚ) / 4514400000) :=
      add_le_add (mul_le_mul_of_nonneg_left (knotOK_sound hkl) (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left (knotOK_sound hkr) ht0)
    _ = _ := by ring

private theorem first_knotOK {num x : ℕ} {ks : List ℕ}
    (h : Kernel.cellsOK num (x :: ks) = true) : Kernel.knotOK num x = true := by
  cases ks <;> simp only [Kernel.cellsOK, Bool.and_eq_true] at h
  · exact h.1
  · exact h.1.1

private theorem cellsOK_sound {num x : ℕ} {ks : List ℕ} {z : ℚ}
    (h : Kernel.cellsOK num (x :: ks) = true) (hx : (x : ℚ) / Kernel.knotUnit ≤ z)
    (hz : z ≤ 5 / 18) : rankBound z ≤ (num : ℚ) / 4514400000 := by
  induction ks generalizing x with
  | nil =>
    simp only [Kernel.cellsOK, Bool.and_eq_true] at h
    have hx' : (x : ℚ) / Kernel.knotUnit = 5 / 18 := by
      rw [Nat.eq_of_beq_eq_true h.2]
      norm_num [Kernel.knotEnd, Kernel.knotUnit]
    rw [← hx'] at hz
    rw [le_antisymm hz hx]
    exact knotOK_sound h.1
  | cons y ys ih =>
    simp only [Kernel.cellsOK, Bool.and_eq_true] at h
    by_cases hy : z ≤ (y : ℚ) / Kernel.knotUnit
    · exact cellOK_sound h.1.2 hx hy h.1.1 (first_knotOK h.2)
    · exact ih h.2 (le_of_not_ge hy)

/-- The cells of a passing knot list bound `F` on `[0, 5/18]`. -/
theorem knotsOK_sound {num : ℕ} {ks : List ℕ} (h : knotsOK num ks = true)
    {z : ℚ} (h₀ : 0 ≤ z) (hz : z ≤ 5 / 18) : rankBound z ≤ (num : ℚ) / 4514400000 := by
  cases ks with
  | nil => simp [knotsOK] at h
  | cons x xs =>
    simp only [knotsOK, List.headD_cons, Bool.and_eq_true] at h
    obtain ⟨hx, hc⟩ := h
    have heq : x = 0 := Nat.eq_of_beq_eq_true hx
    subst x
    apply cellsOK_sound hc _ hz
    simpa using h₀

end Erdos361.Certificates.Row3Rank
