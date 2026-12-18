module

public import Erdos361.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lower bounds from clipped reciprocal intervals -/

@[expose] public section

namespace Erdos361

/-- Integer points kept from the open interval with label `j`. The upper endpoint
is rounded down and shifted inward by one, which also permits clipping at `s n`. -/
noncomputable def clippedSeedBand (k j n : ℕ) (s : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊(j : ℝ) / (k + 1 : ℕ) * n⌋₊ (⌊min s ((j : ℝ) / k) * n⌋₊ - 1)

/-- The union of the first `k` clipped reciprocal intervals. -/
noncomputable def clippedSeed (k n : ℕ) (s : ℝ) : Finset ℕ :=
  (Finset.Icc 1 k).biUnion fun j => clippedSeedBand k j n s

private theorem band_bounds {k j n x : ℕ} {s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hx : x ∈ clippedSeedBand k j n s) :
    k * x < j * n ∧ j * n < (k + 1) * x ∧ x ∈ Finset.Icc 1 ⌊s * n⌋₊ := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hx
  have hpos : 0 < x := by omega
  have hupperNat : x < ⌊min s ((j : ℝ) / k) * n⌋₊ := by omega
  have hy : (x : ℝ) < min s ((j : ℝ) / k) * n :=
    (Nat.cast_lt.mpr hupperNat).trans_le <| Nat.floor_le (mul_nonneg (le_min hs (by positivity))
      (Nat.cast_nonneg n))
  have hxj := hy.trans_le <| mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg n)
  have hjx : (j : ℝ) / (k + 1 : ℕ) * n < x := (Nat.floor_lt (by positivity)).mp hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hks : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [div_mul_eq_mul_div] at hxj hjx
  refine ⟨?_, ?_, Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor <| hy.le.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n))⟩⟩
  · exact_mod_cast (show (k : ℝ) * x < j * n by simpa [mul_comm] using (lt_div_iff₀ hk').mp hxj)
  · exact_mod_cast (show (j : ℝ) * n < (k + 1 : ℕ) * (x : ℝ) by
      simpa [mul_comm] using (div_lt_iff₀ hks).mp hjx)

/-- The open endpoints force the total interval label of a putative representation
strictly between two successive integers. -/
theorem clippedSeed_avoids {k n : ℕ} {s : ℝ} (hk : 0 < k) (hn : 0 < n) (hs : 0 ≤ s) :
    Avoids (clippedSeed k n s) n := by
  classical
  intro B hB hsum
  have hne : B.Nonempty := by
    by_contra! hempty
    simp [hempty] at hsum
    omega
  let label (x : ℕ) := if h : ∃ j ∈ Finset.Icc 1 k, x ∈ clippedSeedBand k j n s
    then h.choose else 0
  have bounds (x : ℕ) (hx : x ∈ B) :
      k * x < label x * n ∧ label x * n < (k + 1) * x := by
    have h := Finset.mem_biUnion.mp <| Finset.mem_powerset.mp hB hx
    have hb := band_bounds hk hs h.choose_spec.2
    simp only [label, dite_eq_left h]
    exact ⟨hb.1, hb.2.1⟩
  have lo := Finset.sum_lt_sum_of_nonempty hne (fun x hx => (bounds x hx).1)
  have hi := Finset.sum_lt_sum_of_nonempty hne (fun x hx => (bounds x hx).2)
  rw [← Finset.mul_sum, ← Finset.sum_mul, hsum] at lo hi
  have hlo := (Nat.mul_lt_mul_right hn).mp lo
  have hhi := (Nat.mul_lt_mul_right hn).mp hi
  omega

private theorem bands_disjoint {k n : ℕ} {s : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint fun j => clippedSeedBand k j n s := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨hli, hui, _⟩ := band_bounds hk hs hxi
  obtain ⟨hlj, huj, _⟩ := band_bounds hk hs hxj
  have hik := (Finset.mem_Icc.mp hi).2
  have hjk := (Finset.mem_Icc.mp hj).2
  have hnge : x ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hk
    exact hli.le.trans <| Nat.mul_le_mul_right _ hik
  have lt_imp {a b : ℕ} (hab : a < b) (h₁ : k * x < a * n)
      (h₂ : b * n < (k + 1) * x) : False := by
    have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
    rw [Nat.add_mul, one_mul] at h₂
    rw [Nat.succ_mul] at hle
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_imp h hli huj
  · exact lt_imp h hlj hui

private theorem band_card_lower {k j n : ℕ} {s : ℝ} :
    n * max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ)) ≤
      (clippedSeedBand k j n s).card + (2 : ℝ) := by
  let u := min s ((j : ℝ) / k) * n
  let l := (j : ℝ) / (k + 1 : ℕ) * n
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hcount : ⌊u⌋₊ ≤ (clippedSeedBand k j n s).card + ⌊l⌋₊ + 1 := by
    change ⌊u⌋₊ ≤ (Finset.Ioc ⌊l⌋₊ (⌊u⌋₊ - 1)).card + ⌊l⌋₊ + 1
    rw [Nat.card_Ioc]
    omega
  have hreal : (⌊u⌋₊ : ℝ) ≤ (clippedSeedBand k j n s).card + (⌊l⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcount
  rcases le_total (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ)) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    positivity
  · rw [max_eq_right h]
    have hu := Nat.lt_floor_add_one u
    have hl' := Nat.floor_le hl
    dsimp [u, l] at hu hl' hreal
    linarith

/-- Every reciprocal seed gives a lower bound for the actual maximum. The
loss of at most two integer sites per interval is uniform in the target. -/
theorem reciprocalSeed_lower {k n : ℕ} {s : ℝ} (hk : 0 < k) (hn : 0 < n) (hs : 0 ≤ s) :
    n * (∑ j ∈ Finset.Icc 1 k, max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ))) -
      2 * k ≤ (maximumSizeReal s n : ℝ) := by
  classical
  have hsub : clippedSeed k n s ⊆ Finset.Icc 1 ⌊s * n⌋₊ := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact (band_bounds hk hs hj).2.2
  have hmax : (clippedSeed k n s).card ≤ maximumSizeReal s n :=
    Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, clippedSeed_avoids hk hn hs⟩)
  have hcard : (clippedSeed k n s).card = ∑ j ∈ Finset.Icc 1 k, (clippedSeedBand k j n s).card :=
    Finset.card_biUnion <| bands_disjoint hk hs
  have h := Finset.sum_le_sum (s := Finset.Icc 1 k) (fun (j : ℕ) _ =>
    band_card_lower (k := k) (n := n) (j := j) (s := s))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc] at h
  simp only [Nat.add_sub_cancel, nsmul_eq_mul] at h
  have hsum : (∑ j ∈ Finset.Icc 1 k, ((clippedSeedBand k j n s).card : ℝ)) ≤
      maximumSizeReal s n := by exact_mod_cast hcard.ge.trans hmax
  linarith

/-- At a low cutoff the sum of the widths of the seed intervals is strictly
less than half the available length, for every fixed positive seed order. -/
theorem reciprocalSeedScore_lt_half {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    (∑ j ∈ Finset.Icc 1 k, max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ))) < s / 2 := by
  let U (i : ℕ) : ℝ := min s (i / k)
  let A (i : ℕ) : ℝ := max 0 (U i - i / (k + 1 : ℕ))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have bounds (i : ℕ) : 2 * A (i+1) ≤ U (i+1) - U i ∧
      (i = 0 → 2 * A (i+1) < U (i+1) - U i) := by
    change 2 * max 0 _ ≤ _ ∧ _
    by_cases hpos : (i+1 : ℕ) / (k+1 : ℕ) < U (i+1)
    · have hgate : 2 * ((i : ℝ) + 1) < (k : ℝ) + 1 := by
        have hh := (hpos.trans_le (min_le_left ..)).trans_le hs'
        push_cast at hh
        have hhk := (div_lt_iff₀ (show (0 : ℝ) < k + 1 by positivity)).mp hh
        linarith
      have hmid : ((i : ℝ) + 1) / k + i / k < 2 * (((i : ℝ) + 1) / (k + 1)) := by
        field_simp
        nlinarith
      have u₁ : U (i+1) ≤ ((i : ℝ) + 1) / k := by simp [U]
      have u₀ : U i ≤ (i : ℝ) / k := min_le_right ..
      have ha : A (i+1) = U (i+1) - ((i : ℝ) + 1) / (k + 1) := by
        dsimp only [A]
        rw [max_eq_right (sub_nonneg.mpr hpos.le)]
        push_cast
        rfl
      change 2 * A (i+1) ≤ _ ∧ _
      have hstrict : 2 * A (i+1) < U (i+1) - U i := by linarith
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · have ha : A (i+1) = 0 := max_eq_left (sub_nonpos.mpr <| le_of_not_gt hpos)
      have hinc : U i ≤ U (i+1) :=
        min_le_min_left s (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hk'.le)
      change 2 * A (i+1) ≤ _ ∧ _
      rw [ha, mul_zero]
      refine ⟨sub_nonneg.mpr hinc, ?_⟩
      rintro rfl
      simpa [U, min_eq_right hs.le] using (lt_min hs (show (0 : ℝ) < 1 / k by positivity))
  have partialSums (m : ℕ) (hm : 0 < m) : 2 * (∑ j ∈ Finset.Icc 1 m, A j) < U m := by
    induction m with
    | zero => omega
    | succ i ih =>
      by_cases hz : i = 0
      · subst i
        have h := (bounds 0).2 rfl
        simpa [U, min_eq_right hs.le] using h
      · have hset : Finset.Icc 1 (i+1) = insert (i+1) (Finset.Icc 1 i) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : i+1 ∉ Finset.Icc 1 i := by simp
        rw [hset, Finset.sum_insert hnot]
        linarith [ih (Nat.pos_of_ne_zero hz), (bounds i).1]
  have h := (partialSums k hk).trans_le (min_le_left ..)
  change (∑ j ∈ Finset.Icc 1 k, A j) < s / 2
  linarith

private theorem seedGrid_reverse (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 k, f (k + 1 - j) = ∑ j ∈ Finset.Icc 1 k, f j := by
  let r (j : ℕ) := k + 1 - j
  have mem (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : r j ∈ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc, r] at *
    omega
  have inverse (j : ℕ) (hj : j ∈ Finset.Icc 1 k) : r (r j) = j := by
    simp only [Finset.mem_Icc, r] at *
    omega
  exact Finset.sum_nbij' r r mem mem inverse inverse (fun _ _ => rfl)

private theorem seedGrid_shift (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 k, f (j - 1)) = (∑ j ∈ Finset.Icc 1 k, f j) + f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k+1 ∉ Finset.Icc 1 k := by simp
    rw [hset, Finset.sum_insert hnot, Finset.sum_insert hnot, Nat.add_sub_cancel, ih]
    ring

/-- The width of each clipped band is the difference of its two clipped endpoints. -/
theorem reciprocalSeedScore_eq_grid_difference {k : ℕ} (hk : 0 < k) (s : ℝ) :
    (∑ j ∈ Finset.Icc 1 k, max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k + 1 : ℕ))) =
      (∑ j ∈ Finset.Icc 1 k, min s ((j : ℝ) / k)) -
      ∑ j ∈ Finset.Icc 1 k, min s ((j : ℝ) / (k+1 : ℕ)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : (j : ℝ) / (k + 1 : ℕ) ≤ (j : ℝ) / k :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by exact_mod_cast hk)
      (by exact_mod_cast Nat.le_succ k)
  by_cases h : s ≤ (j : ℝ) / (k + 1 : ℕ)
  · rw [min_eq_left (h.trans hjk), min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_min (le_of_not_ge h) hjk))]

/-- Reflection of the reciprocal seed score shifts it by one half minus the
cutoff. This holds at each individual order, including all endpoint ties. -/
theorem reciprocalSeedScore_reflection {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∑ j ∈ Finset.Icc 1 k, max 0 (min (1-s) ((j : ℝ) / k) - (j : ℝ) / (k+1 : ℕ))) =
      1/2 - s + ∑ j ∈ Finset.Icc 1 k, max 0 (min s ((j : ℝ) / k) - (j : ℝ) / (k+1 : ℕ)) := by
  let S := Finset.Icc 1 k
  let J (t : ℝ) := (∑ j ∈ S, min t ((j : ℝ) / k)) - ∑ j ∈ S, min t ((j : ℝ) / (k+1 : ℕ))
  let C := (∑ j ∈ S, (j : ℝ) / k) - ∑ j ∈ S, (j : ℝ) / (k+1 : ℕ)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have add (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : J (1-t) = C - t + J t := by
    have reverse (x : ℝ) : min (1-t) x = x-t+min t (1-x) := by
      simp only [min_def]
      split_ifs <;> linarith
    have complement (d : ℕ) (hd : 0 < d) (j : ℕ) (hj : j ≤ d) :
        1 - (j : ℝ) / d = ((d-j : ℕ) : ℝ) / d := by
      rw [Nat.cast_sub hj, sub_div, div_self (Nat.cast_ne_zero.mpr hd.ne')]
    have h0 : (∑ j ∈ S, min t (1 - (j : ℝ) / k)) = (∑ j ∈ S, min t ((j : ℝ) / k)) - t := calc
      _ = ∑ j ∈ S, min t (((k+1-j-1 : ℕ) : ℝ) / k) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [complement k hk j (Finset.mem_Icc.mp hj).2]
        rw [show k+1-j-1 = k-j by omega]
      _ = ∑ j ∈ S, min t (((j-1 : ℕ) : ℝ) / k) :=
        seedGrid_reverse k (fun j => min t (((j-1 : ℕ) : ℝ) / k))
      _ = _ := by
        have h := seedGrid_shift k (fun j => min t ((j : ℝ) / k))
        simpa [S, div_self hk', min_eq_right ht, min_eq_left ht'] using h
    have h1 : (∑ j ∈ S, min t (1 - (j : ℝ) / (k+1 : ℕ))) = ∑ j ∈ S, min t ((j : ℝ) / (k+1 : ℕ)) := calc
      _ = ∑ j ∈ S, min t (((k+1-j : ℕ) : ℝ) / (k+1 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [complement (k+1) (by omega) j ((Finset.mem_Icc.mp hj).2.trans (Nat.le_succ _))]
      _ = _ := seedGrid_reverse k (fun j => min t ((j : ℝ) / (k+1 : ℕ)))
    dsimp only [J, C]
    simp_rw [reverse, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h0, h1]
    ring
  have hhalf := add (1/2) (by norm_num) (by norm_num)
  norm_num at hhalf
  rw [reciprocalSeedScore_eq_grid_difference hk, reciprocalSeedScore_eq_grid_difference hk]
  change J (1-s) = 1/2-s+J s
  linarith [add s hs hs']

end Erdos361
