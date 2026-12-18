module

public import Erdos361.UpperBound.General.PrimeConductor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality in the partition bound for prime conductors

Take a part d where the excess over the linear cost is least.
Pair each part through d with its complement modulo d and add
copies of d. Summing the resulting partitions shows the least
excess cannot be negative when the total excess is nonpositive.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem rank_part_sum (k : ℕ) :
    ∑ i : Fin k, ((i.val : ℝ) + 1) = (k : ℝ) * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

/-- A pair of parts summing to n modulo d can be completed with copies of d. -/
private theorem rank_pair {n k : ℕ} (v : Fin k → ℝ)
    (hrank : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m → Fin k,
      n ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i))
    (i j l : Fin k) (q : ℕ)
    (h : i.val + 1 + (j.val + 1) + q * (l.val + 1) = n) :
    let z := fun t : Fin k => (n : ℝ) * v t - (t.val + 1 : ℝ)
    0 ≤ z i + z j + q * z l := by
  let w : Fin (q + 2) → Fin k := Fin.cons i (Fin.cons j (fun _ : Fin q => l))
  have hw := hrank (q + 2) (by omega) w (by
    simp [w, Fin.sum_univ_succ]
    omega)
  simp [w, Fin.sum_univ_succ] at hw
  have hr : (i.val : ℝ) + 1 + (j.val + 1) + q * (l.val + 1) = n := by exact_mod_cast h
  dsimp
  nlinarith only [hr, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) n)]

private theorem rank_partition {n k : ℕ} (hn : 2 * k < n) (hk : 0 < k)
    (v : Fin k → ℝ) (hrank : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m → Fin k,
      n ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i))
    (hsum : (n : ℝ) * ∑ i, v i ≤ k * ((k : ℝ) + 1) / 2) :
    (n : ℝ) * v ⟨0, hk⟩ ≤ 1 := by
  let z (i : Fin k) := (n : ℝ) * v i - (i.val + 1 : ℝ)
  have hz : ∑ i, z i ≤ 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, rank_part_sum]
    exact sub_nonpos.mpr hsum
  by_contra! h
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ z
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hj' : z j < 0 := by
    by_contra! h'
    exact hz.not_gt (Finset.sum_pos' (fun i hi => h'.trans (hj i hi))
      ⟨⟨0, hk⟩, Finset.mem_univ _, by simpa [z] using h⟩)
  let d := j.val + 1
  have hd : 0 < d := Nat.succ_pos _
  have hdk : d ≤ k := j.isLt
  let A := Fin.castLEEmb hdk
  let r (i : Fin d) : Fin d := ⟨(n - 2 - i.val) % d, Nat.mod_lt _ hd⟩
  have hres (i : Fin d) : i.val + (r i).val ≡ n - 2 [MOD d] := by
    have h' := (Nat.mod_modEq (n - 2 - i.val) d).add_left i.val
    rwa [Nat.add_sub_of_le (show i.val ≤ n - 2 by omega)] at h'
  have hinv : Function.Involutive r := by
    intro i
    have h' := hres i
    rw [Nat.add_comm i.val] at h'
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ ((hres (r i)).trans h'.symm)).eq_of_lt_of_lt
      (r (r i)).isLt i.isLt)
  let e : Equiv.Perm (Fin d) := ⟨r, r, hinv, hinv⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpair (i : Fin d) : 0 ≤ (d : ℝ) * (z (A i) + z (A (e i))) +
      ((n : ℝ) - 2 * d) * z j := by
    let q := (n - 2 - i.val) / d
    have he : (e i).val + d * q = n - 2 - i.val := Nat.mod_add_div _ _
    have hq : i.val + 1 + ((e i).val + 1) + q * d = n := by rw [mul_comm q]; omega
    have hq' : (n : ℝ) - 2 * d ≤ (q : ℝ) * d := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show n ≤ q * d + 2 * d by omega)
    have hw : 0 ≤ z (A i) + z (A (e i)) + q * z j :=
      rank_pair v hrank (A i) (A (e i)) j q hq
    nlinarith only [mul_nonneg hd'.le hw, mul_le_mul_of_nonpos_right hq' hj'.le]
  have htotal := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hpair i)
  have heq : ∑ i, z (A (e i)) = ∑ i, z (A i) := Equiv.sum_comp e (fun i => z (A i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, heq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_add] at htotal
  have hlow := nonneg_of_mul_nonneg_right htotal hd'
  have hsub : ∑ i, (z (A i) - z j) ≤ ∑ i, (z i - z j) := by
    rw [← Finset.sum_map Finset.univ A (fun i => z i - z j)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i hi _ => sub_nonneg.mpr (hj i hi))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsub
  have hnk : (2 : ℝ) * k < n := by exact_mod_cast hn
  nlinarith only [hlow, hsub, hz, mul_neg_of_pos_of_neg (sub_pos.mpr hnk) hj']

/-- At equality the first rank has cost at most one over p minus one. -/
theorem fourth_thirteen_rank {p k : ℕ}
    (hk : 0 < k) (hn : 2 * k < p - 1) (v : Fin k → ℝ)
    (hrank : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m → Fin k,
      p - 1 ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i))
    (hsum : ∑ i, v i ≤ (primeConductorRankBound p k : ℝ)) :
    ∃ i, ((p : ℝ) - 1) * v i ≤ 1 := by
  have he : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  have hpos : (0 : ℝ) < p - 1 := by rw [← he]; exact_mod_cast (show 0 < p - 1 by omega)
  refine ⟨⟨0, hk⟩, ?_⟩
  rw [← he]
  apply rank_partition hn hk v hrank
  rw [he]
  norm_num [primeConductorRankBound] at hsum
  have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hpos)).mp hsum
  nlinarith only [h]

end Erdos361.Reciprocal
