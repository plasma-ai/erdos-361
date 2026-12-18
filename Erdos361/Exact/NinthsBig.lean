module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Rank
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rank costs at four ninths for odd orders at least nineteen -/

@[expose] public section

open OpenMathAgents

namespace Erdos361.Reciprocal

/-- An odd quotient with nonzero target has order at least nine.
Its fibers contain at most one ninth of the original group, so
discarding the first few ranks pays for both rounding errors. -/
private theorem ninths_big_rank {e d q i j : ℕ} [NeZero e] {b : ZMod e}
    (hb : ∃ n : ℕ, 210 ∣ n ∧ (n : ZMod e) = b) (hq : 2 * q + 1 = e)
    (hs : q + (q - 13) / 9 + 1 ≤ i + j) (hd : 1 < d) (hde : d ∣ e)
    (hnz : (b.cast : ZMod d) ≠ 0) :
    halfSupportRank e d ≤ i * d / e + j * d / e := by
  unfold halfSupportRank
  split
  · subst d
    rw [Nat.mul_div_cancel _ (NeZero.pos e), Nat.mul_div_cancel _ (NeZero.pos e)]
    omega
  have hodd : Odd e := ⟨q, hq.symm⟩
  obtain ⟨f, hef⟩ := hde
  rw [hef] at hodd
  have hd' := Nat.Odd.of_mul_left hodd
  have hdiv : ¬ d ∣ 210 := by
    obtain ⟨n, hn, rfl⟩ := hb
    intro h
    exact hnz ((ZMod.cast_natCast (show d ∣ e from ⟨f, hef⟩) n).trans
      ((ZMod.natCast_eq_zero_iff n d).mpr (h.trans hn)))
  have h9 : 9 ≤ d := by
    obtain ⟨w, hw⟩ := hd'
    by_contra! h
    rcases show d = 3 ∨ d = 5 ∨ d = 7 by omega with rfl | rfl | rfl <;> exact hdiv (by decide)
  have hf : 0 < f := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at hef
    omega
  have hbound := Nat.mul_le_mul_right f h9
  rw [hef, Nat.mul_comm i, Nat.mul_comm j, Nat.mul_div_mul_left _ _ (by omega : 0 < d),
    Nat.mul_div_mul_left _ _ (by omega : 0 < d)]
  by_contra! h
  obtain ⟨w, hw⟩ := hd'
  have hm := Nat.mul_le_mul_left f (show 2 * (i / f + j / f) + 3 ≤ d by omega)
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_add, Nat.mul_comm f d] at hm
  have hi := Nat.lt_mul_div_succ i hf
  have hj := Nat.lt_mul_div_succ j hf
  rw [Nat.mul_add, Nat.mul_one] at hi hj
  omega

/-- Pair the sorted ranks above the discarded prefix in reverse order.
Each pair costs at least five ninths, since one more label reaches the target. -/
theorem ninths_big {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (he : 19 ≤ e) (hb : ∃ n : ℕ, 210 ∣ n ∧ (n : ZMod e) = b)
    (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (δ : ZMod e → ℝ)
    (hδ : ∀ r, 0 ≤ δ r) (hδ0 : δ 0 = 0) (hδu : ∀ r, δ r ≤ 4 / 9)
    (hword : ∀ w : Fin 6 → ZMod e, (∀ i, w i ∈ C) → ∑ i, w i = b → 1 ≤ ∑ i, δ (w i)) :
    (e : ℝ) / 9 < (∑ q ∈ C.erase 0, δ q) + 2 / 9 := by
  classical
  let Q := C.erase 0
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := δ (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := δ (r i)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hmono : Monotone v := Tuple.monotone_sort raw
  have hsumδ : ∑ q ∈ Q, δ q = ∑ i, v i := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => δ q.1)).symm
  rw [hsumδ]
  let I (k : Fin Q.card) := insert 0 ((Finset.Iic k).image r)
  have hsize (k : Fin Q.card) : (I k).card = k.val + 1 + 1 := by
    have hno : 0 ∉ (Finset.Iic k).image r := by
      intro hi
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_erase.mp (E (σ t)).2).1 ht
    unfold I
    rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have hslot (k : Fin Q.card) (z : ZMod e) (hz : z ∈ I k) : z ∈ C ∧ δ z ≤ v k := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [hδ0]
      exact ⟨hc, hδ _⟩
    · obtain ⟨u, hut, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(Finset.mem_erase.mp (E (σ u)).2).2, hmono (Finset.mem_Iic.mp hut)⟩
  let K := (C.card - 13) / 9
  let L := C.card - 2 - K
  have hQ : Q.card + 1 = C.card := by simp only [Q, Finset.card_erase_of_mem hc]; omega
  let t (i : Fin L) : Fin Q.card := ⟨i.val + 1 + K, by
    have : i.val < C.card - 2 - K := i.isLt
    omega⟩
  have hpair (u : Fin L) : (5 : ℝ) / 9 ≤ v (t u) + v (t u.rev) := by
    let p : Fin 2 → Fin Q.card := ![t u, t u.rev]
    have hs : C.card + K + 1 ≤ ((t u).val + 1) + ((t u.rev).val + 1) := by
      dsimp only [t, Fin.val_rev, L]
      have : u.val < C.card - 2 - K := u.isLt
      omega
    have hhit := mem_sumFinset_of_halfSupportRank C (fun k => I (p k))
      (fun k => (p k).val + 1) b hc hcard (fun k => Finset.mem_insert_self _ _)
      (fun k => (hsize _).ge) (by
        intro d hd hde hnz
        simpa [p, Fin.sum_univ_succ] using ninths_big_rank hb hcard hs hd hde hnz)
    obtain ⟨w, hw, hwb⟩ := (mem_sumFinset_iff _ _).mp hhit
    have hi := hslot (t u) (w 0) (by
      have h := hw (0 : Fin 2).castSucc
      rw [Fin.snoc_castSucc] at h
      exact h)
    have hj := hslot (t u.rev) (w 1) (by
      have h := hw (1 : Fin 2).castSucc
      rw [Fin.snoc_castSucc] at h
      exact h)
    have hk : w 2 ∈ C := by
      have h := hw (Fin.last 2)
      rw [Fin.snoc_last] at h
      exact h
    let W : Fin 6 → ZMod e := ![w 0, w 1, w 2, 0, 0, 0]
    have hwc : ∀ k, W k ∈ C := by
      intro k
      fin_cases k <;> simp [W, hi.1, hj.1, hk, hc]
    have hs' : ∑ i, W i = b := by simpa [W, Fin.sum_univ_succ] using hwb
    have hv := hword W hwc hs'
    simp [W, Fin.sum_univ_succ, hδ0] at hv
    linarith only [hv, hi.2, hj.2, hδu (w 2)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpair i)
  have hrev : (∑ i : Fin L, v (t i.rev)) = ∑ i : Fin L, v (t i) :=
    Equiv.sum_comp Fin.revPerm (fun i => v (t i))
  rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have ht : Function.Injective t := by
    intro i j h
    have := congrArg Fin.val h
    dsimp [t] at this
    exact Fin.ext (by omega)
  have hsub : (∑ i : Fin L, v (t i)) ≤ ∑ i, v i := by
    rw [← Finset.sum_image (f := v) (s := Finset.univ) ht.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hδ _)
  have hlarge : 2 * e < 5 * L + 4 := by unfold L K; omega
  have hlarge' : 2 * (e : ℝ) < 5 * L + 4 := by exact_mod_cast hlarge
  linarith only [hsum, hsub, hlarge']

end Erdos361.Reciprocal
