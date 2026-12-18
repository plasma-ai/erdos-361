module

public import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.Ring.Parity

/-! # Rank words for half-sized supports

The Kneser argument only needs the size of the tail support and a lower bound on the size of
each rank prefix. The modulus and its divisors are arbitrary. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

open OpenMathAgents

/-- The rank contribution needed at a quotient of order `d` of a half-sized support
modulo `e`. The full quotient uses the exact size of the support. -/
def halfSupportRank (e d : ℕ) : ℕ :=
  if d = e then (e + 1) / 2 else (d - 1) / 2

/-- **Finite rank hit.** A word of rank prefixes added to a half-sized support reaches the
target label if its quotient ranks pass at every divisor where the target label is nonzero. Each
rank-`j` prefix contains at least `j + 1` labels. -/
theorem mem_sumFinset_of_halfSupportRank {e k : ℕ} [NeZero e] (T : Finset (ZMod e))
    (A : Fin k → Finset (ZMod e)) (j : Fin k → ℕ) (b : ZMod e)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hA₀ : ∀ i, 0 ∈ A i) (hA : ∀ i, j i + 1 ≤ (A i).card)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
      halfSupportRank e d ≤ ∑ i, j i * d / e) :
    b ∈ sumFinset (Fin.snoc A T) := by
  classical
  by_contra hb
  let W : Fin (k + 1) → Finset (ZMod e) := Fin.snoc A T
  have hW₀ (i : Fin (k + 1)) : 0 ∈ W i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [W] using hT₀
    · simpa [W] using hA₀ i
  obtain ⟨d, hd, hdpos, hpre, _, _, hmiss, hsize⟩ :=
    Shared.kneserZModQuotient e (k + 1) W (by omega) (fun i => ⟨0, hW₀ i⟩)
  let π : ZMod e → ZMod d := ZMod.cast
  have hd₀ : (b.cast : ZMod d) ≠ 0 := by
    intro heq
    apply hb
    apply (hpre b).mpr
    rw [heq]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hW₀ i, ZMod.cast_zero⟩, by simp⟩
  have hd₁ : 1 < d := by
    by_contra! h
    have heq : d = 1 := by omega
    subst d
    exact hd₀ (Subsingleton.elim _ _)
  have hbound := hmiss b hb
  rw [Fin.sum_univ_castSucc] at hbound
  simp only [W, Fin.snoc_castSucc, Fin.snoc_last] at hbound
  have hslot (i : Fin k) : 1 + j i * d / e ≤ ((A i).image π).card := by
    have hi := hsize i.castSucc
    simp only [W, Fin.snoc_castSucc] at hi
    change (A i).card * d ≤ ((A i).image π).card * e at hi
    by_contra! h
    have hle : ((A i).image π).card * e ≤ j i * d :=
      (Nat.mul_le_mul_right e (show ((A i).image π).card ≤ j i * d / e by omega)).trans
        (Nat.div_mul_le_self _ _)
    have hlt : j i * d < (A i).card * d :=
      Nat.mul_lt_mul_of_pos_right (by have := hA i; omega) hdpos
    omega
  have htail : d ≤ (T.image π).card + halfSupportRank e d := by
    by_cases heq : d = e
    · subst d
      simp only [π, ZMod.cast_id', Finset.image_id, halfSupportRank, ite_true]
      omega
    · have hdlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos e) hd) heq
      have hi := hsize (Fin.last k)
      simp only [W, Fin.snoc_last] at hi
      change T.card * d ≤ (T.image π).card * e at hi
      have hlarge : (d + 1) / 2 ≤ (T.image π).card := by
        by_contra! h
        have hsmall : 2 * (T.image π).card + 1 ≤ d := by omega
        have hmul := Nat.mul_le_mul_right e hsmall
        have hi₂ := Nat.mul_le_mul_left 2 hi
        have hsize₂ := congrArg (· * d) hT
        simp only [Nat.add_mul, one_mul, Nat.mul_assoc] at hmul hsize₂
        rw [Nat.mul_comm d e] at hmul
        omega
      have hdodd : Odd d := by
        obtain ⟨q, hq⟩ := hd
        have he : Odd e := ⟨T.card, by omega⟩
        rw [hq] at he
        exact Nat.Odd.of_mul_left he
      obtain ⟨u, hu⟩ := hdodd
      simp [halfSupportRank, heq]
      omega
  have hsum : k + (∑ i, j i * d / e) ≤ ∑ i, ((A i).image π).card := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hslot i)
    simpa [Finset.sum_add_distrib] using h
  have hr := hrank d hd₁ hd hd₀
  change (∑ i, ((A i).image π).card) + (T.image π).card + 2 ≤ d + (k + 1) at hbound
  omega

/-- **Finite cost inequality.** If the rank word passes the quotient tests, some choice of
representatives joins a member of the tail support to hit the target unless the cost budget is
greater than the target. -/
theorem target_lt_tail_add_rankCost {S : AddSubmonoid ℕ} {n e k C : ℕ} [NeZero e]
    (T : Finset (ZMod e)) (A : Fin k → Finset (ZMod e)) (j cost : Fin k → ℕ)
    (hn : n ∉ S) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hA₀ : ∀ i, 0 ∈ A i) (hA : ∀ i, j i + 1 ≤ (A i).card)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ n →
      halfSupportRank e d ≤ ∑ i, j i * d / e)
    (htail : ∀ z : ℕ, C ≤ z → (z : ZMod e) ∈ T → z ∈ S)
    (hcost : ∀ i, ∀ r ∈ A i, ∃ m ∈ S, (m : ZMod e) = r ∧ m ≤ cost i) :
    n < C + ∑ i, cost i := by
  classical
  have hhit := mem_sumFinset_of_halfSupportRank T A j (n : ZMod e) hT₀ hT hA₀ hA
    (fun d hd hde hb => hrank d hd hde (by
      intro hn
      exact hb ((ZMod.cast_natCast hde n).trans ((ZMod.natCast_eq_zero_iff n d).mpr hn))))
  obtain ⟨f, hf, hs⟩ := (mem_sumFinset_iff _ _).mp hhit
  rw [Fin.sum_univ_castSucc] at hs
  have hlast : f (Fin.last k) ∈ T := by simpa using hf (Fin.last k)
  have hprev (i : Fin k) : f i.castSucc ∈ A i := by simpa using hf i.castSucc
  choose m hmS hmLabel hmCost using fun i => hcost i _ (hprev i)
  let M := ∑ i, m i
  have hM : M ∈ S := S.sum_mem (fun i _ => hmS i)
  have hMle : M ≤ ∑ i, cost i := Finset.sum_le_sum (fun i _ => hmCost i)
  by_contra! hbudget
  have hMn : M ≤ n := by omega
  have hlabel : ((n - M : ℕ) : ZMod e) = f (Fin.last k) := by
    rw [Nat.cast_sub hMn]
    dsimp [M]
    rw [Nat.cast_sum, ← hs]
    simp only [hmLabel, add_sub_cancel_left]
  have hcompl := htail (n - M) (by omega) (by rwa [hlabel])
  exact hn (by simpa [Nat.sub_add_cancel hMn] using S.add_mem hcompl hM)

end Erdos361
