module

public import Erdos361.UpperBound.Shared.KneserQuotient

/-! # Rank words after doubled-quotient contraction -/

@[expose] public section

namespace Erdos361.A15

open OpenMathAgents

/-- The proper quotients remaining after contraction each have at least
`(d + 3) / 2` occupied tail labels when the target is nonzero there. -/
def ContractedTailRanks {e : ℕ} (T : Finset (ZMod e)) (b : ZMod e) : Prop :=
  ∀ d : ℕ, 1 < d → d < e → d ∣ e → (b.cast : ZMod d) ≠ 0 →
    (d + 3) / 2 ≤ (T.image (ZMod.cast : ZMod e → ZMod d)).card

/-- The exact full-order rank condition and the reduced proper-order rank
condition for a contracted tail support. -/
def contractedRank (e d : ℕ) : ℕ := if d = e then (e + 1) / 2 else (d - 3) / 2

/-- Kneser's theorem proves the rank hit under the contracted tail condition. -/
theorem mem_sumFinset_of_contractedRank {e k : ℕ} [NeZero e] (T : Finset (ZMod e))
    (A : Fin k → Finset (ZMod e)) (j : Fin k → ℕ) (b : ZMod e)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hcontracted : ContractedTailRanks T b)
    (hA₀ : ∀ i, 0 ∈ A i) (hA : ∀ i, j i + 1 ≤ (A i).card)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
      contractedRank e d ≤ ∑ i, j i * d / e) :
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
  have hb₀ : π b ≠ 0 := by
    intro heq
    apply hb
    apply (hpre b).mpr
    change π b ∈ sumFinset (fun i => (W i).image π)
    rw [heq]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hW₀ i, ZMod.cast_zero⟩, by simp⟩
  have hd₁ : 1 < d := by
    by_contra! h
    have heq : d = 1 := by omega
    subst d
    exact hb₀ (Subsingleton.elim _ _)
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
  have htail : d ≤ (T.image π).card + contractedRank e d := by
    by_cases heq : d = e
    · subst d
      simp only [π, ZMod.cast_id', Finset.image_id, contractedRank, ite_true]
      omega
    · have hdlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos e) hd) heq
      have hlarge := hcontracted d hd₁ hdlt hd hb₀
      have hdodd : Odd d := by
        obtain ⟨q, hq⟩ := hd
        have he : Odd e := ⟨T.card, by omega⟩
        rw [hq] at he
        exact Nat.Odd.of_mul_left he
      obtain ⟨u, hu⟩ := hdodd
      simp [contractedRank, heq]
      change (d + 3) / 2 ≤ (T.image π).card at hlarge
      omega
  have hsum : k + (∑ i, j i * d / e) ≤ ∑ i, ((A i).image π).card := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hslot i)
    simpa [Finset.sum_add_distrib] using h
  have hr := hrank d hd₁ hd hb₀
  change (∑ i, ((A i).image π).card) + (T.image π).card + 2 ≤ d + (k + 1) at hbound
  omega

end Erdos361.A15
