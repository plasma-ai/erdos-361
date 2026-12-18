module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four-slot rank words for saturated pairs at eleven twenty-fourths -/

@[expose] public section

open Filter
open OpenMathAgents

namespace Erdos361.Reciprocal

private theorem seven_end_hit {e : ℕ} [NeZero e] {b : ZMod e}
    (he : e = 7 ∨ e = 9 ∨ e = 11) (hb : ∃ n : ℕ, 30 ∣ n ∧ (n : ZMod e) = b)
    (A : Fin 4 → Finset (ZMod e)) (hzero : ∀ i, 0 ∈ A i)
    (hsize : e + 3 ≤ ∑ i, (A i).card) : b ∈ sumFinset A := by
  by_contra hbad
  obtain ⟨d, hd, _, hpre, _, _, hmiss, _⟩ :=
    Shared.kneserZModQuotient e 4 A (by decide) (fun i => ⟨0, hzero i⟩)
  have hne : (b.cast : ZMod d) ≠ 0 := by
    intro hz
    apply hbad
    apply (hpre b).mpr
    rw [hz]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hzero i, ZMod.cast_zero⟩, by simp⟩
  have hnot : ¬ d ∣ 30 := by
    obtain ⟨n, hn, rfl⟩ := hb
    exact fun h => hne ((ZMod.cast_natCast hd n).trans ((ZMod.natCast_eq_zero_iff n d).mpr
      (h.trans hn)))
  have hde : d = e := by
    have hle := Nat.le_of_dvd (NeZero.pos _) hd
    have hdiv : ∀ d ≤ 11, ¬ d ∣ 30 →
        (d ∣ 7 → d = 7) ∧ (d ∣ 9 → d = 9) ∧ (d ∣ 11 → d = 11) := by decide
    obtain ⟨h₇, h₉, h₁₁⟩ := hdiv d (by omega) hnot
    rcases he with rfl | rfl | rfl
    · exact h₇ hd
    · exact h₉ hd
    · exact h₁₁ hd
  subst d
  have h := hmiss b hbad
  simp only [ZMod.cast_id', Finset.image_id] at h
  omega

private theorem seven_end_partitions {e J : ℕ} (he : e = 7 ∨ e = 9 ∨ e = 11)
    (hJ : 2 * J + 3 = e) (v : Fin J → ℝ)
    (h : ∀ j : Fin 4 → Fin J, e - 1 ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i)) :
    ((e : ℝ) - 3) / 8 ≤ ∑ i, v i := by
  rcases he with rfl | rfl | rfl
  · obtain rfl : J = 2 := by omega
    have h₁ := h ![0, 0, 1, 1] (by decide)
    norm_num [Fin.sum_univ_succ] at h₁ ⊢
    linarith
  · obtain rfl : J = 3 := by omega
    have h₁ := h ![0, 0, 2, 2] (by decide)
    have h₂ := h ![1, 1, 1, 1] (by decide)
    norm_num [Fin.sum_univ_succ] at h₁ h₂ ⊢
    linarith
  · obtain rfl : J = 4 := by omega
    have h₁ := h ![0, 1, 2, 3] (by decide)
    norm_num [Fin.sum_univ_succ] at h₁ ⊢
    linarith

/-- Sort the nonzero labels by vacancy and apply the rank partitions. -/
theorem seven_end_rank {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (he : e = 7 ∨ e = 9 ∨ e = 11) (hb : ∃ n : ℕ, 30 ∣ n ∧ (n : ZMod e) = b)
    (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (δ : ZMod e → ℝ)
    (hδ : ∀ r, 0 ≤ δ r) (hδ0 : δ 0 = 0)
    (hword : ∀ w : Fin 4 → ZMod e, (∀ i, w i ∈ C) → ∑ i, w i = b → 1 ≤ ∑ i, δ (w i)) :
    ((e : ℝ) - 3) / 8 ≤ ∑ q ∈ C.erase 0, δ q := by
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
  apply seven_end_partitions he (by simp only [Q, Finset.card_erase_of_mem hc]; omega)
  intro j hj
  let A (i : Fin 4) := insert 0 ((Finset.Iic (j i)).image r)
  have hzero (i : Fin 4) : (0 : ZMod e) ∈ A i := Finset.mem_insert_self _ _
  have hcard' (i : Fin 4) : (A i).card = (j i).val + 1 + 1 := by
    have hno : 0 ∉ (Finset.Iic (j i)).image r := by
      intro hi
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_erase.mp (E (σ t)).2).1 ht
    unfold A
    rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have hsize : e + 3 ≤ ∑ i, (A i).card := by
    simp only [hcard', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hj ⊢
    omega
  obtain ⟨w, hw, hwb⟩ := (mem_sumFinset_iff _ _).mp (seven_end_hit he hb A hzero hsize)
  have hslot (i : Fin 4) (z : ZMod e) (hz : z ∈ A i) : z ∈ C ∧ δ z ≤ v (j i) := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [hδ0]
      exact ⟨hc, hδ _⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(Finset.mem_erase.mp (E (σ t)).2).2, hmono (Finset.mem_Iic.mp ht)⟩
  exact (hword w (fun i => (hslot i _ (hw i)).1) hwb).trans
    (Finset.sum_le_sum fun i _ => (hslot i _ (hw i)).2)

end Erdos361.Reciprocal
