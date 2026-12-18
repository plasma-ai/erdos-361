module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small odd quotients at four ninths -/

@[expose] public section

open OpenMathAgents
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- For prime order, four initial segments whose ranks sum to at
least the order minus one cover every target. -/
private theorem ninths_hit {e : ℕ} [NeZero e] (hp : Nat.Prime e) (b : ZMod e)
    (A : Fin 4 → Finset (ZMod e)) (hzero : ∀ i, 0 ∈ A i)
    (hsize : e + 3 ≤ ∑ i, (A i).card) : b ∈ sumFinset A := by
  by_contra hbad
  obtain ⟨d, hd, _, hpre, _, _, hmiss, _⟩ :=
    Shared.kneserZModQuotient e 4 A (by decide) (fun i => ⟨0, hzero i⟩)
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · apply hbad
    apply (hpre b).mpr
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hzero i, ZMod.cast_zero⟩,
        Subsingleton.elim _ _⟩
  have h := hmiss b hbad
  simp only [ZMod.cast_id', Finset.image_id] at h
  omega

/-- Pairing opposite ranks twice gives one unit of cost. -/
private theorem ninths_prime_cost {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (hp : Nat.Prime e) (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (δ : ZMod e → ℝ)
    (hδ : ∀ r, 0 ≤ δ r) (hδ0 : δ 0 = 0)
    (hword : ∀ w : Fin 6 → ZMod e, (∀ i, w i ∈ C) → ∑ i, w i = b → 1 ≤ ∑ i, δ (w i)) :
    ((e : ℝ) - 3) / 8 ≤ ∑ q ∈ C.erase 0, δ q := by
  classical
  let Q := C.erase 0
  have hQ : 2 * Q.card + 3 = e := by
    have hpos := Finset.card_pos.mpr (show C.Nonempty from ⟨0, hc⟩)
    simp only [Q, Finset.card_erase_of_mem hc]
    omega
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
  have hpairs (i : Fin Q.card) : 1 ≤ 2 * v i + 2 * v i.rev := by
    let j : Fin 4 → Fin Q.card := ![i, i.rev, i, i.rev]
    let A (k : Fin 4) := insert 0 ((Finset.Iic (j k)).image r)
    have hzero (k : Fin 4) : (0 : ZMod e) ∈ A k := Finset.mem_insert_self _ _
    have hcard' (k : Fin 4) : (A k).card = (j k).val + 1 + 1 := by
      have hno : 0 ∉ (Finset.Iic (j k)).image r := by
        intro hi
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_erase.mp (E (σ t)).2).1 ht
      unfold A
      rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
    have hsize : e + 3 ≤ ∑ k, (A k).card := by
      simp only [hcard']
      norm_num [j, Fin.sum_univ_succ, Fin.val_rev]
      omega
    obtain ⟨w, hw, hwb⟩ := (mem_sumFinset_iff _ _).mp (ninths_hit hp b A hzero hsize)
    have hslot (k : Fin 4) : w k ∈ C ∧ δ (w k) ≤ v (j k) := by
      rcases Finset.mem_insert.mp (hw k) with hz | hz
      · rw [hz, hδ0]
        exact ⟨hc, hδ _⟩
      · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hz
        rw [← he]
        exact ⟨(Finset.mem_erase.mp (E (σ t)).2).2, hmono (Finset.mem_Iic.mp ht)⟩
    have hcost := hword ![w 0, w 1, w 2, w 3, 0, 0] (by
      intro k
      fin_cases k <;> first | exact (hslot _).1 | exact hc) (by
        simpa [Fin.sum_univ_succ] using hwb)
    have hsum : ∑ k, δ (w k) ≤ ∑ k, v (j k) :=
      Finset.sum_le_sum fun k _ => (hslot k).2
    norm_num [Fin.sum_univ_succ, j, hδ0] at hcost hsum
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpairs i
  have hr : ∑ i : Fin Q.card, v i.rev = ∑ i, v i := Equiv.sum_comp Fin.revPerm v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, hr] at h
  have he : 2 * (Q.card : ℝ) + 3 = e := by exact_mod_cast hQ
  linarith

/-- At order nine a label costs at least a third unless six copies
hit the target. Two distinct labels of the latter kind together
cost at least five ninths. -/
private theorem ninths_nine_cost {b : ZMod 9} {C : Finset (ZMod 9)}
    (hb : ∃ n : ℕ, 210 ∣ n ∧ (n : ZMod 9) = b) (hc : 0 ∈ C)
    (hcard : 2 * C.card + 1 = 9) (hmiss : b ∉ C + C)
    (δ : ZMod 9 → ℝ) (hδ0 : δ 0 = 0) (hu : ∀ r, δ r ≤ 4 / 9)
    (hword : ∀ w : Fin 6 → ZMod 9, (∀ i, w i ∈ C) → ∑ i, w i = b → 1 ≤ ∑ i, δ (w i)) :
    7 / 9 < ∑ q ∈ C.erase 0, δ q := by
  have hb0 : b ≠ 0 := fun h => hmiss (h ▸ Finset.add_mem_add hc hc)
  have hb3 : 3 * b = 0 := by
    obtain ⟨n, hn, rfl⟩ := hb
    have h : ((↑(3 * n) : ZMod 9)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    simpa using h
  have hthree {x y : ZMod 9} (hx : x ∈ C) (hy : y ∈ C) (hs : x + x + y = b) :
      1 ≤ δ x + δ x + δ y := by
    have h := hword ![x, x, y, 0, 0, 0] (by
      intro i
      fin_cases i <;> first | exact hx | exact hy | exact hc)
      (by simpa [Fin.sum_univ_succ, add_assoc] using hs)
    simpa [Fin.sum_univ_succ, add_assoc, hδ0] using h
  have hcost {x : ZMod 9} (hx : x ∈ C.erase 0) :
      1 / 3 ≤ δ x ∨ 1 / 6 ≤ δ x ∧ 6 * x = b := by
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    have hx' : x ≠ b := fun h => hmiss (by simpa [h] using Finset.add_mem_add hx hc)
    have hx'' : x + x ≠ b := fun h => hmiss (h ▸ Finset.add_mem_add hx hx)
    have ht : ∀ b x : ZMod 9, b ≠ 0 → 3 * b = 0 → x ≠ 0 → x ≠ b → x + x ≠ b →
        x + x + x = b ∨ 6 * x = b := by decide
    rcases ht b x hb0 hb3 hne hx' hx'' with h | h
    · exact Or.inl (by linarith [hthree hx hx h])
    have h₆ := hword (fun _ => x) (fun _ => hx) (by simpa [nsmul_eq_mul] using h)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₆
    norm_num at h₆
    exact Or.inr ⟨by linarith, h⟩
  have hpair {x y : ZMod 9} (hx : x ∈ C.erase 0) (hy : y ∈ C.erase 0) (hne : x ≠ y)
      (hx6 : 6 * x = b) (hy6 : 6 * y = b) : 5 / 9 ≤ δ x + δ y := by
    have ht : ∀ x y : ZMod 9, 6 * x ≠ 0 → 6 * x = 6 * y → x ≠ y →
        x + x + y = 6 * x ∨ y + y + x = 6 * x := by decide
    have h := ht x y (hx6 ▸ hb0) (hx6.trans hy6.symm) hne
    rw [hx6] at h
    obtain ⟨_, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, hy⟩ := Finset.mem_erase.mp hy
    rcases h with h | h
    · linarith [hthree hx hy h, hu x]
    · linarith [hthree hy hx h, hu y]
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := Finset.card_eq_three.mp
    (show (C.erase 0).card = 3 by rw [Finset.card_erase_of_mem hc]; omega)
  have hx : x ∈ C.erase 0 := by simp [he]
  have hy : y ∈ C.erase 0 := by simp [he]
  have hz : z ∈ C.erase 0 := by simp [he]
  rw [he, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton]
  rcases hcost hx with hx' | ⟨hx', hx6⟩ <;>
    rcases hcost hy with hy' | ⟨hy', hy6⟩ <;>
    rcases hcost hz with hz' | ⟨hz', hz6⟩ <;> try linarith
  · linarith [hpair hy hz hyz hy6 hz6]
  · linarith [hpair hx hz hxz hx6 hz6]
  · linarith [hpair hx hy hxy hx6 hy6]
  · linarith [hpair hx hy hxy hx6 hy6, hpair hx hz hxz hx6 hz6, hpair hy hz hyz hy6 hz6]

theorem ninths_cost {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (he : e = 9 ∨ e = 11 ∨ e = 13 ∨ e = 17)
    (hb : ∃ n : ℕ, 210 ∣ n ∧ (n : ZMod e) = b) (hc : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C) (δ : ZMod e → ℝ)
    (hδ : ∀ r, 0 ≤ δ r) (hδ0 : δ 0 = 0) (hu : ∀ r, δ r ≤ 4 / 9)
    (hword : ∀ w : Fin 6 → ZMod e, (∀ i, w i ∈ C) → ∑ i, w i = b → 1 ≤ ∑ i, δ (w i)) :
    ((e : ℝ) = 9 ∧ 7 / 9 < ∑ q ∈ C.erase 0, δ q) ∨
      (e ≠ 9 ∧ ((e : ℝ) - 3) / 8 ≤ ∑ q ∈ C.erase 0, δ q) := by
  rcases he with rfl | he
  · exact Or.inl ⟨by norm_num, ninths_nine_cost hb hc hcard hmiss δ hδ0 hu hword⟩
  have hp : Nat.Prime e := by rcases he with rfl | rfl | rfl <;> decide
  exact Or.inr ⟨by omega, ninths_prime_cost hp hc hcard δ hδ hδ0 hword⟩

end Erdos361.Reciprocal
