module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The four-slot quotient rank for a parameter-three donor

For a generating label set occupying at least a quarter of the quotient, Kneser reduces the
word with three single copies and a double to orders eight and sixteen.
-/

@[expose] public section

open OpenMathAgents (addStab subFin)
open scoped Pointwise

namespace Erdos361.Row6

open Shared

/-- The labels of a step-one donor generate the quotient. -/
theorem donor_labels_not_in_proper_subgroup {e lo : ℕ} [NeZero e] (X : Finset ℕ) (hlo : lo ∈ X)
    (hstep : differenceStep X lo = 1)
    {K : AddSubgroup (ZMod e)} (hK : K ≠ ⊤)
    (hC : ∀ x ∈ X.image (fun z : ℕ => (z : ZMod e)), x ∈ K) : False := by
  have hd : K.index ∣ e := by simpa using K.index_dvd_card
  let ψ := (ZMod.castHom hd (ZMod K.index)).toAddMonoidHom
  have hdiv (x : ℕ) (hx : x ∈ X) : K.index ∣ x := by
    have hxK : (x : ZMod e) ∈ ψ.ker := by
      rw [show ψ.ker = K from ker_castHom_index K hd]
      exact hC _ (Finset.mem_image_of_mem _ hx)
    have hzero := AddMonoidHom.mem_ker.mp hxK
    change ((x : ZMod e).cast : ZMod K.index) = 0 at hzero
    rw [ZMod.cast_natCast hd] at hzero
    exact (ZMod.natCast_eq_zero_iff x K.index).mp hzero
  have hg : K.index ∣ differenceStep X lo :=
    Finset.dvd_gcd fun x hx => Nat.dvd_sub (hdiv x hx) (hdiv lo hlo)
  rw [hstep] at hg
  exact hK (AddSubgroup.index_eq_one.mp (Nat.dvd_one.mp hg))

private theorem two_nsmul_labels {e : ℕ} [NeZero e] (C : Finset (ZMod e)) :
    (2 : ℕ) • C = C + C := two_nsmul C

/-- The proper double of a generating support has at least three halves of its rank. -/
theorem k3_label_growth {e : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K)
    (hfull : C + C ≠ Finset.univ) : 2 * (C + C).card ≥ 3 * C.card := by
  classical
  let K := addStab (C + C)
  let H := subFin K
  have hC : C.Nonempty := ⟨0, h0⟩
  have hzero : (0 : ZMod e) ∈ C + C := Finset.mem_add.mpr ⟨0, h0, 0, h0, zero_add _⟩
  have hK : K ≠ ⊤ := by
    intro heq
    apply hfull
    refine Finset.eq_univ_of_forall fun x => ?_
    have hmem : x ∈ addStab (C + C) := by change x ∈ K; rw [heq]; exact AddSubgroup.mem_top _
    have hstab := (OpenMathAgents.mem_addStab_iff (C + C) x).mp hmem
    have hx : x ∈ x +ᵥ (C + C) := Finset.mem_vadd_finset.mpr ⟨0, hzero, by simp⟩
    rwa [hstab] at hx
  obtain ⟨z, hz, hzK⟩ := hgen K hK
  have hH : H ⊆ C + H := fun x hx => Finset.mem_add.mpr ⟨0, h0, x, hx, zero_add x⟩
  have hcoset : ({z} : Finset (ZMod e)) + H ⊆ C + H := by
    exact Finset.add_subset_add (Finset.singleton_subset_iff.mpr hz) le_rfl
  have hdisj : Disjoint H (({z} : Finset (ZMod e)) + H) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z', hz', y, hy, rfl⟩ := Finset.mem_add.mp hx'
    obtain rfl := Finset.mem_singleton.mp hz'
    have hsub := K.sub_mem ((OpenMathAgents.mem_subFin K _).mp hx)
      ((OpenMathAgents.mem_subFin K _).mp hy)
    exact hzK (by simpa only [add_sub_cancel_right] using hsub)
  have hdouble := Finset.card_le_card (Finset.union_subset hH hcoset)
  rw [Finset.card_union_of_disjoint hdisj, add_comm ({z} : Finset (ZMod e)) H, Finset.card_add_singleton,
    ← two_mul] at hdouble
  have hCsub : C ⊆ C + H := fun x hx => Finset.mem_add.mpr
    ⟨x, hx, 0, (OpenMathAgents.mem_subFin K _).mpr K.zero_mem, add_zero x⟩
  have hcard := Finset.card_le_card hCsub
  have hk := Shared.kneser C C hC hC
  change (C + H).card + (C + H).card ≤ (C + C).card + H.card at hk
  omega

/-- With zero present, fewer copies of the support fit in more copies. -/
theorem label_power_mono {e : ℕ} [NeZero e] {C : Finset (ZMod e)} (h0 : 0 ∈ C)
    {i j : ℕ} (hij : i ≤ j) : i • C ⊆ j • C := by
  have hz (m : ℕ) : (0 : ZMod e) ∈ m • C := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [succ_nsmul]
      exact Finset.mem_add.mpr ⟨0, hm, 0, h0, zero_add _⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_nsmul]
  intro z hz'
  exact Finset.mem_add.mpr ⟨z, hz', 0, hz m, add_zero _⟩

private theorem rank_eight :
    ∀ C ∈ Finset.univ.powersetCard 2, (0 : ZMod 8) ∈ C → (C + C).card ≤ 4 → (4 : ZMod 8) ∈ 5 • C := by
  decide +kernel

private def rank_sixteen_pair_outputs (x y z : ZMod 16) : Finset (ZMod 16) :=
  {0, x, y, z, x + x, x + y, x + z, y + y, y + z, z + z}

/-- The ten unordered sums of four labels belong to their double. -/
private theorem rank_sixteen_pair_subset {C : Finset (ZMod 16)} {x y z : ZMod 16}
    (h0 : 0 ∈ C) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    rank_sixteen_pair_outputs x y z ⊆ C + C := by
  intro a ha
  simp only [rank_sixteen_pair_outputs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [zero_add] using Finset.add_mem_add h0 h0
  · simpa only [zero_add] using Finset.add_mem_add h0 hx
  · simpa only [zero_add] using Finset.add_mem_add h0 hy
  · simpa only [zero_add] using Finset.add_mem_add h0 hz
  · exact Finset.add_mem_add hx hx
  · exact Finset.add_mem_add hx hy
  · exact Finset.add_mem_add hx hz
  · exact Finset.add_mem_add hy hy
  · exact Finset.add_mem_add hy hz
  · exact Finset.add_mem_add hz hz

/-- A sorted nonzero triple avoiding eight gives at least seven distinct sums. -/
private theorem rank_sixteen_pairs :
    ∀ x y z : Fin 16, 0 < x.val ∧ x.val < y.val ∧ y.val < z.val ∧
      x.val ≠ 8 ∧ y.val ≠ 8 ∧ z.val ≠ 8 →
      7 ≤ (rank_sixteen_pair_outputs (x.val : ZMod 16) y.val z.val).card := by
  decide +kernel

/-- A nonzero label other than eight reaches each target with at most four
copies of that label and at most one copy of eight. -/
private theorem rank_sixteen_words :
    ∀ x : ZMod 16, x ≠ 0 → x ≠ 8 → ∀ t ∈ ({4, 8, 12} : Finset (ZMod 16)),
      ∃ k : Fin 5, ∃ j : Fin 2, k.val • x + j.val • (8 : ZMod 16) = t := by
  decide +kernel

/-- A four-label support containing zero with at most six pair sums reaches all
three nonzero multiples of four in five copies. -/
theorem rank_sixteen :
    ∀ C ∈ Finset.univ.powersetCard 4, (0 : ZMod 16) ∈ C → (C + C).card ≤ 6 →
      (4 : ZMod 16) ∈ 5 • C ∧ (8 : ZMod 16) ∈ 5 • C ∧ (12 : ZMod 16) ∈ 5 • C := by
  intro C hC h0 hdouble
  have hcard := (Finset.mem_powersetCard.mp hC).2
  let D := (C.erase 0).image ZMod.val
  have hD : D.card = 3 := by
    rw [show D.card = (C.erase 0).card from
      Finset.card_image_of_injective _ (ZMod.val_injective 16), Finset.card_erase_of_mem h0, hcard]
  let f := D.orderEmbOfFin hD
  have hf (i : Fin 3) : 0 < f i ∧ f i < 16 ∧ ((f i : ℕ) : ZMod 16) ∈ C := by
    have hi : f i ∈ D := D.orderEmbOfFin_mem hD i
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp hi
    rw [← hv', ZMod.natCast_zmod_val]
    exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero v).mpr (Finset.mem_erase.mp hv).1),
      ZMod.val_lt v, (Finset.mem_erase.mp hv).2⟩
  have h8 : (8 : ZMod 16) ∈ C := by
    by_contra hn
    have hne (i : Fin 3) : f i ≠ 8 := by
      intro he
      exact hn (by simpa only [he, Nat.cast_ofNat] using (hf i).2.2)
    let g (i : Fin 3) : Fin 16 := ⟨f i, (hf i).2.1⟩
    have hcount := rank_sixteen_pairs (g 0) (g 1) (g 2)
      ⟨(hf 0).1, f.strictMono (by decide : (0 : Fin 3) < 1),
        f.strictMono (by decide : (1 : Fin 3) < 2), hne 0, hne 1, hne 2⟩
    have hsub := Finset.card_le_card (rank_sixteen_pair_subset h0
      (hf 0).2.2 (hf 1).2.2 (hf 2).2.2)
    exact (by omega : ¬ 7 ≤ (C + C).card) (hcount.trans hsub)
  have h8' : (8 : ZMod 16) ∈ C.erase 0 := Finset.mem_erase.mpr ⟨by decide, h8⟩
  have hpos : 0 < ((C.erase 0).erase 8).card := by
    rw [Finset.card_erase_of_mem h8', Finset.card_erase_of_mem h0, hcard]
    decide
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hx8, hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨hx0, hxC⟩ := Finset.mem_erase.mp hx'
  have htarget (t : ZMod 16) (ht : t ∈ ({4, 8, 12} : Finset (ZMod 16))) :
      t ∈ 5 • C := by
    obtain ⟨k, j, rfl⟩ := rank_sixteen_words x hx0 hx8 t ht
    have hfit : k.val + j.val ≤ 5 := by have := k.isLt; have := j.isLt; omega
    apply label_power_mono h0 hfit
    rw [add_nsmul]
    exact Finset.add_mem_add (Finset.nsmul_mem_nsmul hxC) (Finset.nsmul_mem_nsmul h8)
  exact ⟨htarget 4 (by decide), htarget 8 (by decide), htarget 12 (by decide)⟩

/-- The donor-copy counts `(1,1,1,2)` exceed the rank budget or hit the target label. -/
theorem k3_rank_four {e n : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K)
    (he : 8 ≤ e) (hn : 4620 ∣ n) (hb : (n : ZMod e) ≠ 0) (hc : e ≤ 4 * C.card)
    (hrank : 3 * C.card + (2 • C).card + 2 ≤ e + 4) (hmiss : (n : ZMod e) ∉ 5 • C) : False := by
  have hfull : (2 : ℕ) • C ≠ Finset.univ := by
    intro h
    exact hmiss (label_power_mono h0 (by norm_num : 2 ≤ 5) (by simp [h]))
  have hkey := k3_label_growth C h0 hgen (by rwa [← two_nsmul_labels])
  rw [← two_nsmul_labels] at hkey
  have hc₄ : C.card ≤ 4 := by omega
  have he₁₆ : e ≤ 16 := hc.trans (Nat.mul_le_mul_left 4 hc₄)
  have hnd : ¬ e ∣ 4620 := fun hd => hb ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn))
  have he' : e = 8 ∨ e = 16 := by
    interval_cases e
    all_goals norm_num at hnd
    all_goals omega
  have h4 := (by norm_num : 4 ∣ 4620).trans hn
  rcases he' with rfl | rfl
  · have hc₂ : C.card = 2 := by omega
    have hC : C ∈ Finset.univ.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc₂⟩
    have hsum := rank_eight C hC h0 (by rw [← two_nsmul_labels]; omega)
    have hn' : ((n : ZMod 8).val : ℕ) = 4 := by
      rw [ZMod.val_natCast]
      have h4' := (Nat.dvd_mod_iff (by norm_num : 4 ∣ 8)).mpr h4
      have h₀ : n % 8 ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff n 8).mpr (Nat.dvd_of_mod_eq_zero h))
      obtain ⟨r, hr⟩ := h4'
      have := Nat.mod_lt n (by norm_num : 0 < 8)
      omega
    exact hmiss (by rw [← ZMod.natCast_zmod_val (n : ZMod 8), hn']; exact hsum)
  · have hc₄' : C.card = 4 := by omega
    have hC : C ∈ Finset.univ.powersetCard 4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc₄'⟩
    obtain ⟨h₄, h₈, h₁₂⟩ := rank_sixteen C hC h0 (by rw [← two_nsmul_labels]; omega)
    have hn' : (n : ZMod 16).val = 4 ∨ (n : ZMod 16).val = 8 ∨ (n : ZMod 16).val = 12 := by
      rw [ZMod.val_natCast]
      have h4' := (Nat.dvd_mod_iff (by norm_num : 4 ∣ 16)).mpr h4
      have h₀ : n % 16 ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff n 16).mpr (Nat.dvd_of_mod_eq_zero h))
      obtain ⟨r, hr⟩ := h4'
      have := Nat.mod_lt n (by norm_num : 0 < 16)
      omega
    apply hmiss
    rw [← ZMod.natCast_zmod_val (n : ZMod 16)]
    rcases hn' with h | h | h <;> rw [h] <;> assumption

end Erdos361.Row6
