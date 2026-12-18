module

public import Erdos361.UpperBound.Outer.Kneser
import Mathlib.Algebra.BigOperators.Fin

/-!
# A common Kneser quotient for a full row and a pair of shorter rows

When the two shorter rows add into the full row, their sum in the
stabilizer quotient is aperiodic. This gives a second rank bound in
the same quotient as the mixed word.
-/

@[expose] public section

open OpenMathAgents
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem subset_add_cosets (D : Finset G) (H : AddSubgroup G) :
    D ⊆ D + subFin H :=
  fun u hu => Finset.mem_add.mpr ⟨u, hu, 0, zero_mem_subFin H, add_zero u⟩

private theorem full_cosets_of_stabilizer (A : Finset G) :
    A + subFin (addStab A) = A := by
  refine le_antisymm ?_ (subset_add_cosets A _)
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  have hstab : b +ᵥ A = A := (mem_subFin _ _).mp hb
  rw [← hstab]
  exact Finset.mem_vadd_finset.mpr ⟨a, ha, add_comm b a⟩

/-- A period of the saturated short word also stabilizes the full word. -/
private theorem short_word_period {C U V : Finset G} {H : AddSubgroup G}
    (hH : H = addStab (C + U + V)) :
    addStab (U + V + subFin H) ≤ H := by
  have hsum : C + (U + V + subFin H) = C + U + V := by
    rw [← add_assoc, ← add_assoc, hH, full_cosets_of_stabilizer]
  intro η hη
  have he : η +ᵥ (U + V + subFin H) = U + V + subFin H := hη
  rw [hH, mem_addStab_iff, ← hsum]
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_vadd_finset])
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_vadd_finset.mp hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hv
  have hb' : η +ᵥ b ∈ U + V + subFin H := by
    rw [← he]
    exact Finset.vadd_mem_vadd_finset hb
  exact Finset.mem_add.mpr ⟨a, ha, η +ᵥ b, hb', add_left_comm a η b⟩

private theorem short_word_card {C U V : Finset G} {H : AddSubgroup G}
    (hU : 0 ∈ U) (hV : 0 ∈ V) (hH : H = addStab (C + U + V)) :
    (U + subFin H).card + (V + subFin H).card ≤ (U + V + subFin H).card + (subFin H).card := by
  have hs : (U + subFin H) + (V + subFin H) = U + V + subFin H := by
    have hsub : subFin H + subFin H = subFin H := by
      refine le_antisymm ?_ (subset_add_cosets (subFin H) _)
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      exact (mem_subFin _ _).mpr (H.add_mem ((mem_subFin _ _).mp ha) ((mem_subFin _ _).mp hb))
    rw [add_add_add_comm, hsub]
  have h := kneser_two (U + subFin H) (V + subFin H)
    ⟨_, subset_add_cosets _ H hU⟩ ⟨_, subset_add_cosets _ H hV⟩
  rw [hs] at h
  have hh : subFin (addStab (U + V + subFin H)) ⊆ subFin H :=
    fun _ hx => (mem_subFin _ _).mpr (short_word_period hH ((mem_subFin _ _).mp hx))
  exact (Nat.add_le_add (Finset.card_le_card (subset_add_cosets _ _))
    (Finset.card_le_card (subset_add_cosets _ _))).trans
      (h.trans (Nat.add_le_add_left (Finset.card_le_card hh) _))

private theorem mixed_word_card {D U V : Finset G} {k : ℕ}
    (hD : 0 ∈ D) (hU : 0 ∈ U) (hV : 0 ∈ V) :
    let W := sumFinset (fun _ : Fin k => D) + U + V
    let H := addStab W
    k * (D + subFin H).card + (U + subFin H).card + (V + subFin H).card ≤
      W.card + (k + 1) * (subFin H).card := by
  let A : Fin (k + 1) → Finset G := Fin.snoc (fun _ => D) U
  let B : Fin (k + 1 + 1) → Finset G := Fin.snoc A V
  have hA (i : Fin (k + 1)) : 0 ∈ A i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [A, Fin.snoc_last] using hU
    · simpa only [A, Fin.snoc_castSucc] using hD
  have hB (i : Fin (k + 1 + 1)) : 0 ∈ B i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [B, Fin.snoc_last] using hV
    · simpa only [B, Fin.snoc_castSucc] using hA j
  have hword : sumFinset B = sumFinset (fun _ : Fin k => D) + U + V := by
    rw [sumFinset, sumFinset]
    simp only [B, A, Fin.snoc_last, Fin.snoc_castSucc]
  have h := kneser_multi _ (by omega) B (fun i => ⟨_, hB i⟩)
  rw [hword, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  simpa only [B, A, Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel] using h

/-- Kneser's bounds in the common quotient of a mixed word and its short pair. -/
theorem mixed_kneser {D U V : Finset G} {g : G} {k : ℕ}
    (_hk : 2 ≤ k) (hD : 0 ∈ D) (hU : 0 ∈ U) (hV : 0 ∈ V) (hUV : U + V ⊆ D)
    (hmiss : g ∉ sumFinset (fun _ : Fin (k - 1) => D) + U + V) :
    ∃ (H : AddSubgroup G) (jD jU jV : ℕ), g ∉ H ∧
      (D + subFin H).card = jD * Nat.card H ∧
      (U + subFin H).card = jU * Nat.card H ∧
      (V + subFin H).card = jV * Nat.card H ∧
      (k - 1) * (jD - 1) + jU + jV ≤ H.index ∧ jU + jV ≤ jD + 1 ∧
      (jU + jV - 1) * Nat.card H ≤ (U + V + subFin H).card ∧
      ((k - 1) * (jD - 1) + jU + jV - 1) * Nat.card H ≤
        (sumFinset (fun _ : Fin (k - 1) => D) + U + V).card ∧
      sumFinset (fun _ : Fin (k - 1) => D) + U + V + subFin H =
        sumFinset (fun _ : Fin (k - 1) => D) + U + V := by
  classical
  let C := sumFinset (fun _ : Fin (k - 1) => D)
  let W := C + U + V
  let H := addStab W
  let η := (subFin H).card
  have hη : η = Nat.card H := by
    simp only [η, subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : 0 < η := Finset.card_pos.mpr (subFin_nonempty H)
  have hfull : W + subFin H = W := full_cosets_of_stabilizer W
  have hC : (0 : G) ∈ C :=
    (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hD, by simp⟩
  have hW : (0 : G) ∈ W := by
    simpa using Finset.add_mem_add (Finset.add_mem_add hC hU) hV
  have hg : g ∉ H := by
    intro h
    apply hmiss
    change g ∈ W
    rw [← hfull]
    exact Finset.mem_add.mpr ⟨0, hW, g, (mem_subFin H _).mpr h, zero_add g⟩
  have hWcard : W.card + η ≤ H.index * η := by
    have hdisjoint : Disjoint W (g +ᵥ subFin H) := by
      rw [Finset.disjoint_left]
      intro u hu hcoset
      obtain ⟨t, ht, rfl⟩ := Finset.mem_vadd_finset.mp hcoset
      have hstab : -t +ᵥ W = W := H.neg_mem ((mem_subFin H t).mp ht)
      apply hmiss
      change g ∈ W
      rw [← hstab]
      exact Finset.mem_vadd_finset.mpr ⟨_, hu, by simp⟩
    have hunion := Finset.card_union_of_disjoint hdisjoint
    rw [Finset.card_vadd_finset] at hunion
    have h := Finset.card_le_univ (W ∪ (g +ᵥ subFin H))
    rw [hunion] at h
    have he : H.index * η = Fintype.card G := by
      rw [Nat.mul_comm, hη, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
    rwa [he]
  obtain ⟨jD, hjD⟩ : ∃ j, (D + subFin H).card = j * η := ⟨_, card_add_subFin D H⟩
  obtain ⟨jU, hjU⟩ : ∃ j, (U + subFin H).card = j * η := ⟨_, card_add_subFin U H⟩
  obtain ⟨jV, hjV⟩ : ∃ j, (V + subFin H).card = j * η := ⟨_, card_add_subFin V H⟩
  have hjpos (A : Finset G) (ha : 0 ∈ A) {j : ℕ} (hj : (A + subFin H).card = j * η) :
      1 ≤ j := by
    have hpos : 0 < (A + subFin H).card :=
      Finset.card_pos.mpr ⟨_, subset_add_cosets _ H ha⟩
    rw [hj] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hd := hjpos D hD hjD
  have hu := hjpos U hU hjU
  have hshort := short_word_card hU hV (C := C) (H := H) rfl
  have hlong := mixed_word_card (k := k - 1) hD hU hV
  change (k - 1) * (D + subFin H).card + (U + subFin H).card + (V + subFin H).card ≤
    W.card + (k - 1 + 1) * η at hlong
  rw [hjU, hjV, ← Nat.add_mul] at hshort
  rw [hjD, hjU, hjV, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.add_mul] at hlong
  have hshort' : (jU + jV - 1) * η ≤ (U + V + subFin H).card := by
    rw [Nat.sub_mul, one_mul]
    change (jU + jV) * η ≤ (U + V + subFin H).card + η at hshort
    omega
  have hlong' : ((k - 1) * (jD - 1) + jU + jV - 1) * η ≤ W.card := by
    have heq : (k - 1) * jD + jU + jV =
        ((k - 1) * (jD - 1) + jU + jV - 1) + (k - 1 + 1) := by
      have h : (k - 1) * (jD - 1) + (k - 1) = (k - 1) * jD := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
      omega
    rw [heq, Nat.add_mul] at hlong
    exact Nat.le_of_add_le_add_right hlong
  refine ⟨H, jD, jU, jV, hg, by rwa [← hη], by rwa [← hη], by rwa [← hη],
    ?_, ?_, by rwa [← hη], by rwa [← hη], hfull⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    have h := (Nat.add_le_add_right hlong' η).trans hWcard
    rwa [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)] at h
  · apply Nat.le_of_mul_le_mul_right _ hp
    have hsub : U + V + subFin H ⊆ D + subFin H := by
      intro t ht
      obtain ⟨u, hu', v, hv', rfl⟩ := Finset.mem_add.mp ht
      exact Finset.add_mem_add (hUV hu') hv'
    rw [Nat.succ_mul, ← hjD]
    exact hshort.trans (Nat.add_le_add_right (Finset.card_le_card hsub) η)

end Erdos361.Reciprocal
