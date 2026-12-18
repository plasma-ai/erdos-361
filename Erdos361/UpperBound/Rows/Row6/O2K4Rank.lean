module

public import Erdos361.UpperBound.Rows.Row6.O2K3Rank
import Erdos361.Reciprocal.LevGrowth
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.NormNum

/-! # Three-slot ranks for the parameter-four donor

The two copy-count shapes leave the rigid equality `5 |C| = e`. Equality
in the threefold Kneser bound reduces the non-rigid case to two donor
classes modulo nine. Their sevenfold sum contains every multiple of
three modulo nine.
-/

@[expose] public section

open OpenMathAgents (addStab subFin)
open scoped Pointwise

namespace Erdos361.Row6

private theorem triple_rank {e : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K)
    (hfull : (3 : ℕ) • C ≠ Finset.univ) :
    2 * C.card ≤ ((3 : ℕ) • C).card ∧
      (((3 : ℕ) • C).card = 2 * C.card → ∃ d : ℕ, d ∣ e ∧ C.card = 2 * d) := by
  classical
  let K := addStab ((3 : ℕ) • C)
  let H := subFin K
  have hK : K ≠ ⊤ := by
    intro h
    apply hfull
    refine Finset.eq_univ_of_forall fun x => ?_
    have hx : x ∈ K := by rw [h]; exact AddSubgroup.mem_top _
    have hstab := (OpenMathAgents.mem_addStab_iff ((3 : ℕ) • C) x).mp hx
    have hz : (0 : ZMod e) ∈ (3 : ℕ) • C := by
      apply label_power_mono h0 (show 1 ≤ (3 : ℕ) by norm_num)
      simpa using h0
    have hx' : x ∈ x +ᵥ ((3 : ℕ) • C) := Finset.mem_vadd_finset.mpr ⟨0, hz, add_zero x⟩
    rwa [hstab] at hx'
  obtain ⟨z, hz, hzK⟩ := hgen K hK
  have hH : H ⊆ C + H := fun x hx => Finset.mem_add.mpr ⟨0, h0, x, hx, zero_add x⟩
  have hcoset : ({z} : Finset (ZMod e)) + H ⊆ C + H :=
    Finset.add_subset_add (Finset.singleton_subset_iff.mpr hz) le_rfl
  have hdisj : Disjoint H (({z} : Finset (ZMod e)) + H) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z', hz', y, hy, rfl⟩ := Finset.mem_add.mp hx'
    obtain rfl := Finset.mem_singleton.mp hz'
    have hsub := K.sub_mem ((OpenMathAgents.mem_subFin K _).mp hx)
      ((OpenMathAgents.mem_subFin K _).mp hy)
    exact hzK (by simpa only [add_sub_cancel_right] using hsub)
  have hdouble := Finset.card_le_card (Finset.union_subset hH hcoset)
  rw [Finset.card_union_of_disjoint hdisj, add_comm ({z} : Finset (ZMod e)) H,
    Finset.card_add_singleton, ← two_mul] at hdouble
  have hCsub : C ⊆ C + H := fun x hx => Finset.mem_add.mpr
    ⟨x, hx, 0, (OpenMathAgents.mem_subFin K _).mpr K.zero_mem, add_zero x⟩
  have hcard := Finset.card_le_card hCsub
  have hHeq : Reciprocal.stabilizerFinset ((3 : ℕ) • C) = H := by
    ext x
    simp only [Reciprocal.mem_stabilizerFinset, AddAction.mem_stabilizer_iff, H, K,
      OpenMathAgents.mem_subFin, OpenMathAgents.mem_addStab_iff]
  have hKneser := Reciprocal.card_nsmul_add_stabilizer (⟨0, h0⟩ : C.Nonempty) 2
  change 3 * (C + Reciprocal.stabilizerFinset ((3 : ℕ) • C)).card ≤
    ((3 : ℕ) • C).card + 2 * (Reciprocal.stabilizerFinset ((3 : ℕ) • C)).card at hKneser
  rw [hHeq] at hKneser
  refine ⟨by omega, fun heq => ⟨H.card, ?_, by omega⟩⟩
  have hHcard : H.card = Nat.card K := by
    simp only [H, subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hHcard]
  exact ⟨K.index, by simpa only [Nat.card_zmod] using K.card_mul_index.symm⟩

private theorem order_nine_hits :
    ∀ C ∈ (Finset.univ : Finset (ZMod 9)).powersetCard 2, (0 : ZMod 9) ∈ C →
      (∃ z ∈ C, (z.cast : ZMod 3) ≠ 0) →
      (3 : ZMod 9) ∈ (7 : ℕ) • C ∧ (6 : ZMod 9) ∈ (7 : ℕ) • C := by
  decide +kernel

private theorem hits_order_nine (C : Finset (ZMod 9)) (h0 : 0 ∈ C) (hcard : C.card = 2)
    (hgen : ∀ K : AddSubgroup (ZMod 9), K ≠ ⊤ → ∃ x ∈ C, x ∉ K) {n : ℕ} (hn : 4620 ∣ n)
    (hn₀ : (n : ZMod 9) ≠ 0) : (n : ZMod 9) ∈ (7 : ℕ) • C := by
  let φ := (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)).toAddMonoidHom
  have hφ : φ.ker ≠ ⊤ := by
    intro h
    have h1 : (1 : ZMod 9) ∈ φ.ker := by rw [h]; exact AddSubgroup.mem_top _
    have hcast : φ 1 = (1 : ZMod 3) := by simp [φ]
    change φ 1 = 0 at h1
    rw [hcast] at h1
    exact one_ne_zero h1
  obtain ⟨z, hz, hzK⟩ := hgen φ.ker hφ
  have hC : C ∈ (Finset.univ : Finset (ZMod 9)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  obtain ⟨h3, h6⟩ := order_nine_hits C hC h0 ⟨z, hz, hzK⟩
  have hdiv : 3 ∣ n := (by norm_num : 3 ∣ 4620).trans hn
  have hv₃ : 3 ∣ (n : ZMod 9).val := by
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (by norm_num : 3 ∣ 9)).mpr hdiv
  have hv₀ : (n : ZMod 9).val ≠ 0 := by
    intro h
    apply hn₀
    rw [← ZMod.natCast_zmod_val (n : ZMod 9), h, Nat.cast_zero]
  have hcases : (n : ZMod 9).val = 3 ∨ (n : ZMod 9).val = 6 := by
    have := ZMod.val_lt (n : ZMod 9)
    omega
  have hlabel {j : ℕ} (h : (n : ZMod 9).val = j) : (n : ZMod 9) = (j : ZMod 9) := by
    rw [← h, ZMod.natCast_zmod_val]
  rcases hcases with h | h
  · simpa only [hlabel h, Nat.cast_ofNat] using h3
  · simpa only [hlabel h, Nat.cast_ofNat] using h6

/-- The two possible copy-count shapes have only the rigid rank on multiples of `4620`. -/
theorem k4_three_slot_rank {e n : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K)
    (hn : 4620 ∣ n) (hn₀ : (n : ZMod e) ≠ 0)
    (hc : e ≤ 5 * C.card) (hmiss : (n : ZMod e) ∉ (7 : ℕ) • C)
    (hrank : C.card + 2 * ((3 : ℕ) • C).card ≤ e + 1 ∨
      2 * ((2 : ℕ) • C).card + ((3 : ℕ) • C).card ≤ e + 1) :
    e = 5 * C.card := by
  have hproper {j : ℕ} (hj : j ≤ 7) : j • C ≠ Finset.univ := by
    intro h
    exact hmiss (label_power_mono h0 hj (by simp [h]))
  have hdouble := k3_label_growth C h0 hgen (by simpa only [two_nsmul] using hproper (j := 2) (by norm_num))
  rw [← two_nsmul] at hdouble
  obtain ⟨htriple, heq⟩ := triple_rank C h0 hgen (hproper (j := 3) (by norm_num))
  rcases lt_or_eq_of_le hc with h | h
  · have htripleEq : ((3 : ℕ) • C).card = 2 * C.card := by rcases hrank with h' | h' <;> omega
    have hcEq : 5 * C.card = e + 1 := by rcases hrank with h' | h' <;> omega
    obtain ⟨d, hd, hcD⟩ := heq htripleEq
    have hd' : d ∣ e + 1 := by
      rw [← hcEq, hcD, show 5 * (2 * d) = d * 10 by omega]
      exact dvd_mul_right _ _
    have h1 : d ∣ 1 := by simpa using Nat.dvd_sub hd' hd
    have hd1 := Nat.dvd_one.mp h1
    have he₉ : e = 9 := by omega
    have hc₂ : C.card = 2 := by omega
    subst e
    exact False.elim (hmiss (hits_order_nine C h0 hc₂ hgen hn hn₀))
  · exact h

end Erdos361.Row6
