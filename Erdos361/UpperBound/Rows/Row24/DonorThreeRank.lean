module

public import Erdos361.Certificates.Row24Signed.Checker
public import Erdos361.UpperBound.Rows.Row6.O2K3Rank
import Erdos361.Reciprocal.LevGrowth
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Quotient ranks for the parameter-three packing donor

The copy shapes bound the quotient order by sixteen. At the remaining orders, the donor powers
contain each possible omitted target on multiples of 420.
-/

@[expose] public section

open OpenMathAgents (addStab subFin)
open scoped Pointwise

namespace Erdos361.Row24

open Certificates.Row24Signed

private theorem proper_power_ranks {e : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K)
    (j : ℕ) (hfull : (j + 1) • C ≠ Finset.univ) :
    ∃ d c : ℕ, d ∣ e ∧ C.card ≤ c ∧ 2 * d ≤ c ∧
      (j + 1) * c ≤ ((j + 1) • C).card + j * d := by
  classical
  let K := addStab ((j + 1) • C)
  let H := subFin K
  have hK : K ≠ ⊤ := by
    intro h
    apply hfull
    refine Finset.eq_univ_of_forall fun x => ?_
    have hx : x ∈ K := by rw [h]; exact AddSubgroup.mem_top _
    have hstab := (OpenMathAgents.mem_addStab_iff ((j + 1) • C) x).mp hx
    have hz : (0 : ZMod e) ∈ (j + 1) • C := by
      apply Row6.label_power_mono h0 (show 1 ≤ j + 1 by omega)
      simpa using h0
    have hx' : x ∈ x +ᵥ ((j + 1) • C) := Finset.mem_vadd_finset.mpr ⟨0, hz, add_zero x⟩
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
    have hzsub := K.sub_mem ((OpenMathAgents.mem_subFin K _).mp hx) ((OpenMathAgents.mem_subFin K _).mp hy)
    exact hzK (by simpa only [add_sub_cancel_right] using hzsub)
  have hdouble := Finset.card_le_card (Finset.union_subset hH hcoset)
  rw [Finset.card_union_of_disjoint hdisj, add_comm ({z} : Finset (ZMod e)) H,
    Finset.card_add_singleton, ← two_mul] at hdouble
  have hCsub : C ⊆ C + H := fun x hx => Finset.mem_add.mpr
    ⟨x, hx, 0, (OpenMathAgents.mem_subFin K _).mpr K.zero_mem, add_zero x⟩
  have hcard := Finset.card_le_card hCsub
  have hHeq : Reciprocal.stabilizerFinset ((j + 1) • C) = H := by
    ext x
    rw [Reciprocal.mem_stabilizerFinset, AddAction.mem_stabilizer_iff, OpenMathAgents.mem_subFin]
    exact (OpenMathAgents.mem_addStab_iff ((j + 1) • C) x).symm
  have hKneser := Reciprocal.card_nsmul_add_stabilizer (⟨0, h0⟩ : C.Nonempty) j
  dsimp only at hKneser
  rw [hHeq] at hKneser
  have hHcard : H.card = Nat.card K := by
    simp only [H, subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hHd : H.card ∣ e := by
    rw [hHcard]
    exact ⟨K.index, by simpa only [Nat.card_zmod] using K.card_mul_index.symm⟩
  exact ⟨H.card, (C + H).card, hHd, hcard, hdouble, hKneser⟩

/-- The proper triple has at least twice the donor rank. At equality its stabilizer
has half the donor rank. -/
theorem donor_label_triple_rank {e : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K)
    (hfull : (3 : ℕ) • C ≠ Finset.univ) :
    2 * C.card ≤ ((3 : ℕ) • C).card ∧
      (((3 : ℕ) • C).card = 2 * C.card → ∃ d : ℕ, d ∣ e ∧ C.card = 2 * d) := by
  obtain ⟨d, c, hd, hc, hdis, hK⟩ := proper_power_ranks C h0 hgen 2 hfull
  change 3 * c ≤ ((3 : ℕ) • C).card + 2 * d at hK
  exact ⟨by omega, fun heq => ⟨d, hd, by omega⟩⟩

/-- A generating support occupying one fifth of the quotient fills it in nine copies. -/
theorem donor_label_nine_full {e : ℕ} [NeZero e] (C : Finset (ZMod e)) (h0 : 0 ∈ C)
    (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K) (hc : e ≤ 5 * C.card) :
    (9 : ℕ) • C = Finset.univ := by
  by_contra hproper
  obtain ⟨d, c, _, hC, hdis, hK⟩ := proper_power_ranks C h0 hgen 8 hproper
  change 9 * c ≤ ((9 : ℕ) • C).card + 8 * d at hK
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hproper⟩)
  rw [Finset.card_univ, ZMod.card] at hcard
  omega

private theorem rank_eight :
    ∀ C ∈ Finset.univ.powersetCard 2, (0 : ZMod 8) ∈ C → (4 : ZMod 8) ∈ 5 • C := by
  decide +kernel

/-- The copy shapes cannot omit the target subject to the saturation rank budget. -/
theorem threeWord_rank {e n : ℕ} [NeZero e] (shape : ThreeWord) (C : Finset (ZMod e))
    (h0 : 0 ∈ C) (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ z ∈ C, z ∉ K)
    (he : 8 ≤ e) (hn : 420 ∣ n) (hb : (n : ZMod e) ≠ 0) (hc : e ≤ 4 * C.card)
    (hrank : (shape.copies.map fun h => (h • C).card).sum + 2 ≤ e + shape.copies.length)
    (hmiss : (n : ZMod e) ∉ shape.copies.sum • C) : False := by
  have hsum : 5 ≤ shape.copies.sum := by cases shape <;> decide
  have hproper {j : ℕ} (hj : j ≤ shape.copies.sum) : j • C ≠ Finset.univ := by
    intro h
    exact hmiss (Row6.label_power_mono h0 hj (by simp [h]))
  have hdouble := Row6.k3_label_growth C h0 hgen
    (by simpa only [two_nsmul] using hproper (j := 2) (by omega))
  rw [← two_nsmul] at hdouble
  have htriple := (donor_label_triple_rank C h0 hgen (hproper (j := 3) (by omega))).1
  have hsixteen : e ≤ 16 := by
    cases shape <;> simp [ThreeWord.copies] at hrank <;> omega
  have hnd : ¬ e ∣ 420 := fun hd => hb ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn))
  have hcases : e = 8 ∨ e = 16 := by
    have hc' : 4 * C.card ≤ e := by
      cases shape <;> simp [ThreeWord.copies] at hrank <;> omega
    interval_cases e <;> first | exact (hnd (by decide)).elim | omega
  have h4 := (by norm_num : 4 ∣ 420).trans hn
  rcases hcases with rfl | rfl
  · have hc₂ : C.card = 2 := by
      cases shape <;> simp [ThreeWord.copies] at hrank <;> omega
    have hC : C ∈ Finset.univ.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc₂⟩
    have hn' : (n : ZMod 8).val = 4 := by
      rw [ZMod.val_natCast]
      have hd := (Nat.dvd_mod_iff (by norm_num : 4 ∣ 8)).mpr h4
      have h₀ : n % 8 ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff n 8).mpr (Nat.dvd_of_mod_eq_zero h))
      obtain ⟨r, hr⟩ := hd
      have := Nat.mod_lt n (by norm_num : 0 < 8)
      omega
    apply hmiss (Row6.label_power_mono h0 hsum ?_)
    rw [← ZMod.natCast_zmod_val (n : ZMod 8), hn']
    exact rank_eight C hC h0
  · have hc₄ : C.card = 4 := by
      cases shape <;> simp [ThreeWord.copies] at hrank <;> omega
    have hdbl : (C + C).card ≤ 6 := by
      rw [← two_nsmul]
      cases shape <;> simp [ThreeWord.copies] at hrank <;> omega
    have hC : C ∈ Finset.univ.powersetCard 4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc₄⟩
    obtain ⟨h₄, h₈, h₁₂⟩ := Row6.rank_sixteen C hC h0 hdbl
    have hn' : (n : ZMod 16).val = 4 ∨ (n : ZMod 16).val = 8 ∨ (n : ZMod 16).val = 12 := by
      have hd : 4 ∣ (n : ZMod 16).val := by
        rw [ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (by norm_num : 4 ∣ 16)).mpr h4
      have h₀ : (n : ZMod 16).val ≠ 0 := by
        intro h
        apply hb
        rw [← ZMod.natCast_zmod_val (n : ZMod 16), h, Nat.cast_zero]
      obtain ⟨r, hr⟩ := hd
      have := ZMod.val_lt (n : ZMod 16)
      omega
    apply hmiss (Row6.label_power_mono h0 hsum ?_)
    rw [← ZMod.natCast_zmod_val (n : ZMod 16)]
    rcases hn' with h | h | h <;> rw [h] <;> assumption

end Erdos361.Row24
