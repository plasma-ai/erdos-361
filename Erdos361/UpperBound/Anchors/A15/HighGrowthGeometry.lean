module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Window

import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Ring

/-! # Exact ranks and periodic tails for the doubled shifted prefix -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A15

open Shared

private theorem card_cast_preimage {x e : ℕ} [NeZero x] [NeZero e] (he : e ∣ x)
    {W : Finset (ZMod x)} {V : Finset (ZMod e)}
    (hpre : ∀ r : ZMod x, r ∈ W ↔ (r.cast : ZMod e) ∈ V) :
    W.card * e = V.card * x := by
  classical
  let ψ := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  have hψ : Function.Surjective ψ := ZMod.castHom_surjective he
  have hcast (r : ZMod x) : ψ r = r.cast := by simp [ψ]
  have hfiber (j : ZMod e) (hj : j ∈ V) :
      (W.filter fun r => ψ r = j).card = Nat.card ψ.ker := by
    have hset : ((W.filter fun r => ψ r = j : Finset (ZMod x)) : Set (ZMod x)) =
        ψ ⁻¹' {j} := by
      ext r
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨And.right, fun h => ⟨(hpre r).mpr (by simpa only [← hcast, h] using hj), h⟩⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Set.equivOfEq hset).trans (AddMonoidHom.fiberEquivKerOfSurjective hψ j))
  have hmaps : (W : Set (ZMod x)).MapsTo ψ V := by
    intro r hr
    rw [Finset.mem_coe, hcast]
    exact (hpre r).mp hr
  have hsum : W.card = V.card * Nat.card ψ.ker := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hindex' : Nat.card ψ.ker * Fintype.card (ZMod e) = Fintype.card (ZMod x) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← ψ.ker.card_mul_index,
      AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hψ, AddSubgroup.card_top]
  have hindex : Nat.card ψ.ker * e = x := by simpa only [ZMod.card] using hindex'
  rw [hsum, Nat.mul_assoc, hindex]

private theorem base_tail {S : AddSubmonoid ℕ} {x e T : ℕ} (hx : x ∈ S) (hex : e ∣ x)
    (hpre : ∀ r : ZMod x, r ∈ rowResidues S x T + rowResidues S x T ↔
      (r.cast : ZMod e) ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) +
        (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e))
    {z : ℕ} (hz : 2 * T ≤ z)
    (hres : (z : ZMod e) ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) +
        (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)) : z ∈ S := by
  classical
  have hab := (hpre (z : ZMod x)).mpr (by rwa [ZMod.cast_natCast hex z])
  obtain ⟨r, hr, q, hq, heq⟩ := Finset.mem_add.mp hab
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  have huT := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
  have hvT := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
  exact padding S x (u + v) z hx (S.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    (by omega) (by simpa only [Nat.cast_add] using heq.symm)

/-- A full periodic double word gives tails for all longer words in its input support. -/
theorem growth_tail {S : AddSubmonoid ℕ} {x e T : ℕ} (hx : x ∈ S) (hex : e ∣ x)
    (hpre : ∀ r : ZMod x, r ∈ rowResidues S x T + rowResidues S x T ↔
      (r.cast : ZMod e) ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) +
        (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e))
    {h z : ℕ} (hh : 2 ≤ h) (hz : h * T ≤ z)
    (hres : (z : ZMod e) ∈ sumFinset (fun _ : Fin h =>
      (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e))) : z ∈ S := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 2 := ⟨h - 2, by omega⟩
  induction j generalizing z with
  | zero =>
    apply base_tail hx hex hpre hz
    change (z : ZMod e) ∈ (0 : Finset (ZMod e)) + _ + _ at hres
    rwa [zero_add] at hres
  | succ j ih =>
    let Q := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
    have hr : (z : ZMod e) ∈ sumFinset (fun _ : Fin (j + 2) => Q) + Q := hres
    obtain ⟨p, hp, r, hr, heq⟩ := Finset.mem_add.mp hr
    obtain ⟨r', hr', he⟩ := Finset.mem_image.mp hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr'
    have hwT := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
    have hwz : w ≤ z := hwT.trans ((Nat.le_mul_of_pos_left T (by omega : 0 < j + 1 + 2)).trans hz)
    have hwres : (w : ZMod e) = r := by rwa [ZMod.cast_natCast hex w] at he
    have hremain : ((z - w : ℕ) : ZMod e) = p := by
      rw [Nat.cast_sub hwz, ← heq, hwres, add_sub_cancel_right]
    have hbound : (j + 2) * T ≤ z - w := by
      have hstep : (j + 1 + 2) * T = (j + 2) * T + T := by ring
      omega
    have hS := ih (by omega) hbound (hremain ▸ hp)
    simpa only [Nat.sub_add_cancel hwz] using S.add_mem hS (Finset.mem_filter.mp hw).2

/-- The stabilized doubled projection on a cutoff below one seventh of the target. -/
def GrowthQuotient (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  0 < e ∧ e ∣ x ∧ ¬ e ∣ 420 ∧
    (∀ r : ZMod x, r ∈ R + R ↔ (r.cast : ZMod e) ∈ Q + Q) ∧
    (n : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Q) ∧
    (Q.card * 2 - 1) * x ≤ (R + R).card * e ∧
    2 * R.card * e ≤ (R + R).card * e + x

/-- Every such physical prefix has an actual doubled stabilizer quotient.
The two finite cardinal inequalities apply at bounded and large orders. -/
theorem exists_growthQuotient {S : AddSubmonoid ℕ} {n x T : ℕ} (hn : n ∉ S)
    (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x) (hbudget : 7 * T ≤ n) :
    ∃ e, GrowthQuotient S n x e T := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  obtain ⟨e, he, he₀, hpre, haper, _, _, hcard⟩ :=
    kneserZModQuotient x 2 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hpre' : ∀ r : ZMod x, r ∈ R + R ↔ (r.cast : ZMod e) ∈ Q + Q := by
    intro r
    have h := hpre r
    change r ∈ (0 : Finset (ZMod x)) + R + R ↔ (r.cast : ZMod e) ∈ (0 : Finset (ZMod e)) + Q + Q at h
    simpa only [zero_add] using h
  have hmiss : (n : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Q) :=
    fun h => hn (growth_tail hx he hpre' (by decide) hbudget h)
  have hclass' : ¬ e ∣ 420 := by
    intro hd
    apply hmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hV : 2 * Q.card ≤ (Q + Q).card + 1 := by
    have h := sum_card_le_of_aperiodic (k := 2) (by decide) (fun _ => Q) (fun _ => ⟨0, hzero⟩) haper
    rw [Fin.sum_univ_two] at h
    change Q.card + Q.card ≤ ((0 : Finset (ZMod e)) + Q + Q).card + 1 at h
    rw [zero_add] at h
    omega
  have hW := card_cast_preimage he hpre'
  have hsize : R.card * e ≤ Q.card * x := hcard 0
  refine ⟨e, he₀, he, hclass', hpre', hmiss, ?_, ?_⟩
  · change (Q.card * 2 - 1) * x ≤ (R + R).card * e
    rw [hW]
    exact Nat.mul_le_mul_right _ (by omega)
  · change 2 * R.card * e ≤ (R + R).card * e + x
    rw [hW]
    calc
      _ = 2 * (R.card * e) := by ring
      _ ≤ 2 * (Q.card * x) := Nat.mul_le_mul_left _ hsize
      _ = (2 * Q.card) * x := by ring
      _ ≤ ((Q + Q).card + 1) * x := Nat.mul_le_mul_right _ hV
      _ = _ := by ring

/-- The doubled projection is contained in every prefix cut off at or above twice its input. -/
theorem double_projection_subset {S : AddSubmonoid ℕ} {x T V : ℕ} (hTV : 2 * T ≤ V) :
    rowResidues S x T + rowResidues S x T ⊆ rowResidues S x V := by
  classical
  intro z hz
  obtain ⟨r, hr, q, hq, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨huT, huS⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvT, hvS⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_image.mpr ⟨u + v, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at huT hvT; omega), S.add_mem huS hvS⟩,
    Nat.cast_add u v⟩

end Erdos361.A15
