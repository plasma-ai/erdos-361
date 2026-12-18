module

public import Erdos361.UpperBound.Rows.Row3.EightPairTails
public import Erdos361.UpperBound.Rows.Row20.ShortTripledEightKernel

import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The thin zero fiber in an order-eight pair -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row3

open Shared A15 Row20

private theorem zero_kernel_triple {x : ℕ} (hx : 0 < x) (hx8 : 8 ∣ x)
    (A : Finset (ZMod x)) (hA₀ : 0 ∈ A)
    (hA : A.image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hdense : 91 * (x / 8) < 250 * A.card) :
    (∀ q : ZMod x, (q.cast : ZMod 8) = 0 → q ∈ sumFinset (fun _ : Fin 3 => A)) ∨
      ∃ e, e ∣ x ∧ 8 ∣ e ∧ e ≤ 64 ∧
        3 * (A.image (ZMod.cast : ZMod x → ZMod e)).card = e / 8 + 1 ∧
        2 * (A.image (ZMod.cast : ZMod x → ZMod e)).card ≤
          (A.image (ZMod.cast : ZMod x → ZMod e) + A.image (ZMod.cast : ZMod x → ZMod e)).card + 1 := by
  classical
  have : NeZero x := ⟨hx.ne'⟩
  let W := sumFinset (fun _ : Fin 3 => A)
  by_cases hfull : ∀ q : ZMod x, (q.cast : ZMod 8) = 0 → q ∈ W
  · exact Or.inl hfull
  push Not at hfull
  obtain ⟨missing, hm₈, hmW⟩ := hfull
  have hA8 (q : ZMod x) (hq : q ∈ A) : (q.cast : ZMod 8) = 0 := by
    apply Finset.mem_singleton.mp
    rw [← hA]
    exact Finset.mem_image_of_mem _ hq
  have hW8 (q : ZMod x) (hq : q ∈ W) : (q.cast : ZMod 8) = 0 := by
    obtain ⟨f, hf, rfl⟩ := (mem_sumFinset_iff (fun _ : Fin 3 => A) q).mp hq
    change (ZMod.castHom hx8 (ZMod 8)) (∑ i, f i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hA8 _ (hf i)
  obtain ⟨e, he, he₀, hpre, -, hpartial, -, hsize⟩ :=
    kneserZModQuotient x 3 (fun _ => A) (by decide) (fun _ => ⟨0, hA₀⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let D := A.image (ZMod.cast : ZMod x → ZMod e)
  let G := sumFinset (fun _ : Fin 3 => D)
  have hD₀ : (0 : ZMod e) ∈ D := Finset.mem_image.mpr ⟨0, hA₀, ZMod.cast_zero⟩
  have hG₀ : (0 : ZMod e) ∈ G :=
    (mem_sumFinset_iff (fun _ : Fin 3 => D) 0).mpr ⟨fun _ => 0, fun _ => hD₀, by simp⟩
  have hmiss : (missing.cast : ZMod e) ∉ G := fun hm => hmW ((hpre _).mpr hm)
  have he8 : 8 ∣ e := by
    have hw : (e : ZMod x) ∈ W := (hpre _).mpr (by
      change ((e : ZMod x).cast : ZMod e) ∈ G
      simpa only [ZMod.cast_natCast he, ZMod.natCast_self] using hG₀)
    have hzero := hW8 _ hw
    rw [ZMod.cast_natCast hx8] at hzero
    exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hcast (q : ZMod x) : ((q.cast : ZMod e).cast : ZMod 8) = (q.cast : ZMod 8) := by
    change (ZMod.castHom he8 (ZMod 8)) ((ZMod.castHom he (ZMod e)) q) = (ZMod.castHom hx8 (ZMod 8)) q
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  let E := insert (missing.cast : ZMod e) G
  let ψ := (ZMod.castHom he8 (ZMod 8)).toAddMonoidHom
  have hE : E.image ψ = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(missing.cast : ZMod e), Finset.mem_insert_self _ _, ?_⟩
      exact (hcast missing).trans hm₈
    · intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hq with rfl | hg
      · exact (hcast missing).trans hm₈
      · obtain ⟨q', rfl⟩ := ZMod.castHom_surjective he q
        exact (hcast q').trans (hW8 _ ((hpre q').mpr hg))
  have hcard := card_mul_card_le_card_image_mul ψ (ZMod.castHom_surjective he8) E
  simp only [hE, Finset.card_singleton, ZMod.card, one_mul] at hcard
  have hcard' : (G.card + 1) * 8 ≤ e := by simpa only [E, Finset.card_insert_of_notMem hmiss] using hcard
  let d := e / 8
  have hed : 8 * d = e := Nat.mul_div_cancel' he8
  have hxφ : 8 * (x / 8) = x := Nat.mul_div_cancel' hx8
  have hd : 2 ≤ d := by have := Finset.card_pos.mpr ⟨0, hG₀⟩; omega
  have hthree := (hpartial 3 le_rfl (by decide)).2
  change (∑ _ : Fin 3, D.card) ≤ G.card + (3 - 1) at hthree
  simp only [Fin.sum_univ_three] at hthree
  have hbound : D.card ≤ (d + 1) / 3 := by omega
  have hcapacity : A.card * e ≤ D.card * x := hsize 0
  have hcapacity' : A.card * d ≤ D.card * (x / 8) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    calc
      8 * (A.card * d) = A.card * e := by rw [← hed]; ring
      _ ≤ D.card * x := hcapacity
      _ = D.card * (8 * (x / 8)) := congrArg (fun v : ℕ => D.card * v) hxφ.symm
      _ = 8 * (D.card * (x / 8)) := by ring
  have hlarge : 91 * d < 250 * D.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := x / 8)
    calc
      91 * d * (x / 8) = (91 * (x / 8)) * d := by ring
      _ < (250 * A.card) * d := Nat.mul_lt_mul_of_pos_right hdense (by omega)
      _ ≤ (250 * D.card) * (x / 8) := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left _ hcapacity'
  obtain ⟨hd₃, hd₈⟩ := shortTripled_orderEight_thin_quotient hd hbound hlarge
  have hsum2 : sumFinset (fun _ : Fin 2 => D) = D + D := by
    change 0 + D + D = D + D
    rw [zero_add]
  have hdouble : 2 * D.card ≤ (D + D).card + 1 := by
    have h := (hpartial 2 (by decide) (by decide)).2
    change (∑ _ : Fin 2, D.card) ≤ (sumFinset (fun _ : Fin 2 => D)).card + (2 - 1) at h
    simpa [hsum2, Fin.sum_univ_two, two_mul] using h
  refine Or.inr ⟨e, he, he8, by omega, ?_, hdouble⟩
  change 3 * D.card = e / 8 + 1
  omega

private theorem small_triple_tail {S : AddSubmonoid ℕ} {x T z : ℕ} (hx : x ∈ S)
    (hz : (z : ZMod x) ∈ sumFinset (fun _ : Fin 3 => rowResidues S x T))
    (hcut : 3 * T ≤ z) : z ∈ S := by
  obtain ⟨f, hf, hsum⟩ := (mem_sumFinset_iff (fun _ : Fin 3 => rowResidues S x T) (z : ZMod x)).mp hz
  choose g hgS hgT hgf using fun i => exists_row_member (hf i)
  have hS : ∑ i, g i ∈ S := S.sum_mem fun i _ => hgS i
  have hle : ∑ i, g i ≤ 3 * T := by
    exact (Finset.sum_le_sum fun i _ => hgT i).trans_eq (by simp)
  have hr : (z : ZMod x) = ((∑ i, g i : ℕ) : ZMod x) := by
    rw [Nat.cast_sum, ← hsum]
    exact Finset.sum_congr rfl fun i _ => (hgf i).symm
  exact padding S x _ z hx hS (hle.trans hcut) hr

/-- For two thin zeros, the small triple either fills the original kernel or
has a finer quotient whose doubled support gives fine zero tails. -/
theorem eight_zero_tail_split {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (thin : EightThinZero S n x T V r s) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x)
    (hTV : T ≤ V) (hbudget : 5 * (T + V) ≤ 2 * n)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0}) :
    (∀ z : ℕ, 3 * T ≤ z → (z : ZMod 8) = 0 → z ∈ S) ∨ EightFineZero S n := by
  rcases zero_kernel_triple hx₀ hdiv _ (zero_mem_rowResidues S x T) hX thin.small_density with
    hfull | ⟨e, hex, he8, he64, hrank, hdouble⟩
  · refine Or.inl fun z hz hzr => small_triple_tail (T := T) hx ?_ hz
    exact hfull _ (by rwa [ZMod.cast_natCast hdiv])
  let D := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  change 3 * D.card = e / 8 + 1 at hrank
  change 2 * D.card ≤ (D + D).card + 1 at hdouble
  have hD₁ : 1 ≤ D.card := Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
    ⟨0, zero_mem_rowResidues S x T, ZMod.cast_zero⟩⟩
  have he : 0 < e := by omega
  have : NeZero e := ⟨he.ne'⟩
  have hcount := sum_card_windowFiber (T := T) hx hx₀ hex
  have hfiber (p : ZMod e) (hp : p ∈ D) :
      (rowResidues S x T).card ≤ (windowFiber S x e T p).card + (D.card - 1) * (x / e) := by
    have hsplit := Finset.add_sum_erase D (fun α => (windowFiber S x e T α).card) hp
    have hrest := Finset.sum_le_card_nsmul (D.erase p) (fun α => (windowFiber S x e T α).card) (x / e)
      fun α _ => card_windowFiber_le_div he hex T α
    rw [smul_eq_mul, Finset.card_erase_of_mem hp] at hrest
    change ∑ α ∈ D, (windowFiber S x e T α).card = (rowResidues S x T).card at hcount
    omega
  have hholes (p : ZMod e) (hp : p ∈ D) (q : ZMod e) (hq : q ∈ D) :
      windowHoles S x e T p + windowHoles S x e T q < x / e := by
    have hp' := hfiber p hp
    have hq' := hfiber q hq
    have hdense := thin.small_density
    have hx8 : x / 8 = e / 8 * (x / e) := by
      obtain ⟨m, rfl⟩ := he8
      obtain ⟨k, rfl⟩ := hex
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 8),
        Nat.mul_div_cancel_left _ (by decide : 0 < 8), ← mul_assoc, Nat.mul_div_cancel_left _ he]
    unfold windowHoles
    have hm : e / 8 = 2 ∨ e / 8 = 5 ∨ e / 8 = 8 := by omega
    rcases hm with hm | hm | hm
    · have hk : D.card = 1 := by omega
      rw [hm] at hx8
      rw [hk] at hp' hq'
      omega
    · have hk : D.card = 2 := by omega
      rw [hm] at hx8
      rw [hk] at hp' hq'
      omega
    · have hk : D.card = 3 := by omega
      rw [hm] at hx8
      rw [hk] at hp' hq'
      omega
  have hcast (q : ZMod x) : ((q.cast : ZMod e).cast : ZMod 8) = (q.cast : ZMod 8) := by
    change (ZMod.castHom he8 (ZMod 8)) ((ZMod.castHom hex (ZMod e)) q) = (ZMod.castHom hdiv (ZMod 8)) q
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  refine Or.inr ⟨e, D + D, he, he8, he64, by omega, fun q hq => ?_, fun z hz hzr => ?_⟩
  · obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Finset.mem_add.mp hq
    have hzero (p : ZMod e) (hp : p ∈ D) : (p.cast : ZMod 8) = 0 := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      rw [hcast]
      exact Finset.mem_singleton.mp (hX ▸ Finset.mem_image_of_mem _ hq)
    change (ZMod.castHom he8 (ZMod 8)) (p₁ + p₂) = 0
    rw [map_add]
    exact (congrArg₂ (· + ·) (hzero p₁ hp₁) (hzero p₂ hp₂)).trans (add_zero 0)
  · obtain ⟨p₁, hp₁, p₂, hp₂, hsum⟩ := Finset.mem_add.mp hzr
    exact pair_tail_of_holes hx he hex (hholes p₁ hp₁ p₂ hp₂) hsum.symm (by omega)

end Erdos361.Row3
