module

public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Base
import Erdos361.UpperBound.Anchors.A15.Contraction
import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalWidths

/-! # Covering the normalized order-nineteen tails by reflected pairs -/

@[expose] public section

open scoped List Pointwise

namespace Erdos361.A15

private theorem select_pairs (pairs : List (ℕ × ℕ)) (L : List ℕ)
    (hpair : ∀ p ∈ pairs, p.1 ∈ L ∨ p.2 ∈ L) :
    ∃ R ∈ nineteenTailChoices pairs, R ⊆ L := by
  induction pairs with
  | nil => exact ⟨[], by simp [nineteenTailChoices], by simp⟩
  | cons p ps ih =>
    obtain ⟨R, hR, hsub⟩ := ih (fun q hq => hpair q (List.mem_cons_of_mem p hq))
    have hchoice : ∀ x ∈ L, x :: R ⊆ L := fun x hx y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hsub hy
    rcases hpair p (by simp) with hx | hy
    · refine ⟨p.1 :: R, ?_, hchoice p.1 hx⟩
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨R, hR, rfl⟩)
    · refine ⟨p.2 :: R, ?_, hchoice p.2 hy⟩
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨R, hR, rfl⟩)

private theorem pair_coordinates {p : ℕ × ℕ} (hp : p ∈ nineteenReflectedPairs) :
    p.1 < 19 ∧ p.2 < 19 ∧ (p.1 : ZMod 19) ≠ 10 ∧ (1 : ZMod 19) - (p.1 : ZMod 19) = (p.2 : ZMod 19) := by
  simp only [nineteenReflectedPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem nineteen_tail_shapes :
    nineteenDoubledTails.all (fun L => decide (L.Nodup ∧ L.length = 9)) = true := by
  decide +kernel

/-- Every actual saturated order-nineteen tail has a representative in the
paired census. Its order of enumeration is immaterial. -/
theorem nineteenDoubledTails_cover {L : List ℕ} (hsub : L <+ List.range 19)
    (hvalid : exceptionalTailValid 19 1 L = true) : ∃ M ∈ nineteenDoubledTails, L ~ M := by
  classical
  have hLn := List.nodup_range.sublist hsub
  have hrange {x : ℕ} (hx : x ∈ L) : x < 19 := List.mem_range.mp (hsub.subset hx)
  have hv := hvalid
  simp only [exceptionalTailValid, Bool.and_eq_true, Nat.beq_eq, Nat.mul_eq, Nat.add_eq] at hv
  have hz : 0 ∈ L := List.contains_iff_mem.mp hv.1.1
  have hlen : L.length = 9 := by have h := hv.1.2; omega
  let T := L.toFinset.image (Nat.cast : ℕ → ZMod 19)
  have hTmem {x : ℕ} (hx : x < 19) (h : (x : ZMod 19) ∈ T) : x ∈ L := by
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
    have hy' := List.mem_toFinset.mp hy
    have hv := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (hrange hy'), ZMod.val_natCast_of_lt hx] at hv
    exact hv ▸ hy'
  have hTc : T.card = L.length := by
    have hi : Set.InjOn (Nat.cast : ℕ → ZMod 19) (↑L.toFinset : Set ℕ) := by
      intro x hx y hy hxy
      have hh := congrArg ZMod.val hxy
      rwa [ZMod.val_natCast_of_lt (hrange (List.mem_toFinset.mp hx)),
        ZMod.val_natCast_of_lt (hrange (List.mem_toFinset.mp hy))] at hh
    exact (Finset.card_image_of_injOn hi).trans (List.toFinset_card_of_nodup hLn)
  have hTr : 2 * T.card + 1 = 19 := by rw [hTc, hlen]
  have hmiss : (1 : ZMod 19) ∉ T + T := by
    intro hhit
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hhit
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    have hr' := List.mem_toFinset.mp hr
    have hs' := List.mem_toFinset.mp hs
    have hmod := congrArg ZMod.val hxy
    rw [← Nat.cast_add, ZMod.val_natCast, show (1 : ZMod 19).val = 1 by decide] at hmod
    have hyes : exceptionalTailHit 19 1 L r = true := exceptionalTailHit_iff.mpr ⟨s, hs', hmod⟩
    have hno := List.all_eq_true.mp hv.2 r hr'
    simp [hyes] at hno
  have hcover (p : ℕ × ℕ) (hp : p ∈ nineteenReflectedPairs) : p.1 ∈ L ∨ p.2 ∈ L := by
    obtain ⟨h₁, h₂, hf, heq⟩ := pair_coordinates hp
    have h := saturated_pair_cover hTr hmiss (f := (10 : ZMod 19)) (by decide) (p.1 : ZMod 19) hf
    rw [heq] at h
    exact h.imp (hTmem h₁) (hTmem h₂)
  obtain ⟨R, hR, hRL⟩ := select_pairs nineteenReflectedPairs L hcover
  let M := 0 :: R
  have hM : M ∈ nineteenDoubledTails := List.mem_map.mpr ⟨R, hR, rfl⟩
  have hML : M ⊆ L := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hz
    · exact hRL hr
  have hMshape := of_decide_eq_true (List.all_eq_true.mp nineteen_tail_shapes M hM)
  have hEq : M.toFinset = L.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      exact List.mem_toFinset.mpr (hML (List.mem_toFinset.mp hr))
    · rw [List.toFinset_card_of_nodup hLn, List.toFinset_card_of_nodup hMshape.1, hlen, hMshape.2]
  refine ⟨M, hM, (List.perm_ext_iff_of_nodup hLn hMshape.1).mpr fun x => ?_⟩
  rw [← List.mem_toFinset, ← List.mem_toFinset, hEq]

/-- Permuting the tail labels preserves the available prefix support. -/
theorem exceptionalAllowed_tail_perm {e b : ℕ} {L M : List ℕ} (hp : L ~ M) :
    exceptionalAllowed e b L = exceptionalAllowed e b M := by
  have hhit (r : ℕ) : exceptionalTailHit e b L r = exceptionalTailHit e b M r := hp.any_eq
  simp only [exceptionalAllowed, hhit]

/-- Permuting the tail labels preserves every price in the support budget. -/
theorem exceptionalWidthTotal_tail_perm {e b : ℕ} {L M A : List ℕ} (hp : L ~ M) :
    exceptionalWidthTotal e b L A = exceptionalWidthTotal e b M A := by
  have hhit (r : ℕ) : exceptionalTailHit e b L r = exceptionalTailHit e b M r := hp.any_eq
  have hlabels : exceptionalLabelWidth e b L A = exceptionalLabelWidth e b M A := by
    funext r
    simp only [exceptionalLabelWidth, exceptionalFloor, exceptionalTailMultiplicity, hhit]
  simp only [exceptionalWidthTotal, hlabels]

end Erdos361.A15
