module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.Certificates.P8Low.Data
import Mathlib.Tactic.Abel

/-! # Target words in the order-nine P8 support -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.P8Low

private theorem cast_eq_three {k : ℕ} (hk : k % 9 = 3) : (k : ZMod 9) = 3 := by
  exact (ZMod.natCast_eq_natCast_iff' k 3 9).mpr (by simpa using hk)

private theorem val_pos {r : ZMod 9} (hr : r ≠ 0) : 0 < r.val :=
  Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero r).mp h))

private theorem labels_mem (r t u : ZMod 9) {x : ℕ} (hx : x ∈ [0, r.val, t.val, u.val]) :
    (x : ZMod 9) ∈ ({0, r, t, u} : Finset (ZMod 9)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp

private theorem exists_support (C : Finset (ZMod 9)) (h0 : 0 ∈ C) (hcard : C.card = 4)
    (hmiss : (3 : ZMod 9) ∉ C + C) :
    ∃ w ∈ supports, ∀ x ∈ w, (x : ZMod 9) ∈ C := by
  classical
  have hcard' : (C.erase 0).card = 3 := by simp [h0, hcard]
  obtain ⟨r, t, u, hrt, hru, htu, hC⟩ := Finset.card_eq_three.mp hcard'
  have hzero : ∀ x ∈ ({r, t, u} : Finset (ZMod 9)), x ≠ 0 := by
    intro x hx
    rw [← hC] at hx
    exact (Finset.mem_erase.mp hx).1
  have hr : r ≠ 0 := hzero r (by simp)
  have ht : t ≠ 0 := hzero t (by simp)
  have hu : u ≠ 0 := hzero u (by simp)
  have hset : C = {0, r, t, u} := by rw [← hC, Finset.insert_erase h0]
  have homit : omitsDouble [0, r.val, t.val, u.val] = true := by
    refine List.all_eq_true.mpr (fun x hx => List.all_eq_true.mpr (fun y hy => ?_))
    cases heq : Nat.beq ((x + y) % 9) 3 with
    | false => rfl
    | true =>
      exfalso
      apply hmiss
      refine Finset.mem_add.mpr ⟨x, ?_, y, ?_, ?_⟩
      · rw [hset]
        exact labels_mem r t u hx
      · rw [hset]
        exact labels_mem r t u hy
      · rw [← Nat.cast_add]
        exact cast_eq_three (Nat.beq_eq.mp heq)
  have hrt' : r.val ≠ t.val := fun h => hrt (ZMod.val_injective 9 h)
  have hru' : r.val ≠ u.val := fun h => hru (ZMod.val_injective 9 h)
  have htu' : t.val ≠ u.val := fun h => htu (ZMod.val_injective 9 h)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp supports_complete
    r.val (List.mem_range.mpr (ZMod.val_lt r))) t.val (List.mem_range.mpr (ZMod.val_lt t)))
    u.val (List.mem_range.mpr (ZMod.val_lt u))
  have hadm : (Nat.blt 0 r.val && Nat.blt 0 t.val && Nat.blt 0 u.val &&
      !Nat.beq r.val t.val && !Nat.beq r.val u.val && !Nat.beq t.val u.val &&
      omitsDouble [0, r.val, t.val, u.val]) = true := by
    have hrtb : Nat.beq r.val t.val = false := beq_false_of_ne hrt'
    have hrub : Nat.beq r.val u.val = false := beq_false_of_ne hru'
    have htub : Nat.beq t.val u.val = false := beq_false_of_ne htu'
    simp [val_pos hr, val_pos ht, val_pos hu, hrtb, hrub, htub, homit]
  simp only [hadm, Bool.not_true, Bool.false_or] at h
  obtain ⟨w, hw, hcheck⟩ := List.any_eq_true.mp h
  refine ⟨w, hw, fun x hx => ?_⟩
  have hmem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 x hx
  rw [hset]
  exact labels_mem r t u (List.contains_iff_mem.mp hmem)

private theorem three_mem_add_add {C A : Finset (ZMod 9)} (hC₀ : 0 ∈ C) (hC : C.card = 4)
    (hA₀ : 0 ∈ A) (hmiss : (3 : ZMod 9) ∉ C + C) {r t : ZMod 9}
    (hr : r ∈ A) (ht : t ∈ A) (hr₀ : r ≠ 0) (ht₀ : t ≠ 0) (hrt : r ≠ t) :
    (3 : ZMod 9) ∈ C + A + A := by
  obtain ⟨w, hw, hwC⟩ := exists_support C hC₀ hC hmiss
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp supports_hit w hw)
    r.val (List.mem_range.mpr (ZMod.val_lt r))) t.val (List.mem_range.mpr (ZMod.val_lt t))
  have hrt' : r.val ≠ t.val := fun h => hrt (ZMod.val_injective 9 h)
  have hadm : (Nat.blt 0 r.val && Nat.blt 0 t.val && !Nat.beq r.val t.val) = true := by
    have hrtb : Nat.beq r.val t.val = false := beq_false_of_ne hrt'
    simp [val_pos hr₀, val_pos ht₀, hrtb]
  simp only [hadm, Bool.not_true, Bool.false_or, hitTwo, List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨c, hc, x, hx, y, hy, heq⟩ := h
  have hlabel {v : ℕ} (hv : v ∈ [0, r.val, t.val]) : (v : ZMod 9) ∈ A := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simpa only [Nat.cast_zero, ZMod.natCast_zmod_val]
  have hs := cast_eq_three heq
  push_cast at hs
  exact hs ▸ Finset.add_mem_add (Finset.add_mem_add (hwC c hc) (hlabel hx)) (hlabel hy)

/-- At target three or six, adjoining two distinct nonzero labels to the doubled-omitting
four-label support reaches the target. -/
theorem orderNine_mem_add_add {C A : Finset (ZMod 9)} {b r t : ZMod 9}
    (hb : b = 3 ∨ b = 6) (hC₀ : 0 ∈ C) (hC : C.card = 4) (hA₀ : 0 ∈ A)
    (hmiss : b ∉ C + C) (hr : r ∈ A) (ht : t ∈ A)
    (hr₀ : r ≠ 0) (ht₀ : t ≠ 0) (hrt : r ≠ t) : b ∈ C + A + A := by
  rcases hb with rfl | rfl
  · exact three_mem_add_add hC₀ hC hA₀ hmiss hr ht hr₀ ht₀ hrt
  let D := C.image (fun x => -x)
  let B := A.image (fun x => -x)
  have hD₀ : 0 ∈ D := Finset.mem_image.mpr ⟨0, hC₀, neg_zero⟩
  have hB₀ : 0 ∈ B := Finset.mem_image.mpr ⟨0, hA₀, neg_zero⟩
  have hn : -(3 : ZMod 9) = 6 := by decide
  have hDcard : D.card = 4 := by rw [Finset.card_image_of_injective _ neg_injective, hC]
  have hDmiss : (3 : ZMod 9) ∉ D + D := by
    intro h
    obtain ⟨x', hx', y', hy', heq⟩ := Finset.mem_add.mp h
    change x' ∈ C.image (fun z => -z) at hx'
    change y' ∈ C.image (fun z => -z) at hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    have hsum : x + y = 6 := by rw [← hn, ← heq, neg_add, neg_neg, neg_neg]
    apply hmiss
    rw [← hsum]
    exact Finset.add_mem_add hx hy
  have h := three_mem_add_add hD₀ hDcard hB₀ hDmiss
    (Finset.mem_image.mpr ⟨r, hr, rfl⟩) (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    (fun h => hr₀ (neg_eq_zero.mp h)) (fun h => ht₀ (neg_eq_zero.mp h))
    (fun h => hrt (neg_injective h))
  obtain ⟨_, hdx, y', hy', heq⟩ := Finset.mem_add.mp h
  obtain ⟨d', hd', x', hx', rfl⟩ := Finset.mem_add.mp hdx
  change d' ∈ C.image (fun z => -z) at hd'
  change x' ∈ A.image (fun z => -z) at hx'
  change y' ∈ A.image (fun z => -z) at hy'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  have hsum : d + x + y = 6 := by rw [← hn, ← heq, neg_add, neg_add, neg_neg, neg_neg, neg_neg]
  rw [← hsum]
  exact Finset.add_mem_add (Finset.add_mem_add hd hx) hy

private theorem direct_three (r : ZMod 9) (hr : r ≠ 0) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 6 ∧ h • r = 3 := by
  let i := r.val - 1
  have hpos := val_pos hr
  have hval := ZMod.val_lt r
  have hi : i < 8 := by dsimp [i]; omega
  have hir : i + 1 = r.val := by dsimp [i]; omega
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hits_ok).2 i (List.mem_range.mpr hi)
  let k := hits[i]?.getD 0
  change (Nat.blt 0 k && Nat.ble k 6 && Nat.beq ((k * (i + 1)) % 9) 3) = true at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  refine ⟨k, h.1.1, h.1.2, ?_⟩
  have hcast := cast_eq_three h.2
  rw [hir, Nat.cast_mul, ZMod.natCast_zmod_val] at hcast
  simpa [nsmul_eq_mul] using hcast

/-- Any nonzero label reaches target three or six in at most six copies. -/
theorem orderNine_directHit (r b : ZMod 9) (hr : r ≠ 0) (hb : b = 3 ∨ b = 6) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 6 ∧ h • r = b := by
  rcases hb with rfl | rfl
  · exact direct_three r hr
  obtain ⟨h, hh, hh', heq⟩ := direct_three (-r) (fun h => hr (neg_eq_zero.mp h))
  refine ⟨h, hh, hh', ?_⟩
  rw [smul_neg] at heq
  simpa [show -(3 : ZMod 9) = 6 by decide] using congrArg Neg.neg heq

end Erdos361.Certificates.P8Low
