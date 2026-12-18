module

public import Erdos361.Certificates.Row16G15Small.Data
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.Certificates.Dense.Sound

/-! # From checked residue words to the two small saturated quotient exclusions -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row16G15Small

open Row17Dense.Kernel (level)

/-- An exact target equality after reduction gives equality in the quotient. -/
theorem cast_eq_of_mod {d v : ℕ} [NeZero d] {b : ZMod d}
    (h : v % d = b.val) : (v : ZMod d) = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' v b.val d).mpr
    (h.trans (Nat.mod_eq_of_lt (ZMod.val_lt b)).symm)
  simpa only [ZMod.natCast_zmod_val] using h'

/-- A support containing zero and omitting the doubled target occurs on its
closed nonzero level. -/
theorem support_level {d : ℕ} [NeZero d] (C : Finset (ZMod d)) (b : ZMod d)
    (h₀ : 0 ∈ C) (hmiss : b ∉ C + C) :
    ∃ E : List ℕ, E ∈ level d b.val (C.card - 1) ∧ ∀ x ∈ 0 :: E, (x : ZMod d) ∈ C := by
  classical
  let V := (C.erase 0).image ZMod.val
  let E := V.sort (· ≤ ·)
  have hcard : E.length = C.card - 1 := by
    simp [E, V, Finset.card_image_of_injective _ (ZMod.val_injective d), Finset.card_erase_of_mem h₀]
  have hcast (x : ℕ) (hx : x ∈ 0 :: E) : (x : ZMod d) ∈ C := by
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa using h₀
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
      simpa only [ZMod.natCast_zmod_val] using (Finset.mem_erase.mp hc).2
  refine ⟨E, ?_, hcast⟩
  rw [← hcard]
  apply Row17Dense.mem_level E (Dense.sort_pairwise V)
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
    exact ⟨Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hc).1 ((ZMod.val_eq_zero _).mp h)),
      ZMod.val_lt _⟩
  · intro x hx y hy h
    apply hmiss
    refine Finset.mem_add.mpr ⟨(x : ZMod d), hcast x hx, (y : ZMod d), hcast y hy, ?_⟩
    exact_mod_cast (show ((x + y : ℕ) : ZMod d) = b from cast_eq_of_mod h)

private theorem pairHit_sound {d : ℕ} [NeZero d] {C : Finset (ZMod d)} {E : List ℕ}
    {b r t : ZMod d} (hE : ∀ c ∈ 0 :: E, (c : ZMod d) ∈ C)
    (h : pairHit d b.val E r.val t.val = true) :
    ∃ c ∈ C, ∃ x ∈ ({0, r, t} : Finset (ZMod d)), ∃ y ∈ ({0, r, t} : Finset (ZMod d)),
      c + x + y = b := by
  obtain ⟨c, hc, hi⟩ := List.any_eq_true.mp h
  obtain ⟨x, hx, hj⟩ := List.any_eq_true.mp hi
  obtain ⟨y, hy, hh⟩ := List.any_eq_true.mp hj
  have hmem (v : ℕ) (hv : v ∈ [0, r.val, t.val]) : (v : ZMod d) ∈ ({0, r, t} : Finset (ZMod d)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  refine ⟨(c : ZMod d), hE c hc, (x : ZMod d), hmem x hx, (y : ZMod d), hmem y hy, ?_⟩
  simpa only [Nat.cast_add] using cast_eq_of_mod (Nat.beq_eq.mp hh)

private theorem mem_range_nonzero {d : ℕ} [NeZero d] {r : ZMod d} (hr : r ≠ 0) :
    r.val ∈ List.range' 1 (d - 1) := by
  have hn : 0 < r.val := Nat.pos_of_ne_zero fun h => hr ((ZMod.val_eq_zero _).mp h)
  have hlt := ZMod.val_lt r
  rw [List.mem_range'_1]
  omega

/-- If a companion survives the two-copy test at order seven, a supported
shorter word and a direct missing word have the stated arity ratio. -/
theorem seven_arities {C : Finset (ZMod 7)} {b r : ZMod 7} (hb : b ≠ 0) (hr : r ≠ 0)
    (h₀ : 0 ∈ C) (hcard : C.card = 3) (hmiss : b ∉ C + C)
    (hshort : ∀ c ∈ C, ∀ x ∈ ({0, r} : Finset (ZMod 7)),
      ∀ y ∈ ({0, r} : Finset (ZMod 7)), c + x + y ≠ b) :
    ∃ h k : ℕ, 4 ≤ h ∧ h ≤ 6 ∧ 0 < k ∧ 4 * k ≤ 3 * h ∧ h • r = b ∧ b - k • r ∈ C := by
  obtain ⟨E, hE, hcast⟩ := support_level C b h₀ hmiss
  rw [hcard] at hE
  have hb' : b.val ∈ List.range' 1 6 := mem_range_nonzero hb
  have hr' : r.val ∈ List.range' 1 6 := mem_range_nonzero hr
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    seven_data_ok b.val hb') E hE) r.val hr'
  rw [Bool.or_eq_true] at h
  rcases h with hh | hh
  · obtain ⟨c, hc, x, hx, y, hy, heq⟩ := pairHit_sound hcast hh
    exact (hshort c hc x (by simpa using hx) y (by simpa using hy) heq).elim
  · obtain ⟨R, _, hR⟩ := List.any_eq_true.mp hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hR
    obtain ⟨⟨⟨hRb, hRE⟩, hRr⟩, hRok⟩ := hR
    simp only [sevenRowOK, Bool.and_eq_true, decide_eq_true_eq] at hRok
    obtain ⟨⟨⟨⟨⟨h₄, h₆⟩, hk⟩, hratio⟩, hhit⟩, htail⟩ := hRok
    obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp htail
    refine ⟨R.direct, R.tail, h₄, h₆, hk, hratio, ?_, ?_⟩
    · rw [hRb, hRr] at hhit
      simpa only [Nat.cast_mul, nsmul_eq_mul, ZMod.natCast_zmod_val] using
        cast_eq_of_mod (Nat.beq_eq.mp hhit)
    · rw [hRE] at hc
      have hh := Nat.beq_eq.mp hEq
      rw [hRb, hRr] at hh
      have hword : (c : ZMod 7) + R.tail • r = b := by
        simpa only [Nat.cast_add, Nat.cast_mul, nsmul_eq_mul, ZMod.natCast_zmod_val] using
          cast_eq_of_mod hh
      rw [← eq_sub_of_add_eq hword]
      exact hcast c hc

/-- Two distinct active companions in a saturated order-nine support admit
a two-slot hit. Both possible nonzero target values are covered. -/
theorem nine_pair {C : Finset (ZMod 9)} {b r t : ZMod 9} (hb : ZMod.val b = 3 ∨ ZMod.val b = 6)
    (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t)
    (h₀ : 0 ∈ C) (hcard : C.card = 4) (hmiss : b ∉ C + C) :
    ∃ c ∈ C, ∃ x ∈ ({0, r, t} : Finset (ZMod 9)), ∃ y ∈ ({0, r, t} : Finset (ZMod 9)),
      c + x + y = b := by
  obtain ⟨E, hE, hcast⟩ := support_level C b h₀ hmiss
  rw [hcard] at hE
  have hb' : b.val ∈ ([3, 6] : List ℕ) := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp nine_data_ok b.val hb') E hE
  have H {u v : ZMod 9} (hu : u ≠ 0) (hlt : u.val < v.val) :
      ∃ c ∈ C, ∃ x ∈ ({0, u, v} : Finset (ZMod 9)), ∃ y ∈ ({0, u, v} : Finset (ZMod 9)),
        c + x + y = b := by
    have huv : v.val ∈ List.range' (u.val + 1) (8 - u.val) := by
      have hv₉ := ZMod.val_lt v
      rw [List.mem_range'_1]
      omega
    exact pairHit_sound hcast (List.all_eq_true.mp
      (List.all_eq_true.mp h u.val (mem_range_nonzero hu)) v.val huv)
  rcases lt_or_gt_of_ne (fun h => hne (ZMod.val_injective 9 h)) with hlt | hlt
  · exact H hr hlt
  · have heq : ({0, t, r} : Finset (ZMod 9)) = {0, r, t} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    simpa only [heq] using H ht hlt

end Erdos361.Certificates.Row16G15Small
