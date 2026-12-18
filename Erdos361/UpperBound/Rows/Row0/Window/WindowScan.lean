module

public import Erdos361.UpperBound.Rows.Row0.Window.CoverCases
public import Erdos361.Certificates.T4Generator.HighRate
import Mathlib.Data.Finset.Sort

/-! # Exhaustion of the possible projected supports -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

open Certificates.T4Generator (highSearch highSearch_complete highSearch_root
  maskNsmul maskSet_maskNsmul)
open Certificates.T4Receivers (maskSet maskSet_or maskSet_oneBit)
open Certificates.T4Exclusion (countMask card_maskSet)

/-- Where a generator is normalized to one, start the same search with both bits set. -/
private theorem from_pair {e k b q : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (he : 1 < e) (hb : b < e) (hz : 0 ∈ B) (ho : 1 ∈ B) (hr : B.card = k + 2)
    (hm : (b : ZMod e) ∉ q • B) :
    ∃ a ∈ highSearch e b q k 2 3, maskSet e a = B := by
  let X := ({0, 1} : Finset (ZMod e))
  let xs := ((B \ X).image ZMod.val).sort
  have hX : maskSet e 3 = X := by
    rw [show 3 = (2 ^ 0 ||| 2 ^ 1 : ℕ) by decide, maskSet_or, maskSet_oneBit (NeZero.pos e),
      maskSet_oneBit he, Nat.cast_zero, Nat.cast_one, Finset.singleton_union]
  have hsub : X ⊆ B := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr ho)
  have hne : (0 : ZMod e) ≠ 1 := by
    intro h
    have h' : ((1 : ℕ) : ZMod e) = 0 := by simpa using h.symm
    exact (not_le.mpr he) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 e).mp h'))
  have hlen : xs.length = k := by
    unfold xs
    rw [Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective e),
      Finset.card_sdiff_of_subset hsub, hr, show X.card = 2 by simp [X, hne]]
    omega
  have hmem (i : ℕ) (hi : i ∈ xs) : 2 ≤ i ∧ i < e := by
    unfold xs at hi
    rw [Finset.mem_sort] at hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨?_, ZMod.val_lt x⟩
    have hn := (Finset.mem_sdiff.mp hx).2
    by_contra! h
    have hc := ZMod.natCast_zmod_val x
    rcases (show x.val = 0 ∨ x.val = 1 by omega) with h0 | h1
    · rw [h0, Nat.cast_zero] at hc
      exact hn (by simp [X, ← hc])
    · rw [h1, Nat.cast_one] at hc
      exact hn (by simp [X, ← hc])
  have hcover : B = X ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e) := by
    unfold xs
    rw [Finset.sort_toFinset, Finset.image_image]
    simp only [Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
    exact (Finset.union_sdiff_of_subset hsub).symm
  simpa only [hlen] using highSearch_complete hb xs 2 hX
    (Finset.sortedLT_sort _).pairwise hmem hcover hm

/-- At orders 18 and 24 the support needs only its zero. -/
def scanWindow (e r q : ℕ) : List (ℕ × ℕ) :=
  ((List.range e).filter fun b => b % (Nat.gcd 60060 e) == 0).flatMap fun b =>
    let masks := if e = 18 ∨ e = 24 then highSearch e b q (r - 1) 1 1
      else highSearch e b q (r - 2) 2 3
    (masks.filter fun m => Nat.ble (q * r) (countMask e (maskNsmul e m q) + (q - 1))).map
      fun m => (b, m)

/-- The search contains every possible normalized support and omitted target. -/
theorem scanWindow_complete {e r q : ℕ} [NeZero e] {B : Finset (ZMod e)} {b : ZMod e}
    (he : 1 < e) (hr : 2 ≤ r) (hcard : B.card = r) (hzero : 0 ∈ B)
    (hnorm : e ≠ 18 → e ≠ 24 → 1 ∈ B) (hb : Nat.gcd 60060 e ∣ b.val)
    (hmiss : b ∉ q • B) (hgrow : q * r ≤ (q • B).card + (q - 1)) :
    ∃ m, (b.val, m) ∈ scanWindow e r q ∧ maskSet e m = B := by
  have hmiss' : (b.val : ZMod e) ∉ q • B := by simpa using hmiss
  have hsearch : ∃ m ∈ (if e = 18 ∨ e = 24 then highSearch e b.val q (r - 1) 1 1
      else highSearch e b.val q (r - 2) 2 3), maskSet e m = B := by
    split
    · exact highSearch_root (ZMod.val_lt b) hzero (by omega) hmiss'
    · exact from_pair he (ZMod.val_lt b) hzero (hnorm (by tauto) (by tauto)) (by omega) hmiss'
  obtain ⟨m, hm, hB⟩ := hsearch
  refine ⟨m, List.mem_flatMap.mpr ⟨b.val, List.mem_filter.mpr
    ⟨List.mem_range.mpr (ZMod.val_lt b), beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hb)⟩, ?_⟩, hB⟩
  refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
  rwa [Nat.ble_eq, ← card_maskSet, maskSet_maskNsmul, hB]

def CoversScan (e r q : ℕ) [NeZero e] : Prop :=
  ∀ b m : ℕ, (b, m) ∈ scanWindow e r q → CoveredFrom (maskSet e m) b q

end Erdos361.Row0
