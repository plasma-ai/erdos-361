module

public import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.Shared.Window

/-! # Exact half-strip count

Split a physical interval into complete periods and a remainder. The complete periods
charge half their length. The remainder charges its length or half a period, whichever
is smaller. A single endpoint allowance suffices for the whole interval.
-/

@[expose] public section

namespace Erdos361

open Shared

/-- Twice the strip length available to a label whose phases are at most half full. -/
def halfStripLength (x w : ℕ) : ℕ :=
  x * (w / x) + min x (2 * (w % x))

/-- Translating the width by one period adds one period to the doubled strip length. -/
theorem halfStripLength_add_period {x : ℕ} (hx : 0 < x) (w : ℕ) :
    halfStripLength x (w + x) = halfStripLength x w + x := by
  rw [halfStripLength, halfStripLength, Nat.add_div_right _ hx, Nat.add_mod_right, Nat.mul_succ]
  omega

/-- The count in a partial-period strip uses its actual width and the window fiber size. -/
theorem card_labelMembers_le_exact_halfStrip {S : AddSubmonoid ℕ} {x d L E : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x) {c : ZMod d}
    (hL : ∀ y ∈ labelMembers S E d c, L ≤ y)
    (hfib : 2 * (windowFiber S x d E c).card ≤ x / d) :
    2 * (d * (labelMembers S E d c).card) ≤ halfStripLength x (E - L) + 2 * d := by
  classical
  induction E using Nat.strong_induction_on with
  | _ E ih =>
  -- The members in the last window belong to its fiber.
  have hwin : ((labelMembers S E d c).filter fun y => E < y + x).card ≤
      (windowFiber S x d E c).card := by
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨hy, hyx⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
    exact Finset.mem_filter.mpr ⟨mem_lastWindow.mpr ⟨hyE, hyx⟩, hyc, hyS⟩
  have hwin' : 2 * (d * ((labelMembers S E d c).filter fun y => E < y + x).card) ≤ x := by
    have h := Nat.mul_le_mul_left d ((Nat.mul_le_mul_left 2 hwin).trans hfib)
    rw [Nat.mul_div_cancel' hdx] at h
    simpa only [Nat.mul_left_comm] using h
  rcases lt_or_ge E (L + x) with hE | hE
  · -- All members lie both in the last window and in the shorter strip.
    have hall : (labelMembers S E d c).filter (fun y => E < y + x) = labelMembers S E d c :=
      Finset.filter_true_of_mem fun y hy => by have := hL y hy; omega
    rw [hall] at hwin'
    have hlen := card_mul_le_of_same_label (lo := L) (hi := E) hd (labelMembers S E d c) c
      fun y hy => ⟨hL y hy, (mem_labelMembers.mp hy).2.1, (mem_labelMembers.mp hy).2.2.2⟩
    have hw : E - L < x := by omega
    rw [halfStripLength, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, Nat.mul_zero, Nat.zero_add]
    rcases le_total x (2 * (E - L)) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  · -- Remove one complete period and apply the same comparison to the prefix below it.
    have hsplit : labelMembers S E d c ⊆ labelMembers S (E - x) d c ∪
        (labelMembers S E d c).filter fun y => E < y + x := by
      intro y hy
      by_cases hyx : E < y + x
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyx⟩)
      · obtain ⟨h1, -, hyS, hyc⟩ := mem_labelMembers.mp hy
        exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨h1, by omega, hyS, hyc⟩)
    have hsub : labelMembers S (E - x) d c ⊆ labelMembers S E d c := fun y hy => by
      obtain ⟨h1, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
      exact mem_labelMembers.mpr ⟨h1, by omega, hyS, hyc⟩
    have hrec := ih (E - x) (by omega) (fun y hy => hL y (hsub hy))
      ((Nat.mul_le_mul_left 2 (windowFiber_card_mono_cutoff hxS hx hdx (Nat.sub_le E x) c)).trans
        hfib)
    have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hmul := Nat.mul_le_mul_left d hcard
    rw [Nat.mul_add] at hmul
    rw [show E - L = (E - x - L) + x by omega, halfStripLength_add_period hx]
    omega

/-- The strip after the first period and two strips of half the cutoff fit within one full
cutoff of occupied length. -/
theorem halfStripLength_sub_add_twice_half_le {x E : ℕ} (hx : 0 < x) (hxE : x ≤ E) :
    halfStripLength x (E - x) + 2 * halfStripLength x (E / 2) ≤ 2 * E := by
  have h := halfStripLength_add_period hx (E - x)
  rw [Nat.sub_add_cancel hxE] at h
  suffices halfStripLength x E + 2 * halfStripLength x (E / 2) ≤ 2 * E + x by omega
  set q := E / 2 / x
  set r := E / 2 % x
  set t := E % 2
  have hr : r < x := Nat.mod_lt _ hx
  have ht : t < 2 := Nat.mod_lt _ (by norm_num)
  have hm : E / 2 = x * q + r := by
    change E / 2 = x * (E / 2 / x) + E / 2 % x
    rw [Nat.add_comm, Nat.mod_add_div]
  have hE : E = 2 * (x * q) + (2 * r + t) := by
    calc E = E % 2 + 2 * (E / 2) := (Nat.mod_add_div E 2).symm
      _ = _ := by rw [hm]; change t + 2 * (x * q + r) = _; omega
  have hq : x * (2 * q) = 2 * (x * q) := by ring
  have hq' : 2 * q * x = 2 * (x * q) := by ring
  have hhalf : halfStripLength x (E / 2) = x * q + min x (2 * r) := rfl
  rw [hhalf]
  rcases lt_or_ge (2 * r + t) x with hr' | hr'
  · have hdiv : E / x = 2 * q := by
      apply Nat.div_eq_of_lt_le
      · rw [hq']
        omega
      · rw [Nat.add_mul, Nat.one_mul, hq']
        omega
    rw [halfStripLength, hdiv, hq]
    have hminL := min_le_left x (2 * (E % x))
    have hminR := min_le_right x (2 * r)
    omega
  · have hdiv : E / x = 2 * q + 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.add_mul, Nat.one_mul, hq']
        omega
      · simp only [Nat.add_mul, Nat.one_mul, hq']
        omega
    have hmod : E % x = 2 * r + t - x := by
      have he := Nat.mod_add_div E x
      rw [hdiv, Nat.mul_add, Nat.mul_one, hq] at he
      omega
    rw [halfStripLength, hdiv, hmod, Nat.mul_add, Nat.mul_one, hq]
    have hminL := min_le_right x (2 * (2 * r + t - x))
    have hminR := min_le_left x (2 * r)
    omega

end Erdos361
