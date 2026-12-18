module

public import Erdos361.UpperBound.Anchors.A15.TripledQuotient
public import Erdos361.UpperBound.Rows.Row20.Basic
import Mathlib.Algebra.Field.ZMod

/-! # The exceptional orders in an all-420 tripled pair -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row20

private theorem check_short_order : ∀ e : Fin 44, 0 < e.val → ¬ e.val ∣ 420 →
    4 * e.val < 11 * ((e.val + 1) / 3 + 1) → e.val = 8 ∨ e.val = 11 ∨ ¬ e.val ∣ 4620 := by
  decide +kernel

/-- The all-420 rounded ranks at `4 / 11` leave order eight, a saturated order-eleven
core, or a saturated order from the deeper `179 / 500` list. -/
theorem shortTripled_rank_split {e r k : ℕ} (he₀ : 0 < e) (he : ¬ e ∣ 420)
    (hr : r ≤ (e + 1) / 3) (hk : k ≤ r + 1) (hlarge : 4 * e < 11 * k) :
    e = 8 ∨ (e = 11 ∧ r = 4 ∧ k = 5) ∨
      (¬ e ∣ 4620 ∧ e ∈ A15.deepTripledOrders ∧ r = (e + 1) / 3 ∧ k = r + 1) := by
  have hel : e < 44 := by omega
  have hcap : 4 * e < 11 * ((e + 1) / 3 + 1) := by omega
  rcases check_short_order ⟨e, hel⟩ he₀ he hcap with h8 | h11 | h4620
  · exact Or.inl h8
  · change e = 11 at h11
    exact Or.inr (Or.inl ⟨h11, by omega, by omega⟩)
  · rcases A15.deepTripled_rank_saturated he₀ h4620 hr hk (by omega) with h8 | ⟨he', hr', hk'⟩
    · exact Or.inl h8
    · exact Or.inr (Or.inr ⟨h4620, he', hr', by omega⟩)

/-- On multiples of 420 that are not divisible by eight, the target is four
in the order-eight quotient. -/
theorem shortTripled_orderEight_target {n : ℕ} (hn : 420 ∣ n) (h8 : ¬ 8 ∣ n) : (n : ZMod 8) = 4 := by
  have h4 := (by decide : 4 ∣ 420).trans hn
  have hmod : n % 8 = 4 := by omega
  exact (ZMod.natCast_eq_natCast_iff n 4 8).mpr (by simpa [Nat.ModEq] using hmod)

/-- In the order-eight case, the nested smaller support is zero alone.
The larger support has one or two nonzero labels, each with a pure fourfold hit. -/
theorem shortTripled_orderEight_slots {X Y : Finset (ZMod 8)} (hX : 0 ∈ X) (hXY : X ⊆ Y)
    (hmiss : (4 : ZMod 8) ∉ (X + Y) + (X + Y) + (X + Y))
    (hrank : X.card + Y.card ≤ 4) (hlarge : 4 * 8 < 11 * (X.card + Y.card)) :
    X = {0} ∧ (Y.card = 2 ∨ Y.card = 3) ∧
      (∀ r ∈ Y, r ≠ 0 → (4 : ZMod 8) * r = 4) ∧ ∀ r ∈ Y, 4 - r ∉ Y := by
  have hY := hXY hX
  have hword : ∀ r : ZMod 8, r ≠ 0 →
      (4 : ZMod 8) ∈ ({0, r, r + r} : Finset (ZMod 8)) + {0, r, r + r} + {0, r, r + r} := by
    decide +kernel
  have hX' : X = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hX, ?_⟩
    intro r hr
    by_contra hne
    have hsub : ({0, r, r + r} : Finset (ZMod 8)) ⊆ X + Y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · subst z
        exact Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
      · subst z
        exact Finset.mem_add.mpr ⟨r, hr, 0, hY, add_zero _⟩
      · subst z
        exact Finset.mem_add.mpr ⟨r, hr, r, hXY hr, rfl⟩
    exact hmiss (Finset.add_subset_add (Finset.add_subset_add hsub hsub) hsub (hword r hne))
  have hYr : Y.card = 2 ∨ Y.card = 3 := by
    simp only [hX', Finset.card_singleton] at hrank hlarge
    omega
  have hsubY : Y ⊆ X + Y := fun z hz => Finset.mem_add.mpr ⟨0, hX, z, hz, zero_add _⟩
  refine ⟨hX', hYr, ?_, ?_⟩
  · intro r hr hne
    have hodd : ∀ r : ZMod 8, r ≠ 0 →
        (4 : ZMod 8) ∉ ({0, r} : Finset (ZMod 8)) + {0, r} + {0, r} → (4 : ZMod 8) * r = 4 := by
      decide +kernel
    apply hodd r hne
    have hsub : ({0, r} : Finset (ZMod 8)) ⊆ X + Y :=
      (Finset.insert_subset_iff.mpr ⟨hY, Finset.singleton_subset_iff.mpr hr⟩).trans hsubY
    exact fun h => hmiss (Finset.add_subset_add (Finset.add_subset_add hsub hsub) hsub h)
  · intro r hr hcompl
    have h4 : (4 : ZMod 8) ∈ (X + Y) + (X + Y) :=
      Finset.mem_add.mpr ⟨4 - r, hsubY hcompl, r, hsubY hr, sub_add_cancel _ _⟩
    exact hmiss (Finset.mem_add.mpr ⟨4, h4, 0, hsubY hY, add_zero _⟩)

/-- A thin zero slot in the four-slot case still has density above `91 / 250`
inside its kernel. If its triple sum is proper, the rounded rank bound
accommodates that density only at the full rank of an index two, five or
eight quotient. -/
theorem shortTripled_orderEight_thin_quotient {d r : ℕ} (hd : 2 ≤ d)
    (hr : r ≤ (d + 1) / 3) (hlarge : 91 * d < 250 * r) : 3 * r = d + 1 ∧ d ≤ 8 := by
  omega

/-- The first four-label order-eleven core with omitted target `b`. -/
def firstElevenCore (b : ZMod 11) : Finset (ZMod 11) := {0, 3 * b, 5 * b, 8 * b}

/-- The second four-label order-eleven core with omitted target `b`. -/
def secondElevenCore (b : ZMod 11) : Finset (ZMod 11) := {0, 8 * b, 9 * b, 10 * b}

private theorem literalEleven : ∀ x y z : ZMod 11,
    let D : Finset (ZMod 11) := {0, x, y, z}
    D.card = 4 → (1 : ZMod 11) ∉ D + D + D →
      D = firstElevenCore 1 ∨ D = secondElevenCore 1 := by
  decide +kernel

/-- The two normalized supports are the only four-label order-eleven cores containing
zero and omitting a nonzero target in their third sumset. -/
theorem orderElevenCore_shape (Q : Finset (ZMod 11)) {b : ZMod 11} (hb : b ≠ 0)
    (hzero : 0 ∈ Q) (hcard : Q.card = 4) (hmiss : b ∉ Q + Q + Q) :
    Q = firstElevenCore b ∨ Q = secondElevenCore b := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let f (x : ZMod 11) := b⁻¹ * x
  let D := Q.image f
  have hunit : b⁻¹ ≠ 0 := inv_ne_zero hb
  have hinj : Function.Injective f := fun _ _ h => mul_left_cancel₀ hunit h
  have hcard' : D.card = 4 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero' : 0 ∈ D := Finset.mem_image.mpr ⟨0, hzero, mul_zero _⟩
  have hmiss' : (1 : ZMod 11) ∉ D + D + D := by
    intro h
    obtain ⟨xy, hxy, z', hz', hsum⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', y', hy', hxy'⟩ := Finset.mem_add.mp hxy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hxyz : x + y + z = b := hinj (by
      simp only [f, mul_add, inv_mul_cancel₀ hb]
      rwa [hxy'])
    exact hmiss (Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, hxyz⟩)
  have hErase : (D.erase 0).card = 3 := by rw [Finset.card_erase_of_mem hzero', hcard']
  obtain ⟨x, y, z, -, -, -, hErase'⟩ := Finset.card_eq_three.mp hErase
  have hD : D = {0, x, y, z} := by rw [← Finset.insert_erase hzero', hErase']
  have hh : D = firstElevenCore 1 ∨ D = secondElevenCore 1 := by
    rw [hD] at hcard' hmiss' ⊢
    exact literalEleven x y z hcard' hmiss'
  have hback : D.image (b * ·) = Q := by
    change (Q.image f).image (b * ·) = Q
    rw [Finset.image_image]
    have hcomp : (b * ·) ∘ f = id := by
      funext x
      simp [f, ← mul_assoc, mul_inv_cancel₀ hb]
    rw [hcomp, Finset.image_id]
  rcases hh with hh | hh
  · rw [hh] at hback
    exact Or.inl (by simpa [firstElevenCore, mul_comm] using hback.symm)
  · rw [hh] at hback
    exact Or.inr (by simpa [secondElevenCore, mul_comm] using hback.symm)

/-- For either order-eleven core the labels avoiding the reflected doubled support
are precisely the original core labels. -/
theorem orderElevenCore_complement (b r : ZMod 11) (hb : b ≠ 0) :
    (b - r ∉ firstElevenCore b + firstElevenCore b ↔ r ∈ firstElevenCore b) ∧
    (b - r ∉ secondElevenCore b + secondElevenCore b ↔ r ∈ secondElevenCore b) := by
  have h : ∀ b r : ZMod 11, b ≠ 0 →
      (b - r ∉ firstElevenCore b + firstElevenCore b ↔ r ∈ firstElevenCore b) ∧
      (b - r ∉ secondElevenCore b + secondElevenCore b ↔ r ∈ secondElevenCore b) := by decide +kernel
  exact h b r hb

end Erdos361.Row20
