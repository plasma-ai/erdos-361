module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrime
public import Erdos361.UpperBound.Rows.T6.PrimeCoverage

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.Field.ZMod

/-! # Coverage of prime tripled cores by stored representatives -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.TripledPrime

open Shared A15 T6 Erdos361.Certificates.T6TripledWidths

/-- Search at target one, allowing each core to match a stored representative
after multiplying by the representative's target. -/
def unitCovered (p k : ℕ) : Bool :=
  (searchLevel p 1 k).all fun l => knownKeys.any fun c => decide
    (c.order = p ∧ 0 < c.target ∧ c.target < p ∧
      coreSet p c.support = (coreSet p (0 :: l)).image (fun z => (c.target : ZMod p) * z))

private theorem core_at_search_level {p k : ℕ} [NeZero p] {C : Finset (ZMod p)} (hcard : C.card = k + 1)
    (hzero : 0 ∈ C) (hmiss : (1 : ZMod p) ∉ C + C + C) :
    ∃ l ∈ searchLevel p 1 k, coreSet p (0 :: l) = C := by
  let F := C.image ZMod.val
  let l := (F.erase 0).sort (· ≤ ·)
  have hF₀ : (0 : ℕ) ∈ F := Finset.mem_image.mpr ⟨0, hzero, ZMod.val_zero⟩
  have hlist : (0 :: l).toFinset = F := by
    rw [List.toFinset_cons, Finset.sort_toFinset, Finset.insert_erase hF₀]
  have hcardF : F.card = k + 1 := (Finset.card_image_of_injective _ (ZMod.val_injective p)).trans hcard
  have hlen : l.length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hF₀, hcardF]
    omega
  have hlabels (r : ℕ) (hr : r ∈ l) : 0 < r ∧ r < p := by
    obtain ⟨hne, hrF⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hr)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hrF
    exact ⟨Nat.pos_of_ne_zero hne, w.val_lt⟩
  have hmem (r : ℕ) (hr : r ∈ 0 :: l) : (r : ZMod p) ∈ C := by
    have hrF : r ∈ F := hlist ▸ List.mem_toFinset.mpr hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hrF
    simpa only [ZMod.natCast_zmod_val] using hw
  have hbad (x : ℕ) (hx : x ∈ 0 :: l) (y : ℕ) (hy : y ∈ 0 :: l) (z : ℕ) (hz : z ∈ 0 :: l) :
      (x + y + z) % p ≠ 1 := by
    intro h
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] at hcast
    exact hmiss (Finset.mem_add.mpr ⟨(x : ZMod p) + y,
      Finset.mem_add.mpr ⟨x, hmem x hx, y, hmem y hy, rfl⟩, z, hmem z hz, hcast⟩)
  have hlevel := Erdos361.Certificates.Dense.mem_levels (searchLevel p 1) rfl (fun _ => rfl) l
    (Erdos361.Certificates.Dense.sort_pairwise _) hlabels hbad
  refine ⟨l, hlen ▸ hlevel, ?_⟩
  rw [coreSet, hlist, Finset.image_image]
  have hid : (Nat.cast : ℕ → ZMod p) ∘ ZMod.val = id := funext ZMod.natCast_zmod_val
  rw [hid, Finset.image_id]

/-- Each fixed nonzero target and core is sent by a unit to a listed
representative, and this same unit transports every full tail. -/
theorem normalize_tails_to_representative {p k : ℕ} [Fact p.Prime] {H : ℕ → ℚ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} (hcover : unitCovered p k = true)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod p) r (H j : ℝ)) :
    ∃ (t : ℕ) (l : List ℕ) (v : ℕ), ⟨p, t, l⟩ ∈ knownKeys ∧ (t : ZMod p) ≠ 0 ∧
      0 ∈ coreSet p l ∧ IsUnit (v : ZMod p) ∧
      (∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = t) ∧
      ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet p l),
        ProfileTail U S (v : ZMod p) r (H j : ℝ) := by
  have hb : b ≠ 0 := by
    intro h
    have hz : 0 ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (h.symm ▸ (Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩ : (0 : ZMod p) ∈ C + C + C))
  let f (z : ZMod p) := b⁻¹ * z
  let C₁ := C.image f
  have hinj : Function.Injective f := fun _ _ h => mul_left_cancel₀ (inv_ne_zero hb) h
  have hcard₁ : C₁.card = k + 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero₁ : 0 ∈ C₁ := Finset.mem_image.mpr ⟨0, hzero, mul_zero _⟩
  have hmiss₁ : (1 : ZMod p) ∉ C₁ + C₁ + C₁ := by
    intro h
    obtain ⟨s, hs, z', hz', hsum⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', y', hy', hxy⟩ := Finset.mem_add.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hxyz : x + y + z = b := hinj (by
      simp only [f, mul_add, inv_mul_cancel₀ hb]
      rwa [hxy])
    exact hmiss (Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, hxyz⟩)
  obtain ⟨s, hs, hsC⟩ := core_at_search_level hcard₁ hzero₁ hmiss₁
  obtain ⟨⟨e, t, l⟩, hc, hdata⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcover s hs)
  have hdata' := of_decide_eq_true hdata
  change e = p ∧ 0 < t ∧ t < p ∧
    coreSet p l = (coreSet p (0 :: s)).image (fun z => (t : ZMod p) * z) at hdata'
  obtain ⟨he, ht₀, ht₁, himage⟩ := hdata'
  subst e
  have htn : (t : ZMod p) ≠ 0 := by
    intro h
    have ht : (t : ZMod p).val = t := ZMod.val_natCast_of_lt ht₁
    rw [h, ZMod.val_zero] at ht
    omega
  let u := (t : ZMod p) * b⁻¹
  have hu : u ≠ 0 := mul_ne_zero htn (inv_ne_zero hb)
  let v := u.val
  let ψ : ZMod p →+ ZMod p :=
    { toFun := fun z => u * z
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hv : (v : ZMod p) = u := ZMod.natCast_zmod_val _
  have hunit : IsUnit (v : ZMod p) := hv.symm ▸ isUnit_iff_ne_zero.mpr hu
  have hC : coreSet p l = C.image ψ := by
    rw [himage, hsC, Finset.image_image]
    apply congrArg (fun g : ZMod p → ZMod p => C.image g)
    funext z
    change (t : ZMod p) * (b⁻¹ * z) = ((t : ZMod p) * b⁻¹) * z
    rw [mul_assoc]
  have hnorm : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = t :=
    hbEvent.mono fun _ h => by rw [hv, h, show u * b = t by simp [u, mul_assoc, inv_mul_cancel₀ hb]]
  refine ⟨t, l, v, hc, htn, ?_, hunit, hnorm, ?_⟩
  · rw [hC, ← ψ.map_zero]
    exact Finset.mem_image_of_mem _ hzero
  · intro j hj r hr
    have hImage : (sumFinset (fun _ : Fin j => C)).image ψ = sumFinset (fun _ : Fin j => coreSet p l) := by
      rw [OpenMathAgents.image_sumFinset ψ, hC]
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hImage.symm ▸ hr)
    apply (hraw j hj q hq).transport le_rfl
    intro z hz
    rw [one_mul]
    apply mul_left_cancel₀ hu
    rw [hv] at hz
    exact hz.trans hqr.symm

/-- At the extremal prime orders, Vosper sends each core and target by a unit to
a stored progression, and this same unit transports every full tail. -/
theorem normalize_progression_tails {p : ℕ} [Fact p.Prime] {H : ℕ → ℚ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} (hp : p ∈ primeProgressionOrders)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod p) r (H j : ℝ)) :
    ∃ (t : ℕ) (l : List ℕ) (v : ℕ), ⟨p, t, l⟩ ∈ knownKeys ∧ (t : ZMod p) ≠ 0 ∧
      0 ∈ coreSet p l ∧ IsUnit (v : ZMod p) ∧
      (∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = t) ∧
      ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet p l),
        ProfileTail U S (v : ZMod p) r (H j : ℝ) := by
  have hb : b ≠ 0 := by
    intro h
    have hz : 0 ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (h.symm ▸ (Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩ : (0 : ZMod p) ∈ C + C + C))
  obtain ⟨hsize, hc⟩ : p + 1 = 3 * C.card ∧ 2 ≤ C.card := by
    rw [hcard]
    simp only [primeProgressionOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨u, ⟨e, t, l⟩, hu, hkey, ho, ht, hsupp⟩ :=
    prime_progression_mem_knownKeys Fact.out hp hzero hc hsize hmiss
  dsimp only at ho ht hsupp
  subst e
  have hu₀ : u ≠ 0 := hu.ne_zero
  let v := u.val
  let ψ : ZMod p →+ ZMod p :=
    { toFun := fun z => u * z
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hv : (v : ZMod p) = u := ZMod.natCast_zmod_val _
  have hC : coreSet p l = C.image ψ := by
    rw [coreSet, hsupp, Finset.image_image]
    apply congrArg (fun g : ZMod p → ZMod p => C.image g)
    funext z
    change ((u * z).val : ZMod p) = u * z
    exact ZMod.natCast_zmod_val _
  refine ⟨t, l, v, hkey, ht ▸ mul_ne_zero hu₀ hb, ?_, hv ▸ hu, ?_, ?_⟩
  · rw [hC, ← ψ.map_zero]
    exact Finset.mem_image_of_mem _ hzero
  · exact hbEvent.mono fun _ h => by rw [hv, h, ht]
  · intro j hj r hr
    have hImage : (sumFinset (fun _ : Fin j => C)).image ψ = sumFinset (fun _ : Fin j => coreSet p l) := by
      rw [OpenMathAgents.image_sumFinset ψ, hC]
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hImage.symm ▸ hr)
    apply (hraw j hj q hq).transport le_rfl
    intro z hz
    rw [one_mul]
    apply mul_left_cancel₀ hu₀
    rw [hv] at hz
    exact hz.trans hqr.symm

/-- At an extremal prime order, checked widths at heights with the three
complementary gaps exclude every core with full tails. -/
theorem profile_le_of_progression_core {p : ℕ} [Fact p.Prime] {H : ℕ → ℚ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hp : p ∈ primeProgressionOrders) (hP : StandingProfile U S P a) (ha : shortStart ≤ a)
    (haU : a ≤ highStart) (checks : WidthChecks p H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (H k : ℝ)) : P anchor ≤ benchmark := by
  obtain ⟨_, l, v, hkey, htarget, hC₀, hv, hb, hTail⟩ :=
    normalize_progression_tails hp hcard hzero hmiss hbEvent hraw
  exact profile_le_of_normalized_core hP ha haU checks hH₀ hH hH₁ hH₂ hkey htarget hC₀ hv hb hTail

end Erdos361.Row20.TripledPrime
