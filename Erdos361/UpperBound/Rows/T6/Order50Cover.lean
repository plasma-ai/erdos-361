module

public import Erdos361.UpperBound.Rows.T6.Order50Parity
public import Erdos361.UpperBound.Rows.T6.Order50Periodic
public import Erdos361.Certificates.T6Order50.Cover
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.NormNum

/-! # Applying the checked order-50 census to CRT cores -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.T6

open Erdos361.Certificates.T6Order50

private theorem mem_order50Fiber_iff {Q : Finset (ZMod 50)} {i : ZMod 2} {r : ZMod 25} :
    r ∈ order50Fiber Q i ↔ order50CRT.symm (i, r) ∈ Q := by
  constructor
  · intro h
    obtain ⟨q, hq, hq₂⟩ := Finset.mem_image.mp h
    obtain ⟨hqQ, hq₁⟩ := Finset.mem_filter.mp hq
    have heq : order50CRT q = (i, r) := Prod.ext hq₁ hq₂
    rwa [← heq, RingEquiv.symm_apply_apply]
  · intro h
    refine Finset.mem_image.mpr ⟨order50CRT.symm (i, r), Finset.mem_filter.mpr ⟨h, ?_⟩, ?_⟩ <;>
      rw [RingEquiv.apply_symm_apply]

/-- Lists describing the CRT fibers recover exactly the natural representatives
of the original cyclic support. -/
theorem order50_lift_eq {Q : Finset (ZMod 50)} {even odd : List ℕ}
    (he : ∀ r < 25, r ∈ even ↔ (r : ZMod 25) ∈ order50Fiber Q 0)
    (ho : ∀ r < 25, r ∈ odd ↔ (r : ZMod 25) ∈ order50Fiber Q 1) :
    (lift even odd).toFinset = Q.image ZMod.val := by
  ext r
  have hmod : r % 25 < 25 := Nat.mod_lt _ (by decide)
  have hCRT : order50CRT (r : ZMod 50) = ((r : ZMod 2), (r : ZMod 25)) := by rw [map_natCast]; rfl
  have himage : r ∈ Q.image ZMod.val ↔ r < 50 ∧ (r : ZMod 50) ∈ Q := by
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact ⟨x.val_lt, (ZMod.natCast_zmod_val x).symm ▸ hx⟩
    · rintro ⟨hr, hQ⟩
      exact Finset.mem_image.mpr ⟨(r : ZMod 50), hQ, ZMod.val_natCast_of_lt hr⟩
  rw [himage]
  simp only [List.mem_toFinset, lift, List.mem_filter, List.mem_range, List.contains_iff_mem]
  by_cases hparity : r % 2 = 0
  · have hr : (r : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hparity)
    simp only [hparity, ite_true, he _ hmod, ZMod.natCast_mod, mem_order50Fiber_iff, ← hr, ← hCRT,
      RingEquiv.symm_apply_apply]
  · have hmod2 : r % 2 = 1 := by omega
    have hr : (r : ZMod 2) = 1 := by rw [← ZMod.natCast_mod r 2, hmod2, Nat.cast_one]
    simp only [hparity, ite_false, ho _ hmod, ZMod.natCast_mod, mem_order50Fiber_iff, ← hr, ← hCRT,
      RingEquiv.symm_apply_apply]

/-- The modular omission of the cyclic support gives the list omission test. -/
theorem order50_omitsTriple_of_lift {Q : Finset (ZMod 50)} {core : List ℕ}
    (hcore : core.toFinset = Q.image ZMod.val) (hmiss : (10 : ZMod 50) ∉ Q + Q + Q) : OmitsTriple core := by
  have hq (r : ℕ) (hr : r ∈ core) : (r : ZMod 50) ∈ Q := by
    have h : r ∈ Q.image ZMod.val := hcore ▸ List.mem_toFinset.mpr hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    rwa [ZMod.natCast_zmod_val]
  intro x hx y hy z hz hhit
  have hsum : (x : ZMod 50) + y + z = 10 := by
    have h := congrArg (fun n : ℕ => (n : ZMod 50)) hhit
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat] using h
  exact hmiss (Finset.mem_add.mpr ⟨_, Finset.mem_add.mpr ⟨_, hq x hx, _, hq y hy, rfl⟩, _, hq z hz, hsum⟩)

private theorem double_residues_eq {O : Finset (ZMod 25)} {l : List ℕ}
    (hL : l.toFinset = O.image ZMod.val) : doubledResidues l = (O + O).image ZMod.val := by
  have ofList (t : ℕ) (ht : t ∈ l) : ∃ z ∈ O, z.val = t :=
    Finset.mem_image.mp (hL ▸ List.mem_toFinset.mpr ht)
  have toList (z : ZMod 25) (hz : z ∈ O) : z.val ∈ l :=
    List.mem_toFinset.mp (hL.symm ▸ Finset.mem_image_of_mem _ hz)
  ext r
  simp only [doubledResidues, List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, hb⟩
    obtain ⟨x, hx, y, hy, heq⟩ := (testBit_doubleBits _ _).mp hb
    obtain ⟨x', hx', rfl⟩ := ofList x hx
    obtain ⟨y', hy', rfl⟩ := ofList y hy
    exact Finset.mem_image.mpr ⟨x' + y', Finset.mem_add.mpr ⟨_, hx', _, hy', rfl⟩,
      (ZMod.val_add x' y').trans heq⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hv
    exact ⟨(x + y).val_lt, (testBit_doubleBits _ _).mpr
      ⟨x.val, toList x hx, y.val, toList y hy, (ZMod.val_add x y).symm⟩⟩

private theorem reflect_coord : ∀ r : Fin 25,
    ((10 : ZMod 25) - (r.val : ZMod 25)).val = (35 - r.val) % 25 := by decide +kernel

/-- In the aperiodic branch the exact cyclic core is one of the checked order-50
cores. The search is used through its previous completeness theorem. -/
theorem order50_aperiodic_mem_cores {Q : Finset (ZMod 50)} (hzero : 0 ∈ Q) (hcard : Q.card = 17)
    (hmiss : (10 : ZMod 50) ∉ Q + Q + Q)
    (haper : Aperiodic (order50Fiber Q 0 + (order50Fiber Q 1 + order50Fiber Q 1))) :
    ∃ core ∈ cores, core.toFinset = Q.image ZMod.val := by
  let E := order50Fiber Q 0
  let O := order50Fiber Q 1
  let odd := (O.image ZMod.val).sort (· ≤ ·)
  have ho (r : ℕ) (hr : r < 25) : r ∈ odd.reverse ↔ (r : ZMod 25) ∈ O := by
    simp only [List.mem_reverse, odd, Finset.mem_sort]
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      rwa [ZMod.natCast_zmod_val]
    · intro h
      exact Finset.mem_image.mpr ⟨_, h, ZMod.val_natCast_of_lt hr⟩
  have hrange (r : ℕ) (hr : r ∈ odd) : r < 25 := by
    have h : r ∈ O.image ZMod.val := by simpa only [odd, Finset.mem_sort] using hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact x.val_lt
  have hOdd : odd.reverse.toFinset = O.image ZMod.val := by
    rw [List.toFinset_reverse, Finset.sort_toFinset]
  obtain ⟨_, hO, hcard₂, hmiss₂, hE⟩ := order50_aperiodic_parity hzero hcard hmiss haper
  change O.card = 9 at hO
  change (O + O).card = 17 at hcard₂
  change (10 : ZMod 25) ∉ O + O at hmiss₂
  change E = Finset.univ \ (O + O).image (fun r => 10 - r) at hE
  have hlen : odd.length = 9 := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective 25), hO]
  have hD : doubledResidues odd.reverse = (O + O).image ZMod.val := double_residues_eq hOdd
  have hDcard : (doubledResidues odd.reverse).card = 17 := by
    rw [hD, Finset.card_image_of_injective _ (ZMod.val_injective 25), hcard₂]
  have hBits (r : ℕ) (hr : r < 25) : (doubleBits odd.reverse).testBit r = true ↔ (r : ZMod 25) ∈ O + O := by
    have h : r ∈ doubledResidues odd.reverse ↔ (doubleBits odd.reverse).testBit r = true := by
      simp [doubledResidues, hr]
    rw [hD] at h
    rw [← h]
    constructor
    · intro hx
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx
      rwa [ZMod.natCast_zmod_val]
    · intro hx
      exact Finset.mem_image.mpr ⟨_, hx, ZMod.val_natCast_of_lt hr⟩
  have hno : (doubleBits odd.reverse).testBit 10 = false := Bool.eq_false_iff.mpr fun h =>
    hmiss₂ ((hBits 10 (by decide)).mp h)
  have he (r : ℕ) (hr : r < 25) : r ∈ evenFromOdd odd.reverse ↔ (r : ZMod 25) ∈ E := by
    have hv : (35 - r) % 25 < 25 := Nat.mod_lt _ (by decide)
    have hr' : (((35 - r) % 25 : ℕ) : ZMod 25) = (10 : ZMod 25) - r := by
      rw [← reflect_coord ⟨r, hr⟩, ZMod.natCast_zmod_val]
    have hreflect : (r : ZMod 25) ∈ (O + O).image (fun x : ZMod 25 => 10 - x) ↔ (10 : ZMod 25) - r ∈ O + O := by
      constructor
      · intro h
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        simpa only [← heq, sub_sub_cancel] using hx
      · intro h
        exact Finset.mem_image.mpr ⟨_, h, sub_sub_cancel _ _⟩
    simp only [evenFromOdd, List.mem_filter, List.mem_range, hr, true_and, Bool.not_eq_true', readBit_eq_testBit,
      hE, Finset.mem_sdiff, Finset.mem_univ, hreflect]
    rw [Bool.eq_false_iff, ← hr']
    exact not_congr (hBits _ hv)
  have hlift : (lift (evenFromOdd odd.reverse) odd.reverse).toFinset = Q.image ZMod.val := order50_lift_eq he ho
  exact ⟨_, mem_cores_of_odd odd hlen (Erdos361.Certificates.Dense.sort_pairwise _) hrange hDcard hno
    (order50_omitsTriple_of_lift hlift hmiss), hlift⟩

/-- In either CRT branch the normalized cyclic core is one of the fourteen
cores checked by the order-50 certificate. -/
theorem order50_mem_cores {Q : Finset (ZMod 50)} (hzero : 0 ∈ Q) (hcard : Q.card = 17)
    (hmiss : (10 : ZMod 50) ∉ Q + Q + Q) :
    ∃ core ∈ cores, core.toFinset = Q.image ZMod.val := by
  let E := order50Fiber Q 0
  let O := order50Fiber Q 1
  by_cases haper : Aperiodic (E + O + O)
  · exact order50_aperiodic_mem_cores hzero hcard hmiss (by simpa only [add_assoc] using haper)
  have hE : (0 : ZMod 25) ∈ E :=
    Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨hzero, by simp⟩, by simp⟩
  obtain ⟨z, c, a, b, hz, hc, hab, hb, he, ho, -⟩ := order50_periodic_certificate_fibers hE
    ((order50Fiber_card_add Q).trans hcard) (order50_even_card_le hzero hmiss)
    (order50Fiber_omits hmiss (by decide)) (order50Fiber_omits hmiss (by decide)) haper
  have hlift : (lift (periodicEven (5 * z) c) (periodicOdd a b)).toFinset = Q.image ZMod.val :=
    order50_lift_eq (fun r hr => by simpa only [ZMod.val_natCast_of_lt hr] using (he (r : ZMod 25)).symm)
      (fun r hr => by simpa only [ZMod.val_natCast_of_lt hr] using (ho (r : ZMod 25)).symm)
  exact ⟨_, mem_cores_of_periodic hz hc hab hb (order50_omitsTriple_of_lift hlift hmiss), hlift⟩

private theorem order50_units : ∀ b : Fin 50, 0 < b.val → 10 ∣ b.val →
    ∃ u : Fin 50, u.val.Coprime 50 ∧ (u.val : ZMod 50) * (b.val : ZMod 50) = 10 := by
  decide +kernel

/-- Each possible omitted target on multiples of `4620` can be normalized
to `10`. The actual order-50 core is then covered by the same census. -/
theorem order50_cover_actual {n : ℕ} (hd : 4620 ∣ n) {Q : Finset (ZMod 50)} (hzero : 0 ∈ Q)
    (hcard : Q.card = 17) (hmiss : (n : ZMod 50) ∉ Q + Q + Q) :
    ∃ (u : ZMod 50) (core : List ℕ), IsUnit u ∧ u * (n : ZMod 50) = 10 ∧ core ∈ cores ∧
      core.toFinset = Q.image (fun x => (u * x).val) := by
  have hn : (n : ZMod 50) ≠ 0 := by
    intro h
    apply hmiss
    rw [h]
    exact Finset.mem_add.mpr ⟨0, Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩, 0, hzero, by simp⟩
  have hn' : 0 < (n : ZMod 50).val := by
    exact Nat.pos_of_ne_zero fun hv => hn (ZMod.val_injective 50 (by simpa using hv))
  have hd' : 10 ∣ (n : ZMod 50).val := by
    rw [ZMod.val_natCast, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 50)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 10 ∣ 4620).trans hd)
  obtain ⟨v, hv, htarget⟩ := order50_units ⟨(n : ZMod 50).val, (n : ZMod 50).val_lt⟩ hn' hd'
  let u : ZMod 50 := v.val
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime v.val 50).mpr hv
  have ht : u * (n : ZMod 50) = 10 := by simpa only [u, ZMod.natCast_zmod_val] using htarget
  let f (x : ZMod 50) := u * x
  let D := Q.image f
  have hinj : Function.Injective f := fun _ _ h => hu.mul_left_cancel h
  have hcard' : D.card = 17 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero' : 0 ∈ D := Finset.mem_image.mpr ⟨0, hzero, mul_zero _⟩
  have hmiss' : (10 : ZMod 50) ∉ D + D + D := by
    intro h
    obtain ⟨s, hs, z', hz', hsum⟩ := Finset.mem_add.mp h
    obtain ⟨x', hx', y', hy', hxy⟩ := Finset.mem_add.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hxyz : x + y + z = (n : ZMod 50) := hinj (by
      simp only [f, mul_add, ht]
      rwa [hxy])
    exact hmiss (Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, hxyz⟩)
  obtain ⟨core, hcore, heq⟩ := order50_mem_cores hzero' hcard' hmiss'
  exact ⟨u, core, hu, ht, hcore, by simpa only [D, f, Finset.image_image, Function.comp_def] using heq⟩

end Erdos361.T6
