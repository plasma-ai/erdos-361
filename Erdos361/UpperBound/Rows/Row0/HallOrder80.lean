module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row0.HallWidth
import Erdos361.UpperBound.Rows.Row0.HallDeficiency
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # The critical support of order eighty -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- Reduction from order 80 to a divisor. -/
private def reduce {m : ℕ} (hm : m ∣ 80) : ZMod 80 →+ ZMod m :=
  (ZMod.castHom hm (ZMod m)).toAddMonoidHom

/-- Reduction to a divisor is surjective. -/
private theorem reduce_surjective {m : ℕ} (hm : m ∣ 80) : Function.Surjective (reduce hm) :=
  ZMod.castHom_surjective hm

/-- The full fiber of order-80 residues over one residue of a divisor. -/
private def fullFiber {m : ℕ} (hm : m ∣ 80) (v : ZMod m) : Finset (ZMod 80) :=
  Finset.univ.filter (fun x => reduce hm x = v)

/-- Membership in a full fiber is reduction to its residue. -/
private theorem mem_fullFiber {m : ℕ} {hm : m ∣ 80} {v : ZMod m} {x : ZMod 80} :
    x ∈ fullFiber hm v ↔ reduce hm x = v := by
  simp [fullFiber]

/-- Each full fiber has 80 divided by the divisor elements. -/
private theorem fullFiber_card {m : ℕ} [NeZero m] (hm : m ∣ 80) (v : ZMod m) :
    (fullFiber hm v).card * m = 80 := by
  have hv (t : ZMod m) : (fullFiber hm t).card = (fullFiber hm v).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range (reduce hm) (reduce_surjective hm t)
      (reduce_surjective hm v)
  have hsum : (Finset.univ : Finset (ZMod 80)).card = ∑ t : ZMod m, (fullFiber hm t).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (reduce hm x))
  rw [Finset.sum_congr rfl (fun t _ => hv t), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, ZMod.card, ZMod.card, smul_eq_mul] at hsum
  rw [Nat.mul_comm]
  exact hsum.symm

/-- A full fiber in a set shifts by any residue of the set into its double sumset. -/
private theorem fullFiber_sum {m : ℕ} (hm : m ∣ 80) {C : Finset (ZMod 80)}
    {v t : ZMod m} (hv : fullFiber hm v ⊆ C) (ht : t ∈ C.image (reduce hm)) :
    fullFiber hm (v + t) ⊆ C + C := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
  intro x hx
  have hsub : x - y ∈ fullFiber hm v := by
    rw [mem_fullFiber] at hx ⊢
    simp [hx]
  exact Finset.mem_add.mpr ⟨x - y, hv hsub, y, hy, sub_add_cancel _ _⟩

/-- Full fibers in two sets add to a full fiber in their sumset. -/
private theorem fullFiber_add {m : ℕ} (hm : m ∣ 80) {A B : Finset (ZMod 80)}
    {v w : ZMod m} (hv : fullFiber hm v ⊆ A) (hw : fullFiber hm w ⊆ B) :
    fullFiber hm (v + w) ⊆ A + B := by
  obtain ⟨y, hy⟩ := reduce_surjective hm w
  intro x hx
  have hsub : x - y ∈ fullFiber hm v := by
    rw [mem_fullFiber, map_sub, mem_fullFiber.mp hx, hy, add_sub_cancel_right]
  exact Finset.mem_add.mpr ⟨x - y, hv hsub, y, hw (mem_fullFiber.mpr hy), sub_add_cancel _ _⟩

/-- The residue of a contained full fiber is in the reduced set. -/
private theorem fullFiber_image_mem {m : ℕ} (hm : m ∣ 80) {C : Finset (ZMod 80)}
    {v : ZMod m} (hv : fullFiber hm v ⊆ C) : v ∈ C.image (reduce hm) := by
  obtain ⟨x, hx⟩ := reduce_surjective hm v
  exact Finset.mem_image.mpr ⟨x, hv (mem_fullFiber.mpr hx), hx⟩

/-- Full fibers of size `k` over the residues of `V` inside a set give `V.card * k` at most its
size. -/
private theorem projected_fullFiber_bound {m : ℕ} [NeZero m] (hm : m ∣ 80)
    {D : Finset (ZMod 80)} {V : Finset (ZMod m)} (hV : ∀ v ∈ V, fullFiber hm v ⊆ D)
    {k : ℕ} (hk : ∀ v : ZMod m, (fullFiber hm v).card = k) : V.card * k ≤ D.card := by
  classical
  have hd : (V : Set (ZMod m)).PairwiseDisjoint (fullFiber hm) := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    exact hxy ((mem_fullFiber.mp hzx).symm.trans (mem_fullFiber.mp hzy))
  have hsub : V.biUnion (fullFiber hm) ⊆ D := Finset.biUnion_subset.mpr hV
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at hcard
  simpa [hk, nsmul_eq_mul] using hcard

/-- A set containing zero whose fourfold sumset omits a target over zero contains no full fiber
over zero. -/
private theorem no_fullFiber_zero {m : ℕ} {hm : m ∣ 80} {C : Finset (ZMod 80)}
    {b : ZMod 80} (hzero : 0 ∈ C) (hb : b ∉ (C + C) + (C + C))
    (hb₀ : reduce hm b = 0) : ¬ fullFiber hm 0 ⊆ C := by
  intro hfull
  have hbC := hfull (mem_fullFiber.mpr hb₀)
  have hb₂ : b ∈ C + C := Finset.mem_add.mpr ⟨b, hbC, 0, hzero, add_zero _⟩
  have hz₂ : 0 ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, add_zero _⟩
  exact hb (Finset.mem_add.mpr ⟨b, hb₂, 0, hz₂, add_zero _⟩)

/-- A full order-5 fiber bounds every rectangle of the order-80 support. -/
private theorem order80_rectangle_full5 {C X Y : Finset (ZMod 80)} {b : ZMod 80}
    (hzero : 0 ∈ C) (hC : C.card = 19) (hD : (C + C).card = 37)
    (hb : b ∉ (C + C) + (C + C)) (hX : X ⊆ C) (hY : Y ⊆ C) (hXY : X + Y ⊆ C)
    (hmod : reduce (m := 5) (by decide) b = 0) {v : ZMod 5}
    (hfull : fullFiber (m := 5) (by decide) v ⊆ C) : X.card + Y.card ≤ 22 := by
  classical
  let h5 : 5 ∣ 80 := by decide
  have hcard (t : ZMod 5) : (fullFiber h5 t).card = 16 := by
    have := fullFiber_card h5 t
    omega
  have hv₀ : v ≠ 0 := by
    intro hv
    subst v
    exact no_fullFiber_zero hzero hb hmod hfull
  let T := C.image (reduce h5)
  have hT₀ : 0 ∈ T := Finset.mem_image.mpr ⟨0, hzero, (reduce h5).map_zero⟩
  have hTv : v ∈ T := fullFiber_image_mem h5 hfull
  let R := T.image (fun t => v + t)
  have hR (r : ZMod 5) (hr : r ∈ R) : fullFiber h5 r ⊆ C + C := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    exact fullFiber_sum h5 hfull ht
  have hRT : R.card = T.card := Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hT := projected_fullFiber_bound h5 hR hcard
  rw [hRT, hD] at hT
  have hTeq : ({0, v} : Finset (ZMod 5)) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hT₀
      · exact hTv
    · have hp : ({0, v} : Finset (ZMod 5)).card = 2 := by simp [Ne.symm hv₀]
      omega
  have hpair (x : ZMod 80) (hx : x ∈ fullFiber h5 v) : x + x ∉ C := by
    intro hxC
    have hxT : reduce h5 (x + x) ∈ T := Finset.mem_image_of_mem (reduce h5) hxC
    rw [map_add, mem_fullFiber.mp hx, ← hTeq] at hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with h | h
    · have hv : (2 : ZMod 5) * v = 0 := by rwa [two_mul]
      exact hv₀ ((by decide : ∀ u : ZMod 5, 2 * u = 0 → u = 0) v hv)
    · exact hv₀ (add_right_cancel (h.trans (zero_add _).symm))
  have h := hallRect_card_le_of_matching (p := id) hfull (fun _ _ _ _ h => h)
    (fun x hx => hfull hx) hpair hX hY hXY
  simpa [hC, hcard v] using h

/-- Two full order-10 fibers whose sum leaves the support bound every rectangle. -/
private theorem order80_rectangle_cross10 {C X Y : Finset (ZMod 80)} (hC : C.card = 19)
    (hX : X ⊆ C) (hY : Y ⊆ C) (hXY : X + Y ⊆ C) {v w : ZMod 10}
    (hne : v ≠ w) (hv : fullFiber (by decide) v ⊆ C) (hw : fullFiber (by decide) w ⊆ C)
    (hout : v + w ∉ C.image (reduce (by decide))) : X.card + Y.card ≤ 22 := by
  classical
  let h10 : 10 ∣ 80 := by decide
  let D := fullFiber h10 v ∪ fullFiber h10 w
  have hcard (t : ZMod 10) : (fullFiber h10 t).card = 8 := by
    have := fullFiber_card h10 t
    omega
  have hd : Disjoint (fullFiber h10 v) (fullFiber h10 w) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hne ((mem_fullFiber.mp hx).symm.trans (mem_fullFiber.mp hy))
  have hD : D.card = 16 := by
    change (fullFiber h10 v ∪ fullFiber h10 w).card = 16
    rw [Finset.card_union_of_disjoint hd, hcard, hcard]
  have hDC : D ⊆ C := Finset.union_subset hv hw
  obtain ⟨t, ht⟩ := reduce_surjective h10 (w - v)
  let p (x : ZMod 80) := if reduce h10 x = v then x + t else x - t
  have hswap₁ {x : ZMod 80} (hx : x ∈ fullFiber h10 v) :
      p x = x + t ∧ p x ∈ fullFiber h10 w := by
    have hx' : reduce h10 x = v := mem_fullFiber.mp hx
    have hpx : p x = x + t := by simp [p, hx']
    refine ⟨hpx, mem_fullFiber.mpr ?_⟩
    rw [hpx, map_add, hx', ht]
    abel
  have hswap₂ {x : ZMod 80} (hx : x ∈ fullFiber h10 w) :
      p x = x - t ∧ p x ∈ fullFiber h10 v := by
    have hx' : reduce h10 x = w := mem_fullFiber.mp hx
    have hxne : reduce h10 x ≠ v := fun h => hne (h.symm.trans hx')
    have hpx : p x = x - t := by simp [p, hxne]
    refine ⟨hpx, mem_fullFiber.mpr ?_⟩
    rw [hpx, map_sub, hx', ht]
    abel
  have hinvol (x : ZMod 80) (hx : x ∈ D) : p (p x) = x := by
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [(hswap₂ (hswap₁ hx).2).1, (hswap₁ hx).1, add_sub_cancel_right]
    · rw [(hswap₁ (hswap₂ hx).2).1, (hswap₂ hx).1, sub_add_cancel]
  have hp : Set.InjOn p D := by
    intro x hx y hy hxy
    rw [← hinvol x hx, ← hinvol y hy, hxy]
  have hpC (x : ZMod 80) (hx : x ∈ D) : p x ∈ C := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hw (hswap₁ hx).2
    · exact hv (hswap₂ hx).2
  have hpedge (x : ZMod 80) (hx : x ∈ D) : x + p x ∉ C := by
    intro he
    apply hout
    have hmem := Finset.mem_image_of_mem (reduce h10) he
    rw [map_add] at hmem
    rcases Finset.mem_union.mp hx with hx | hx
    · rwa [mem_fullFiber.mp hx, mem_fullFiber.mp (hswap₁ hx).2] at hmem
    · rwa [mem_fullFiber.mp hx, mem_fullFiber.mp (hswap₂ hx).2, add_comm] at hmem
  simpa [hC, hD] using hallRect_card_le_of_matching hDC hp hpC hpedge hX hY hXY

/-- Two distinct nonzero residues of order 10 whose small sums lie in four residues are a
doubling pair. -/
private theorem order80_two_full_relation {v w : ZMod 10} {R : Finset (ZMod 10)}
    (hv : v ≠ 0) (hw : w ≠ 0) (hne : v ≠ w) (hdouble : v + v ≠ w + w)
    (hR : R.card ≤ 4) (h₁ : v ∈ R) (h₂ : w ∈ R) (h₃ : v + v ∈ R) (h₄ : v + w ∈ R)
    (h₅ : w + w ∈ R) : w = v + v ∨ v = w + w := by
  by_contra! h
  have hvv : v ≠ v + v := fun h => hv (add_left_cancel ((add_zero v).trans h)).symm
  have hvw : v ≠ v + w := fun h => hw (add_left_cancel ((add_zero v).trans h)).symm
  have hwv : w ≠ v + w := fun h => hv (add_right_cancel ((zero_add w).trans h)).symm
  have hww : w ≠ w + w := fun h => hw (add_left_cancel ((add_zero w).trans h)).symm
  have htw : v + v ≠ v + w := fun h => hne (add_left_cancel h)
  have hwt : v + w ≠ w + w := fun h => hne (add_right_cancel h)
  let R₀ : Finset (ZMod 10) := {v, w, v + v, v + w, w + w}
  have hsub : R₀ ⊆ R := by simpa [R₀, Finset.insert_subset_iff] using
    (show v ∈ R ∧ w ∈ R ∧ v + v ∈ R ∧ v + w ∈ R ∧ w + w ∈ R from ⟨h₁, h₂, h₃, h₄, h₅⟩)
  have hcard : R₀.card = 5 := by
    unfold R₀
    rw [Finset.card_insert_of_notMem (by simp [hne, hvv, hvw, h.2]),
      Finset.card_insert_of_notMem (by simp [h.1, hwv, hww]),
      Finset.card_insert_of_notMem (by simp [htw, hdouble]),
      Finset.card_insert_of_notMem (by simp [hwt])]
    rfl
  have := Finset.card_le_card hsub
  omega

/-- A full order-10 fiber has no small multiple equal to zero. -/
private theorem order80_avoid_small_multiple {C : Finset (ZMod 80)} {b : ZMod 80}
    (hzero : 0 ∈ C) (hb : b ∉ (C + C) + (C + C))
    {h10 : 10 ∣ 80} (hmod : reduce h10 b = 0) {v : ZMod 10}
    (hv : fullFiber h10 v ⊆ C) {j : ℕ} (hlo : 1 ≤ j) (hhi : j ≤ 4) : j • v ≠ 0 := by
  have hz₂ : 0 ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
  have hb₂ (h : b ∈ C + C) : False :=
    hb (Finset.mem_add.mpr ⟨b, h, 0, hz₂, add_zero _⟩)
  have hfull₂ := fullFiber_add h10 hv hv
  have hfull₃ := fullFiber_add h10 hfull₂ hv
  have hfull₄ := fullFiber_add h10 hfull₂ hfull₂
  have hmem {t : ZMod 10} (ht : t = 0) : b ∈ fullFiber h10 t :=
    mem_fullFiber.mpr (hmod.trans ht.symm)
  intro h
  interval_cases j
  · have h₀ : v = 0 := by simpa using h
    exact (no_fullFiber_zero hzero hb hmod) (by rw [← h₀]; exact hv)
  · exact hb₂ (hfull₂ (hmem (by rw [two_nsmul] at h; exact h)))
  · have hh : v + v + v = 0 := by rw [← h]; abel
    have h₃ := hfull₃ (hmem hh)
    apply hb
    rw [add_assoc] at h₃
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp h₃
    obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_add.mp hy
    exact Finset.mem_add.mpr ⟨x + u, Finset.mem_add.mpr ⟨x, hx, u, hu, rfl⟩,
      z, Finset.mem_add.mpr ⟨z, hz, 0, hzero, add_zero _⟩, add_assoc x u z⟩
  · exact hb (hfull₄ (hmem (by rw [← h]; abel)))

/-- Under the four-residue bound, the triple of the residue of a full order-10 fiber is not in
`T`. -/
private theorem order80_no_cross_label {C : Finset (ZMod 80)} {b : ZMod 80}
    (hzero : 0 ∈ C) (hb : b ∉ (C + C) + (C + C))
    {h10 : 10 ∣ 80} (hmod : reduce h10 b = 0) {v : ZMod 10}
    (hv : fullFiber h10 v ⊆ C) {T R : Finset (ZMod 10)}
    (hT₀ : 0 ∈ T) (hTv : v ∈ T) (hT₂v : v + v ∈ T)
    (hR : R = {v, v + v} + T) (hRcard : R.card ≤ 4) : v + (v + v) ∉ T := by
  classical
  have huv (i j : ℕ) (hi : i ∈ Finset.Icc 1 5) (hj : j ∈ Finset.Icc 1 5)
      (heq : i • v = j • v) : i = j := by
    obtain ⟨hi₁, hi₅⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj₁, hj₅⟩ := Finset.mem_Icc.mp hj
    have hforward (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ 5) (hlt : i < j) (heq : i • v = j • v) :
        False := by
      have hd : j = (j - i) + i := by omega
      conv_rhs at heq => rw [hd, add_nsmul]
      exact order80_avoid_small_multiple hzero hb hmod hv (by omega) (by omega)
        (add_right_cancel (heq.symm.trans (zero_add _).symm))
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hforward i j hi₁ hj₅ hlt heq).elim
    · rfl
    · exact (hforward j i hj₁ hi₅ hgt heq.symm).elim
  let R₀ := (Finset.Icc 1 4).image (fun k : ℕ => k • v)
  have hsubR : R₀ ⊆ R := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk₁, hk₄⟩ := Finset.mem_Icc.mp hk
    rw [hR]
    interval_cases k
    · exact Finset.mem_add.mpr ⟨v, by simp, 0, hT₀, by simp⟩
    · exact Finset.mem_add.mpr ⟨v, by simp, v, hTv, by abel⟩
    · exact Finset.mem_add.mpr ⟨v, by simp, v + v, hT₂v, by abel⟩
    · exact Finset.mem_add.mpr ⟨v + v, by simp, v + v, hT₂v, by abel⟩
  have hR₀ : R₀.card = 4 := by
    change ((Finset.Icc 1 4).image (fun k : ℕ => k • v)).card = 4
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj heq
      have hi' := Finset.mem_Icc.mp hi
      have hj' := Finset.mem_Icc.mp hj
      exact huv i j (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩) (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
        heq
  have heqR : R₀ = R := Finset.eq_of_subset_of_card_le hsubR (by omega)
  intro hbad
  have h₅ : (5 : ℕ) • v ∈ R := by
    rw [hR]
    exact Finset.mem_add.mpr ⟨v + v, by simp, v + (v + v), hbad, by abel⟩
  rw [← heqR] at h₅
  obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp h₅
  have hkE := Finset.mem_Icc.mp hk
  have hke := huv k 5 (Finset.mem_Icc.mpr ⟨hkE.1, hkE.2.trans (by decide)⟩) (by decide) hkv
  omega

/-- Two full order-10 fibers bound every rectangle of the order-80 support. -/
private theorem order80_rectangle_full10 {C X Y : Finset (ZMod 80)} {b : ZMod 80}
    (hzero : 0 ∈ C) (hC : C.card = 19) (hD : (C + C).card = 37)
    (hb : b ∉ (C + C) + (C + C)) (hX : X ⊆ C) (hY : Y ⊆ C) (hXY : X + Y ⊆ C)
    (hmod₅ : reduce (m := 5) (by decide) b = 0) (hmod₁₀ : reduce (m := 10) (by decide) b = 0)
    {v w : ZMod 10} (hne : v ≠ w) (hv : fullFiber (by decide) v ⊆ C)
    (hw : fullFiber (by decide) w ⊆ C) : X.card + Y.card ≤ 22 := by
  classical
  let h10 : 10 ∣ 80 := by decide
  let h5 : 5 ∣ 80 := by decide
  let h510 : 5 ∣ 10 := by decide
  let ψ := (ZMod.castHom h510 (ZMod 5)).toAddMonoidHom
  have hcard (t : ZMod 10) : (fullFiber h10 t).card = 8 := by
    have := fullFiber_card h10 t
    omega
  by_cases hdouble : v + v = w + w
  · have hψvw : ψ v = ψ w :=
      (by decide : ∀ a c : ZMod 5, a + a = c + c → a = c) _ _
        (by simpa only [map_add] using congrArg ψ hdouble)
    have hψφ (x : ZMod 80) : ψ (reduce h10 x) = reduce h5 x := by
      exact DFunLike.congr_fun (ZMod.castHom_comp h510 h10) x
    have hsub (t : ZMod 10) : fullFiber h10 t ⊆ fullFiber h5 (ψ t) := by
      intro x hx
      rw [mem_fullFiber, ← hψφ, mem_fullFiber.mp hx]
    have hsub' : fullFiber h10 v ∪ fullFiber h10 w ⊆ fullFiber h5 (ψ v) :=
      Finset.union_subset (hsub v) (by simpa only [← hψvw] using hsub w)
    have hd : Disjoint (fullFiber h10 v) (fullFiber h10 w) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact hne ((mem_fullFiber.mp hx).symm.trans (mem_fullFiber.mp hx'))
    have heq : fullFiber h10 v ∪ fullFiber h10 w = fullFiber h5 (ψ v) := by
      apply Finset.eq_of_subset_of_card_le hsub'
      have h5card := fullFiber_card h5 (ψ v)
      rw [Finset.card_union_of_disjoint hd, hcard, hcard]
      omega
    exact order80_rectangle_full5 (v := ψ v) hzero hC hD hb hX hY hXY hmod₅
      (by rw [← heq]; exact Finset.union_subset hv hw)
  · have hv₀ : v ≠ 0 := by
      rintro rfl
      exact no_fullFiber_zero hzero hb hmod₁₀ hv
    have hw₀ : w ≠ 0 := by
      rintro rfl
      exact no_fullFiber_zero hzero hb hmod₁₀ hw
    let T := C.image (reduce h10)
    let R := ({v, w} : Finset (ZMod 10)) + T
    have hT₀ : 0 ∈ T := Finset.mem_image.mpr ⟨0, hzero, (reduce h10).map_zero⟩
    have hTv : v ∈ T := fullFiber_image_mem h10 hv
    have hTw : w ∈ T := fullFiber_image_mem h10 hw
    have hR (r : ZMod 10) (hr : r ∈ R) : fullFiber h10 r ⊆ C + C := by
      obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact fullFiber_sum h10 hv ht
      · exact fullFiber_sum h10 hw ht
    have hRcard : R.card ≤ 4 := by
      have h := projected_fullFiber_bound h10 hR hcard
      omega
    have hRv : v ∈ R := Finset.mem_add.mpr ⟨v, by simp, 0, hT₀, add_zero _⟩
    have hRw : w ∈ R := Finset.mem_add.mpr ⟨w, by simp, 0, hT₀, add_zero _⟩
    have hR₂v : v + v ∈ R := Finset.mem_add.mpr ⟨v, by simp, v, hTv, rfl⟩
    have hRvw : v + w ∈ R := Finset.mem_add.mpr ⟨v, by simp, w, hTw, rfl⟩
    have hR₂w : w + w ∈ R := Finset.mem_add.mpr ⟨w, by simp, w, hTw, rfl⟩
    rcases order80_two_full_relation hv₀ hw₀ hne hdouble hRcard hRv hRw hR₂v hRvw hR₂w with
      hw₂ | hv₂
    · subst w
      exact order80_rectangle_cross10 hC hX hY hXY hne hv hw
        (order80_no_cross_label hzero hb hmod₁₀ hv hT₀ hTv hTw rfl hRcard)
    · subst v
      have hR' : R = ({w, w + w} : Finset (ZMod 10)) + T := by
        change ({w + w, w} : Finset (ZMod 10)) + T = _
        rw [Finset.pair_comm]
      exact order80_rectangle_cross10 hC hX hY hXY hne.symm hw hv
        (order80_no_cross_label hzero hb hmod₁₀ hw hT₀ hTw hTv hR' hRcard)

/-- A subgroup's cardinality is that of its finite set. -/
private theorem natCard_eq_card_subFin {K : AddSubgroup (ZMod 80)} :
    Nat.card K = (OpenMathAgents.subFin K).card := by
  have e : K ≃ ↥(OpenMathAgents.subFin K) :=
    Equiv.subtypeEquivRight (fun x => (OpenMathAgents.mem_subFin K x).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- If `S ⊆ C` has a stabilizer of index `m`, then `C` contains the full fiber over each residue
of `S`. -/
private theorem fullFiber_of_stab {S C : Finset (ZMod 80)} {m : ℕ} (hm : m ∣ 80)
    (hidx : (OpenMathAgents.addStab S).index = m) (hSC : S ⊆ C) {v : ZMod m}
    (hv : v ∈ S.image (reduce hm)) : fullFiber hm v ⊆ C := by
  let K := OpenMathAgents.addStab S
  have hker : (reduce hm).ker = K := by
    change (reduce hm).ker = OpenMathAgents.addStab S
    subst m
    exact Shared.ker_castHom_index (OpenMathAgents.addStab S) hm
  obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
  intro y hy
  have hyx : y - x ∈ K := by
    rw [← hker, AddMonoidHom.mem_ker, map_sub, mem_fullFiber.mp hy, hxv, sub_self]
  have hstab := (OpenMathAgents.mem_addStab_iff S (y - x)).mp hyx
  apply hSC
  rw [← hstab]
  exact Finset.mem_vadd_finset.mpr ⟨x, hx, by simp⟩

/-- At order eighty with nineteen labels and minimal aperiodic doubling, a missed target
divisible by ten forces every Hall rectangle to have total rank at most twenty-two. -/
theorem order80_rectangle {C X Y : Finset (ZMod 80)} {b : ZMod 80}
    (hzero : 0 ∈ C) (hC : C.card = 19) (hD : (C + C).card = 37)
    (hap : Aperiodic (C + C)) (hb : b ∉ (C + C) + (C + C))
    (hmod : 10 ∣ b.val)
    (hX : X ⊆ C) (hY : Y ⊆ C) (hXY : X + Y ⊆ C) : X.card + Y.card ≤ 22 := by
  classical
  have hmod' (m : ℕ) (hm : m ∣ 10) (he : m ∣ 80) : reduce he b = 0 := by
    change (b.cast : ZMod m) = 0
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hm.trans hmod
  have hmod₅ := hmod' 5 (by decide) (by decide)
  have hmod₁₀ := hmod' 10 (by decide) (by decide)
  by_contra! hlarge
  have hXne : X.Nonempty := by
    by_contra! h
    rw [h, Finset.card_empty] at hlarge
    have := Finset.card_le_card hY
    omega
  have hYne : Y.Nonempty := by
    by_contra! h
    rw [h, Finset.card_empty] at hlarge
    have := Finset.card_le_card hX
    omega
  let S := X + Y
  let K := OpenMathAgents.addStab S
  let k := (OpenMathAgents.subFin K).card
  obtain ⟨hk, hdiv, hsdiv, hslt, hsum⟩ :=
    hallRectangle_stabilizer (Shared.Aperiodic.of_add hap) hXne hYne hXY (by omega)
  change 2 ≤ k at hk
  rw [ZMod.card] at hdiv
  change k ∣ 80 at hdiv
  change k ∣ S.card at hsdiv
  change S.card < C.card at hslt
  change X.card + Y.card ≤ S.card + k at hsum
  have hkpos : 0 < k := by omega
  have hSpos : 0 < S.card := Finset.card_pos.mpr (hXne.add hYne)
  have hkle := Nat.le_of_dvd hSpos hsdiv
  have hk₈₁₆ : k = 8 ∨ k = 16 := by
    have hlo : 5 ≤ k := by omega
    have hhi : k ≤ 18 := by omega
    obtain ⟨z, hz⟩ := hsdiv
    clear_value k
    interval_cases k <;> omega
  have hmul : k * K.index = 80 := by
    change (OpenMathAgents.subFin K).card * K.index = 80
    rw [← natCard_eq_card_subFin, AddSubgroup.card_mul_index, Nat.card_zmod]
  rcases hk₈₁₆ with hk₈ | hk₁₆
  · let h10 : 10 ∣ 80 := by decide
    let T := S.image (reduce h10)
    have hidx : K.index = 10 := by rw [hk₈] at hmul; omega
    have hTne : T.Nonempty := (hXne.add hYne).image _
    have hTcard : 1 < T.card := by
      by_contra! hsmall
      obtain ⟨v, hv⟩ := hTne
      have hSsub : S ⊆ fullFiber h10 v := by
        intro x hx
        exact mem_fullFiber.mpr
          (Finset.card_le_one.mp hsmall _ (Finset.mem_image_of_mem (reduce h10) hx) _ hv)
      have hc := Finset.card_le_card hSsub
      have h8 := fullFiber_card h10 v
      omega
    obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp hTcard
    exact (not_lt_of_ge (order80_rectangle_full10 hzero hC hD hb hX hY hXY hmod₅ hmod₁₀ hne
      (fullFiber_of_stab h10 hidx hXY hv) (fullFiber_of_stab h10 hidx hXY hw))) hlarge
  · let h5 : 5 ∣ 80 := by decide
    have hidx : K.index = 5 := by rw [hk₁₆] at hmul; omega
    obtain ⟨v, hv⟩ := (hXne.add hYne).image (reduce h5)
    exact (not_lt_of_ge (order80_rectangle_full5 hzero hC hD hb hX hY hXY hmod₅
      (fullFiber_of_stab h5 hidx hXY hv))) hlarge

end Erdos361.Row0
