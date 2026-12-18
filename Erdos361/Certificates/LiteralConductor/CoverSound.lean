module

public import Erdos361.Certificates.LiteralConductor.Sound
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn

/-! # Coverage and transport of the literal conductor duals -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

open scoped Pointwise

/-- The increasing list of representatives of an admissible modular support occurs at its level. -/
private theorem natSupport_mem {d b : ℕ} [NeZero d] {T : Finset (ZMod d)}
    (h0 : (0 : ZMod d) ∉ T) (hadm : (b : ZMod d) ∉ insert 0 T + insert 0 T + insert 0 T)
    {L : ℕ → List (List ℕ)} (hempty : L 0 = [[]]) (hgrow : ∀ k, Dense.Kernel.grow d b (L k) = L (k + 1)) :
    (T.image ZMod.val).sort (· ≤ ·) ∈ L ((T.image ZMod.val).sort (· ≤ ·)).length := by
  classical
  let E := T.image ZMod.val
  apply Dense.mem_levels L hempty hgrow _ (Dense.sort_pairwise E)
  · intro r hr
    rw [Finset.mem_sort] at hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨Nat.pos_of_ne_zero fun hz => h0 ((ZMod.val_eq_zero x).mp hz ▸ hx), ZMod.val_lt x⟩
  · intro x hx y hy z hz heq
    have hmem (r : ℕ) (hr : r ∈ 0 :: E.sort (· ≤ ·)) : (r : ZMod d) ∈ insert 0 T := by
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · rw [Finset.mem_sort] at hr
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
        rw [ZMod.natCast_zmod_val]
        exact Finset.mem_insert_of_mem hs
    apply hadm
    refine Finset.mem_add.mpr ⟨(x : ZMod d) + y, Finset.add_mem_add (hmem x hx) (hmem y hy),
      (z : ZMod d), hmem z hz, ?_⟩
    simpa only [Nat.cast_add] using (show ((x + y + z : ℕ) : ZMod d) = b by
      rw [← ZMod.natCast_mod (x + y + z) d, heq])

/-- A checked level gives a certificate and a unit sending its support to any listed support. -/
private theorem exists_twist {d b : ℕ} {level : List (List ℕ)} {cs : List Cert}
    (h : levelOK d b level cs = true) {l : List ℕ} (hl : l ∈ level) :
    ∃ c ∈ cs, ∃ u ∈ c.units, unitOK d b u = true ∧ twist d u c.support = l := by
  simp only [levelOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hm : l ∈ KernelSort.sort (fun x y => x.lex y Nat.blt) (images d cs) := by
    rwa [h.2]
  simp only [KernelSort.mem_sort, images, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨c, hc, u, hu, heq⟩ := hm
  exact ⟨c, hc, u, hu, h.1 c hc u hu, heq⟩

/-- Taking a checked unit image of representatives corresponds to the modular support. -/
private theorem image_twist {d u : ℕ} [NeZero d] {T : Finset (ZMod d)} {E : List ℕ}
    (h : twist d u E = (T.image ZMod.val).sort (· ≤ ·)) :
    E.toFinset.image (fun r : ℕ => (u : ZMod d) * (r : ZMod d)) = T := by
  classical
  ext x
  have hm : x.val ∈ twist d u E ↔ x ∈ T := by
    rw [h, Finset.mem_sort, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ => ZMod.val_injective d hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rw [← hm, twist, KernelSort.mem_sort, List.mem_map, Finset.mem_image]
  simp only [List.mem_toFinset, Nat.mul_eq]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  change (u : ZMod d) * (r : ZMod d) = x ↔ (u * r) % d = x.val
  rw [← Nat.cast_mul, ← ZMod.val_natCast d (u * r), (ZMod.val_injective d).eq_iff]

/-- Transport the label inequalities to words of natural representatives along the unit. -/
private theorem wordBounds {d b u : ℕ} [NeZero d] {T : Finset (ZMod d)} {E : List ℕ}
    {z : ZMod d → ℝ} (hw : WidthsHold d b T z) (hcop : Nat.Coprime u d) (hfix : u * b % d = b)
    (hrange : ∀ r ∈ E, r < d) (himage : E.toFinset.image (fun r : ℕ => (u : ZMod d) * r) = T) :
    WordBounds d b E (fun r => z ((u : ZMod d) * r)) := by
  classical
  let f : ZMod d → ZMod d := fun r => (u : ZMod d) * r
  have hinj : Function.Injective f := by
    intro x y hxy
    exact ((ZMod.isUnit_iff_coprime u d).mpr hcop).mul_left_cancel hxy
  have hzero : f 0 = 0 := mul_zero _
  have hfixed : f b = b := by
    change (u : ZMod d) * b = (b : ZMod d)
    rw [← Nat.cast_mul, ← ZMod.natCast_mod (u * b) d, hfix]
  have hmem (r : ℕ) (hr : r ∈ E) : f r ∈ T := by
    rw [← himage]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hr)
  have hcastsum (w : List ℕ) : ∑ i : Fin w.length, f w[(i : ℕ)] = f (w.sum : ZMod d) := by
    change (∑ i : Fin w.length, (u : ZMod d) * w[(i : ℕ)]) = (u : ZMod d) * w.sum
    rw [← Finset.mul_sum, Nat.cast_list_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  have hsum (w : List ℕ) :
      ∑ i : Fin w.length, z (f w[(i : ℕ)]) = (w.map fun r : ℕ => z (f r)).sum := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine ⟨fun r => hw.nonneg (f r), fun r => hw.site (f r), ?_, ?_⟩
  · intro w hword hlo hhi hhit
    have hh : (∑ i : Fin w.length, f w[(i : ℕ)]) = (b : ZMod d) := by
      rw [hcastsum, ← ZMod.natCast_mod w.sum d, hhit, hfixed]
    simpa only [hsum, Nat.cast_zero, mul_zero] using
      hw.target w.length hlo hhi (fun i => f w[(i : ℕ)])
        (fun i => hmem _ (hword _ (List.getElem_mem i.isLt))) hh
  · intro w hword hlo hhi hb hmiss
    have hsumMiss : (∑ i : Fin w.length, f w[(i : ℕ)]) ∉ insert 0 T := by
      rw [hcastsum, ← ZMod.natCast_mod w.sum d]
      intro hm
      apply hmiss
      rcases Finset.mem_insert.mp hm with hz | ht
      · have hr : ((w.sum % d : ℕ) : ZMod d) = 0 := hinj (hz.trans hzero.symm)
        have := congrArg ZMod.val hr
        have hrEq : w.sum % d = 0 := by
          simpa only [ZMod.val_zero, ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos d))] using this
        simp [hrEq]
      · rw [← himage, Finset.mem_image] at ht
        obtain ⟨r, hr, heq⟩ := ht
        have hc : (r : ZMod d) = ((w.sum % d : ℕ) : ZMod d) := hinj heq
        have hr' := List.mem_toFinset.mp hr
        have hrEq := congrArg ZMod.val hc
        rw [ZMod.val_natCast_of_lt (hrange r hr'), ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos d))] at hrEq
        exact List.mem_cons_of_mem 0 (hrEq ▸ hr')
    have htargetMiss : (∑ i : Fin w.length, f w[(i : ℕ)]) ≠ (b : ZMod d) := by
      rw [hcastsum, ← ZMod.natCast_mod w.sum d]
      intro hh
      have hc : ((w.sum % d : ℕ) : ZMod d) = b := hinj (hh.trans hfixed.symm)
      have hs := congrArg ZMod.val hc
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos d)), ZMod.val_natCast] at hs
      have hb' : b < d := by
        calc b = u * b % d := hfix.symm
          _ < d := Nat.mod_lt _ (NeZero.pos d)
      exact hb (hs.trans (Nat.mod_eq_of_lt hb'))
    simpa only [hsum] using hw.wordAbsent w.length hlo hhi (fun i => f w[(i : ℕ)])
      (fun i => hmem _ (hword _ (List.getElem_mem i.isLt))) hsumMiss htargetMiss

/-- The width sum is unchanged by the unit and can omit the zero-width labels outside the support. -/
private theorem sum_twist {d b u : ℕ} [NeZero d] {T : Finset (ZMod d)} {c : Cert}
    {z : ZMod d → ℝ} (hw : WidthsHold d b T z) (hcop : Nat.Coprime u d)
    (hrange : ∀ r ∈ c.support, r < d)
    (himage : c.support.toFinset.image (fun r : ℕ => (u : ZMod d) * r) = T) :
    (∑ r, z r) = ∑ r ∈ (0 :: c.support).toFinset, z ((u : ZMod d) * r) := by
  classical
  let f : ℕ → ZMod d := fun r => (u : ZMod d) * r
  let E := (0 :: c.support).toFinset
  have hE : E.image f = insert 0 T := by simp [E, f, himage]
  have hr (r : ℕ) (hr : r ∈ E) : r < d := by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hr) with rfl | h
    · exact NeZero.pos d
    · exact hrange _ h
  calc
    (∑ r, z r) = ∑ r ∈ insert 0 T, z r := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun r _ h => hw.absent r h
    _ = ∑ r ∈ E.image f, z r := by rw [hE]
    _ = ∑ r ∈ E, z (f r) := by
      apply Finset.sum_image
      intro r hr' s hs h
      have hu : (r : ZMod d) = (s : ZMod d) :=
        ((ZMod.isUnit_iff_coprime u d).mpr hcop).mul_left_cancel h
      have he := congrArg ZMod.val hu
      simpa only [ZMod.val_natCast_of_lt (hr _ hr'), ZMod.val_natCast_of_lt (hr _ hs)] using he

/-- A checked support enumeration and its orbit duals bound all widths at the target. -/
theorem checkedCase_sound {d b : ℕ} [NeZero d] {levels : ℕ → List (List ℕ)}
    {certs : ℕ → List Cert} (hc : CheckedCase d b levels certs) {T : Finset (ZMod d)}
    (h0 : 0 ∉ T) (hadm : (b : ZMod d) ∉ insert 0 T + insert 0 T + insert 0 T)
    {z : ZMod d → ℝ} (hw : WidthsHold d b T z) : ∑ r, z r ≤ (d : ℝ) / 30 := by
  have hs := natSupport_mem h0 hadm hc.empty hc.grow
  obtain ⟨c, hc', u, _, hu, ht⟩ := exists_twist (hc.cover _) hs
  have hdual := List.all_eq_true.mp (hc.duals _) c hc'
  have hrange : ∀ r ∈ c.support, r < d := by
    have hs := hdual
    simp only [certOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hs
    exact fun r hr => (hs.1.1.1.2 r hr).2
  have himage := image_twist ht
  simp only [unitOK, Bool.and_eq_true, Nat.beq_eq, Nat.mul_eq] at hu
  have hcop : Nat.Coprime u d := hu.1
  rw [sum_twist hw hcop hrange himage]
  exact certOK_sound hdual (wordBounds hw hcop hu.2 hrange himage)

end Erdos361.Certificates.LiteralConductor
