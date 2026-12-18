module

public import Mathlib.GroupTheory.Index
public import OpenMathAgents.Kneser
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Kneser's theorem for repeated sums that miss a point

These statements hold in every finite abelian group. The outer range applies them to the
residues modulo the least element of a submonoid. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

/-- Kneser's theorem for `h` copies of a set `D ∋ 0` whose sum misses `g`. The stabilizer `H`
of the sum misses `g`. If `D` meets `j` cosets of `H`, then `h (j - 1) + 2` is at most the
index of `H`. The members of `H` are exactly the periods of the sum. -/
theorem exists_addSubgroup_of_notMem_sumFinset {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G} (hD : (0 : G) ∈ D) {h : ℕ} (hh : 1 ≤ h) {g : G}
    (hmiss : g ∉ OpenMathAgents.sumFinset (fun _ : Fin h => D)) :
    ∃ H : AddSubgroup G, g ∉ H ∧ ∃ j : ℕ,
      (D + OpenMathAgents.subFin H).card = j * Nat.card H ∧ h * (j - 1) + 2 ≤ H.index ∧
      ∀ η : G, η ∈ H ↔ ∀ w ∈ OpenMathAgents.sumFinset (fun _ : Fin h => D),
        η + w ∈ OpenMathAgents.sumFinset (fun _ : Fin h => D) := by
  classical
  set W := OpenMathAgents.sumFinset (fun _ : Fin h => D)
  set H := OpenMathAgents.addStab W
  set η := (OpenMathAgents.subFin H).card
  have hη : η = Nat.card H := by
    simp only [η, OpenMathAgents.subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hindex : η * H.index = Fintype.card G := by
    rw [hη, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]
  have hηpos : 0 < η := Finset.card_pos.mpr (OpenMathAgents.subFin_nonempty H)
  have hW0 : (0 : G) ∈ W :=
    (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hD, by simp⟩
  have hgH : g ∉ H := by
    intro hgmem
    apply hmiss
    have hstab : g +ᵥ W = W := hgmem
    rw [← hstab]
    exact Finset.mem_vadd_finset.mpr ⟨0, hW0, by simp⟩
  obtain ⟨j, hj⟩ : ∃ j, (D + OpenMathAgents.subFin H).card = j * η :=
    ⟨_, OpenMathAgents.card_add_subFin D H⟩
  have hkneser := OpenMathAgents.kneser_multi h hh (fun _ : Fin h => D) (fun _ => ⟨0, hD⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hkneser
  change h * (D + OpenMathAgents.subFin H).card ≤ W.card + (h - 1) * η at hkneser
  rw [hj] at hkneser
  -- `W` misses the coset `g + H`, so `|W| + |H|` is at most the group order.
  have hdisjoint : Disjoint W (g +ᵥ OpenMathAgents.subFin H) := by
    rw [Finset.disjoint_left]
    intro u hu hcoset
    obtain ⟨t, ht, rfl⟩ := Finset.mem_vadd_finset.mp hcoset
    have hstab : -t +ᵥ W = W := H.neg_mem ((OpenMathAgents.mem_subFin H t).mp ht)
    apply hmiss
    rw [← hstab]
    exact Finset.mem_vadd_finset.mpr ⟨_, hu, by simp⟩
  have hWG : W.card + η ≤ Fintype.card G := by
    have hunion := Finset.card_union_of_disjoint hdisjoint
    rw [Finset.card_vadd_finset] at hunion
    have h := Finset.card_le_univ (W ∪ (g +ᵥ OpenMathAgents.subFin H))
    rw [hunion] at h
    exact h
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hD' : (D + OpenMathAgents.subFin H).Nonempty :=
      ⟨_, Finset.add_mem_add hD (OpenMathAgents.zero_mem_subFin H)⟩
    rw [← Finset.card_pos, hj, show j = 0 by omega, Nat.zero_mul] at hD'
    exact Nat.lt_irrefl 0 hD'
  refine ⟨H, hgH, j, by rw [hj, hη], ?_, fun η => ?_⟩
  swap
  · -- A period maps `W` into itself, and a translate of `W` inside `W` equals `W`.
    constructor
    · intro hηH w hw
      have hstab : η +ᵥ W = W := hηH
      rw [← hstab]
      exact Finset.vadd_mem_vadd_finset hw
    · intro hper
      have hsub : η +ᵥ W ⊆ W := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp hz
        exact hper w hw
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset])
  -- `h j η ≤ |W| + (h - 1) η ≤ (index - 1) η + (h - 1) η`.
  have hmain : η * (h * j + 1) ≤ η * (H.index + (h - 1)) := by
    have hsum : h * (j * η) + η ≤ η * H.index + (h - 1) * η := by
      rw [hindex]
      omega
    calc η * (h * j + 1) = h * (j * η) + η := by ring
      _ ≤ η * H.index + (h - 1) * η := hsum
      _ = η * (H.index + (h - 1)) := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hmain hηpos
  have hjj : h * (j - 1) + h = h * j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
  omega

open Classical in
/-- If every coset of `H` holds at most half of its points in `D₀`, then a subset `D` of `D₀`
has at most half as many points as the union `D + H` of the cosets it meets. -/
theorem two_mul_card_le_card_add_subFin {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G} {D D₀ : Finset G} (hD : D ⊆ D₀)
    (hhalf : ∀ g : G, 2 * (D₀.filter fun u => u - g ∈ H).card ≤ Nat.card H) :
    2 * D.card ≤ (D + OpenMathAgents.subFin H).card := by
  classical
  set A := D + OpenMathAgents.subFin H
  set η := (OpenMathAgents.subFin H).card
  have hη : η = Nat.card H := by
    simp only [η, OpenMathAgents.subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hηpos : 0 < η := Finset.card_pos.mpr (OpenMathAgents.subFin_nonempty H)
  -- Each point of `D` lies in `η` of the translates `g + H` with `g ∈ A`.
  have hfiber (u : G) (hu : u ∈ D) : (A.filter fun g => u - g ∈ H).card = η := by
    have hset : A.filter (fun g => u - g ∈ H) = u +ᵥ OpenMathAgents.subFin H := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_vadd_finset, OpenMathAgents.mem_subFin,
        vadd_eq_add]
      constructor
      · rintro ⟨_, hg⟩
        exact ⟨g - u, by simpa using H.neg_mem hg, by abel⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨Finset.add_mem_add hu ((OpenMathAgents.mem_subFin H t).mpr ht), ?_⟩
        simpa using H.neg_mem ht
    rw [hset, Finset.card_vadd_finset]
  have hcount : ∑ g ∈ A, (D.filter fun u => u - g ∈ H).card = D.card * η := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hbound : 2 * ∑ g ∈ A, (D.filter fun u => u - g ∈ H).card ≤ A.card * η := by
    rw [Finset.mul_sum]
    calc ∑ g ∈ A, 2 * (D.filter fun u => u - g ∈ H).card
        ≤ ∑ _g ∈ A, η := Finset.sum_le_sum fun g _ =>
          (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset_filter _ hD))).trans
            (hη ▸ hhalf g)
      _ = A.card * η := by rw [Finset.sum_const, smul_eq_mul]
  rw [hcount] at hbound
  have : 2 * D.card * η ≤ A.card * η := by rw [Nat.mul_assoc]; exact hbound
  exact Nat.le_of_mul_le_mul_right this hηpos

/-- A sum of `m` copies of `D + H` differs by a member of `H` from a sum of `m` copies of `D`. -/
theorem exists_sub_mem_of_mem_sumFinset_add_subFin {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G} {D : Finset G} :
    ∀ {m : ℕ} {z : G}, z ∈ OpenMathAgents.sumFinset (fun _ : Fin m => D + OpenMathAgents.subFin H) →
      ∃ w ∈ OpenMathAgents.sumFinset (fun _ : Fin m => D), z - w ∈ H
  | 0, z, hz => by
    refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
    rw [OpenMathAgents.sumFinset, Finset.mem_singleton] at hz
    rw [hz, sub_zero]
    exact H.zero_mem
  | m + 1, z, hz => by
    obtain ⟨z', hz', u, hu, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a, ha, η, hη, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨w, hw, hzw⟩ := exists_sub_mem_of_mem_sumFinset_add_subFin hz'
    refine ⟨w + a, Finset.add_mem_add hw ha, ?_⟩
    have hηH := (OpenMathAgents.mem_subFin H η).mp hη
    have : z' + (a + η) - (w + a) = (z' - w) + η := by abel
    rw [this]
    exact H.add_mem hzw hηH

/-- A sum of `m + 1` copies of `D + H` is a union of cosets of `H`. -/
theorem add_mem_sumFinset_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H : AddSubgroup G} {D : Finset G} {η : G} (hη : η ∈ H) {m : ℕ} {w : G}
    (hw : w ∈ OpenMathAgents.sumFinset (fun _ : Fin (m + 1) => D + OpenMathAgents.subFin H)) :
    η + w ∈ OpenMathAgents.sumFinset (fun _ : Fin (m + 1) => D + OpenMathAgents.subFin H) := by
  obtain ⟨w₁, hw₁, u, hu, rfl⟩ := Finset.mem_add.mp hw
  obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp hu
  have hηt : η + t ∈ OpenMathAgents.subFin H :=
    (OpenMathAgents.mem_subFin H _).mpr (H.add_mem hη ((OpenMathAgents.mem_subFin H t).mp ht))
  exact Finset.mem_add.mpr ⟨w₁, hw₁, a + (η + t), Finset.add_mem_add ha hηt, by abel⟩

/-- If `D ∋ 0` and `D + H` has at most twice as many points as `H`, then `D` meets at most two
cosets of `H`: any two points of `D` outside `H` lie in one coset. -/
theorem sub_mem_of_card_add_subFin_le {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H : AddSubgroup G} {D : Finset G} (hD : (0 : G) ∈ D)
    (hcard : (D + OpenMathAgents.subFin H).card ≤ 2 * Nat.card H) {a b : G} (ha : a ∈ D)
    (hb : b ∈ D) (haH : a ∉ H) (hbH : b ∉ H) : a - b ∈ H := by
  classical
  by_contra hab
  set C := OpenMathAgents.subFin H
  have hC : C.card = Nat.card H := by
    simp only [C, OpenMathAgents.subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : 0 < C.card := Finset.card_pos.mpr (OpenMathAgents.subFin_nonempty H)
  have hcoset {c : G} (hc : c ∈ D) : c +ᵥ C ⊆ D + C := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_vadd_finset.mp hz
    exact Finset.add_mem_add hc ht
  have hdisj {c c' : G} (hcc' : c - c' ∉ H) : Disjoint (c +ᵥ C) (c' +ᵥ C) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_vadd_finset.mp hz
    obtain ⟨t', ht', heq⟩ := Finset.mem_vadd_finset.mp hz'
    apply hcc'
    rw [vadd_eq_add, vadd_eq_add] at heq
    have hsub : c - c' = t' - t := by
      rw [sub_eq_sub_iff_add_eq_add, ← heq]
      abel
    rw [hsub]
    exact H.sub_mem ((OpenMathAgents.mem_subFin H _).mp ht') ((OpenMathAgents.mem_subFin H _).mp ht)
  have h0a : (0 : G) - a ∉ H := fun h => haH (by simpa using H.neg_mem h)
  have h0b : (0 : G) - b ∉ H := fun h => hbH (by simpa using H.neg_mem h)
  -- The cosets `H`, `a + H` and `b + H` are disjoint and lie in `D + H`.
  have hunion := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (hcoset hD) (hcoset ha)) (hcoset hb))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj h0b, hdisj hab⟩),
    Finset.card_union_of_disjoint (hdisj h0a), Finset.card_vadd_finset, Finset.card_vadd_finset,
    Finset.card_vadd_finset] at hunion
  omega

/-- If `0` and `r` lie in `D`, then `j r` lies in the sum of `m ≥ j` copies of `D`. -/
theorem nsmul_mem_sumFinset {G : Type} [AddCommGroup G] [DecidableEq G] {D : Finset G}
    (hD : (0 : G) ∈ D) {r : G} (hr : r ∈ D) :
    ∀ {m j : ℕ}, j ≤ m → j • r ∈ OpenMathAgents.sumFinset (fun _ : Fin m => D)
  | 0, j, hj => by
    rw [Nat.le_zero.mp hj, zero_nsmul]
    exact Finset.mem_singleton_self 0
  | m + 1, j, hj => by
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact Finset.mem_add.mpr ⟨j • r, nsmul_mem_sumFinset hD hr (by omega), 0, hD, add_zero _⟩
    · obtain rfl : j = m + 1 := by omega
      exact Finset.mem_add.mpr ⟨m • r, nsmul_mem_sumFinset hD hr le_rfl, r, hr,
        (succ_nsmul r m).symm⟩

open Classical in
/-- If a coset `g + H` holds more than half of its points in `D`, every point of the coset
`2 g + H` is a sum of two points of `D`. -/
theorem exists_add_eq_of_two_mul_card_gt {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {H : AddSubgroup G} {D : Finset G} {g : G}
    (hmaj : Nat.card H < 2 * (D.filter fun u => u - g ∈ H).card) {u : G}
    (hu : u - 2 • g ∈ H) : ∃ a ∈ D, ∃ b ∈ D, a + b = u := by
  classical
  set F := D.filter fun u => u - g ∈ H
  set C := g +ᵥ OpenMathAgents.subFin H
  have hC : C.card = Nat.card H := by
    rw [Finset.card_vadd_finset]
    simp only [OpenMathAgents.subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcoset {a : G} (ha : a - g ∈ H) : a ∈ C :=
    Finset.mem_vadd_finset.mpr ⟨a - g, (OpenMathAgents.mem_subFin H _).mpr ha, by
      simp [vadd_eq_add]⟩
  have hFC : F ⊆ C := fun a ha => hcoset (Finset.mem_filter.mp ha).2
  -- The reflection `a ↦ u - a` maps `F` into the same coset.
  have hRC : F.image (u - ·) ⊆ C := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    apply hcoset
    have : u - a - g = (u - 2 • g) - (a - g) := by rw [two_nsmul]; abel
    rw [this]
    exact H.sub_mem hu (Finset.mem_filter.mp ha).2
  have hcard : C.card < F.card + (F.image (u - ·)).card := by
    rw [Finset.card_image_of_injective _ sub_right_injective, hC]
    omega
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hFC hRC hcard
  obtain ⟨haF, haR⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hbF, hba⟩ := Finset.mem_image.mp haR
  exact ⟨a, (Finset.mem_filter.mp haF).1, b, (Finset.mem_filter.mp hbF).1, by
    rw [← hba]; abel⟩

/-- A subgroup of the residues modulo `x` holds exactly the residues of the multiples of its
index. -/
theorem intCast_mem_iff_index_dvd {x : ℕ} [NeZero x] (H : AddSubgroup (ZMod x)) (y : ℤ) :
    (y : ZMod x) ∈ H ↔ (H.index : ℤ) ∣ y := by
  have hdx : H.index ∣ x := by simpa [Nat.card_zmod] using H.index_dvd_card
  have hd1 : (H.index : ZMod x) ∈ H := by simpa using H.nsmul_index_mem (1 : ZMod x)
  have hpos : 0 < H.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  -- `H` is generated by its index, since both subgroups have `x / index` elements.
  have hcard : Nat.card H ≤ Nat.card (AddSubgroup.zmultiples (H.index : ZMod x)) := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne x), Nat.gcd_eq_right hdx,
      Nat.le_div_iff_mul_le hpos]
    have hmul := H.card_mul_index
    rw [Nat.card_zmod] at hmul
    exact hmul.le
  have heq := AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hd1) hcard
  have hmem : (y : ZMod x) ∈ H ↔ (y : ZMod x) ∈ AddSubgroup.zmultiples (H.index : ZMod x) := by
    rw [heq]
  rw [hmem, AddSubgroup.mem_zmultiples_iff]
  have hdx' : (H.index : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr hdx
  constructor
  · rintro ⟨m, hm⟩
    have hcast : ((m * H.index : ℤ) : ZMod x) = (y : ZMod x) := by
      rw [← hm]
      push_cast
      rw [zsmul_eq_mul]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
    have hsub := dvd_trans hdx' hcast
    have : (H.index : ℤ) ∣ y - m * H.index + m * H.index := dvd_add hsub (dvd_mul_left _ _)
    simpa using this
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; rw [zsmul_eq_mul]; ring⟩

/-- A subgroup of the residues modulo `x` holds exactly the residues of the multiples of its
index, for natural numbers. -/
theorem natCast_mem_iff_index_dvd {x : ℕ} [NeZero x] (H : AddSubgroup (ZMod x)) (y : ℕ) :
    (y : ZMod x) ∈ H ↔ H.index ∣ y := by
  have h := intCast_mem_iff_index_dvd H (y : ℤ)
  rwa [Int.cast_natCast, Int.natCast_dvd_natCast] at h

/-- If `n` lies outside a subgroup `H` of the residues modulo `x`, the index of `H` does not
divide `n`. -/
theorem not_index_dvd_of_natCast_notMem {x n : ℕ} {H : AddSubgroup (ZMod x)}
    (hn : (n : ZMod x) ∉ H) : ¬ H.index ∣ n := by
  rintro ⟨m, rfl⟩
  apply hn
  have hmem := H.nsmul_mem (H.nsmul_index_mem (1 : ZMod x)) m
  simpa [smul_eq_mul, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hmem

end Erdos361
