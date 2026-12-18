module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Contraction of saturated doubled supports -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.A15

private theorem mem_reflection_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (b x : G) : x ∈ T.image (fun y => b - y) ↔ b - x ∈ T := by
  constructor
  · rintro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    simpa [sub_sub_cancel] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨b - x, h, sub_sub_cancel _ _⟩

private theorem reflect_fixed {G : Type*} [AddCommGroup G] {f b : G} (hf : f + f = b) :
    b - f = f := by rw [← hf]; abel

private theorem disjoint_reflection {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} {b : G} (hb : b ∉ T + T) :
    Disjoint T (T.image (fun x => b - x)) := by
  rw [Finset.disjoint_left]
  intro x hx hxR
  exact hb (Finset.mem_add.mpr ⟨x, hx, b - x, (mem_reflection_iff T b x).mp hxR,
    by abel⟩)

private theorem fixed_unique {e : ℕ} (he : Odd e) {f x b : ZMod e}
    (hf : f + f = b) (hx : x + x = b) : x = f := by
  have hzero : (x - f) + (x - f) = 0 := calc
    _ = (x + x) - (f + f) := by abel
    _ = 0 := by rw [hx, hf, sub_self]
  exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero he).mp hzero)

private theorem exists_fixed {e : ℕ} [NeZero e] (he : Odd e) (b : ZMod e) :
    ∃ f : ZMod e, f + f = b := by
  have hu : IsUnit (2 : ZMod e) := (ZMod.isUnit_iff_coprime 2 e).mpr he.coprime_two_left
  refine ⟨(2 : ZMod e)⁻¹ * b, ?_⟩
  calc
    _ = (2 : ZMod e) * ((2 : ZMod e)⁻¹ * b) := by ring
    _ = b := by rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

/-- Every nonfixed reflected pair meets a saturated doubled support. -/
theorem saturated_pair_cover {e : ℕ} [NeZero e] {T : Finset (ZMod e)} {b f : ZMod e}
    (hT : 2 * T.card + 1 = e) (hb : b ∉ T + T) (hf : f + f = b) :
    ∀ x : ZMod e, x ≠ f → x ∈ T ∨ b - x ∈ T := by
  classical
  let R := T.image (fun x => b - x)
  have hfT : f ∉ T := fun h => hb (Finset.mem_add.mpr ⟨f, h, f, h, hf⟩)
  have hfR : f ∉ R := fun hr => hfT (by
    have hx := (mem_reflection_iff T b f).mp hr
    rwa [reflect_fixed hf] at hx)
  have hdisj : Disjoint T R := disjoint_reflection hb
  have hRc : R.card = T.card := Finset.card_image_of_injective _ sub_right_injective
  have hcover : insert f (T ∪ R) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simpa using And.intro hfT hfR),
      Finset.card_union_of_disjoint hdisj, hRc, ZMod.card]
    omega
  intro x hx
  have hmem : x ∈ insert f (T ∪ R) := by rw [hcover]; exact Finset.mem_univ x
  exact (Finset.mem_union.mp ((Finset.mem_insert.mp hmem).resolve_left hx)).imp
    id ((mem_reflection_iff T b x).mp)

/-- A proper quotient of a saturated support contains its fixed point and meets
every complementary pair. The fixed fiber is occupied because the upstairs fixed
point has a distinct lift in that fiber. -/
private theorem projected_pair_cover {e d : ℕ} [NeZero e] [NeZero d]
    {T : Finset (ZMod e)} {b : ZMod e}
    (hT : 2 * T.card + 1 = e) (hb : b ∉ T + T) (hd : d ∣ e) (hdlt : d < e) :
    ∃ (f : ZMod e), f + f = b ∧
      (f.cast : ZMod d) ∈ T.image (ZMod.cast : ZMod e → ZMod d) ∧
      ∀ x : ZMod d, x ≠ f.cast →
        x ∈ T.image (ZMod.cast : ZMod e → ZMod d) ∨
        (b.cast : ZMod d) - x ∈ T.image (ZMod.cast : ZMod e → ZMod d) := by
  classical
  let π := ZMod.castHom hd (ZMod d)
  have he : Odd e := ⟨T.card, by omega⟩
  obtain ⟨f, hf⟩ := exists_fixed he b
  refine ⟨f, hf, ?_, ?_⟩
  · change π f ∈ T.image π
    have hn : f + (d : ZMod e) ≠ f := by
      intro h
      have hdCast : (d : ZMod e) = 0 := add_left_cancel (h.trans (add_zero f).symm)
      exact (not_le.mpr hdlt) (Nat.le_of_dvd (NeZero.pos d)
        ((ZMod.natCast_eq_zero_iff _ _).mp hdCast))
    have hshift : π (f + (d : ZMod e)) = π f := by
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
    have hfixed : π f + π f = π b := by rw [← map_add, hf]
    rcases saturated_pair_cover hT hb hf _ hn with hs | hs
    · exact Finset.mem_image.mpr ⟨_, hs, hshift⟩
    · refine Finset.mem_image.mpr ⟨_, hs, ?_⟩
      rw [map_sub, hshift, reflect_fixed hfixed]
  · intro x hx
    change x ≠ π f at hx
    change x ∈ T.image π ∨ π b - x ∈ T.image π
    obtain ⟨y, rfl⟩ := ZMod.castHom_surjective hd x
    have hy : y ≠ f := fun h => hx (congrArg π h)
    rcases saturated_pair_cover hT hb hf y hy with hs | hs
    · exact Or.inl (Finset.mem_image.mpr ⟨y, hs, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨b - y, hs, map_sub _ _ _⟩)

private theorem erased_pair_cover {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} {b f : G} (hf : f + f = b)
    (hcover : ∀ x : G, x ≠ f → x ∈ C ∨ b - x ∈ C) :
    let T := C.erase f
    let R := T.image (fun x => b - x)
    f ∉ T ∪ R ∧ insert f (T ∪ R) = Finset.univ := by
  dsimp only
  have hnotR : f ∉ (C.erase f).image (fun x => b - x) := by
    rw [mem_reflection_iff, reflect_fixed hf]
    exact Finset.notMem_erase f C
  refine ⟨fun h => (Finset.mem_union.mp h).elim (Finset.notMem_erase f C) hnotR, ?_⟩
  ext x
  simp only [Finset.mem_univ, iff_true]
  by_cases hx : x = f
  · exact Finset.mem_insert.mpr (Or.inl hx)
  · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
    rcases hcover x hx with h | h
    · exact Or.inl (Finset.mem_erase.mpr ⟨hx, h⟩)
    · refine Or.inr ((mem_reflection_iff _ b x).mpr (Finset.mem_erase.mpr ⟨?_, h⟩))
      intro h
      have h' := congrArg (b - ·) h
      rw [sub_sub_cancel, reflect_fixed hf] at h'
      exact hx h'

/-- The image of a saturated doubled support in every proper divisor quotient
has at least the minimum cardinality for a contraction. -/
theorem saturated_doubled_image_rank {e d : ℕ} [NeZero e] [NeZero d]
    {T : Finset (ZMod e)} {b : ZMod e} (hT : 2 * T.card + 1 = e) (hb : b ∉ T + T)
    (hd : d ∣ e) (hdlt : d < e) :
    (d + 1) / 2 ≤ (T.image (ZMod.cast : ZMod e → ZMod d)).card := by
  classical
  let π := ZMod.castHom hd (ZMod d)
  let C := T.image π
  obtain ⟨f, hf, hfC, hcover⟩ := projected_pair_cover hT hb hd hdlt
  change π f ∈ C at hfC
  have hf' : π f + π f = π b := by rw [← map_add, hf]
  let U := C.erase (π f)
  let R := U.image (fun x => π b - x)
  obtain ⟨hn, hfull⟩ := erased_pair_cover hf' hcover
  have hcount : (U ∪ R).card + 1 = d := by
    have h := congrArg Finset.card hfull
    rwa [Finset.card_insert_of_notMem hn, Finset.card_univ, ZMod.card] at h
  have hle := Finset.card_union_le U R
  have hR : R.card = U.card := Finset.card_image_of_injective _ sub_right_injective
  have hU : U.card + 1 = C.card := by
    rw [show U = C.erase (π f) from rfl, Finset.card_erase_of_mem hfC]
    have hp : 0 < C.card := Finset.card_pos.mpr ⟨_, hfC⟩
    omega
  change (d + 1) / 2 ≤ C.card
  omega

/-- A minimum-size proper image contracts to a saturated lower support.
Every lift of a selected quotient label belongs to the upstairs support. -/
theorem saturated_doubled_contraction {e d : ℕ} [NeZero e] [NeZero d]
    {T : Finset (ZMod e)} {b : ZMod e}
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hb : b ∉ T + T)
    (hd : d ∣ e) (hdlt : d < e) (hbd : (b.cast : ZMod d) ≠ 0)
    (hcard : (T.image (ZMod.cast : ZMod e → ZMod d)).card = (d + 1) / 2) :
    ∃ U : Finset (ZMod d), 0 ∈ U ∧ 2 * U.card + 1 = d ∧
      (b.cast : ZMod d) ∉ U + U ∧ ∀ x : ZMod e, (x.cast : ZMod d) ∈ U → x ∈ T := by
  classical
  let π := ZMod.castHom hd (ZMod d)
  let C := T.image π
  obtain ⟨f, hf, hfC, hcover⟩ := projected_pair_cover hT hb hd hdlt
  change π f ∈ C at hfC
  change π b ≠ 0 at hbd
  have hf' : π f + π f = π b := by rw [← map_add, hf]
  let U := C.erase (π f)
  let R := U.image (fun x => π b - x)
  obtain ⟨hn, hfull⟩ := erased_pair_cover hf' hcover
  have hcount : (U ∪ R).card + 1 = d := by
    have h := congrArg Finset.card hfull
    rwa [Finset.card_insert_of_notMem hn, Finset.card_univ, ZMod.card] at h
  have hodd : Odd d := by
    obtain ⟨q, hq⟩ := hd
    have he : Odd e := ⟨T.card, by omega⟩
    rw [hq] at he
    exact Nat.Odd.of_mul_left he
  have hU : 2 * U.card + 1 = d := by
    change C.card = (d + 1) / 2 at hcard
    rw [show U = C.erase (π f) from rfl, Finset.card_erase_of_mem hfC, hcard]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hR : R.card = U.card := Finset.card_image_of_injective _ sub_right_injective
  have hdisj : Disjoint U R := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hi := Finset.card_union_add_card_inter U R
    omega
  have hU₀ : 0 ∈ U := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨0, hT₀, map_zero π⟩⟩
    intro h
    exact hbd (by rw [← hf', ← h, add_zero])
  refine ⟨U, hU₀, hU, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp h
    change x + y = π b at hxy
    have hxb : x = π b - y := by rw [← hxy]; abel
    exact (Finset.disjoint_left.mp hdisj) hx (Finset.mem_image.mpr ⟨y, hy, hxb.symm⟩)
  · intro x hx
    change π x ∈ U at hx
    have hxF : x ≠ f := fun h => (Finset.mem_erase.mp hx).1 (congrArg π h)
    rcases saturated_pair_cover hT hb hf x hxF with h | h
    · exact h
    · have hneg : π b - π x ∈ U := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨b - x, h, map_sub _ _ _⟩⟩
        intro hn'
        have h'' := congrArg (π b - ·) hn'
        rw [sub_sub_cancel, reflect_fixed hf'] at h''
        exact (Finset.mem_erase.mp hx).1 h''
      exact ((Finset.disjoint_left.mp hdisj) hx ((mem_reflection_iff U (π b) (π x)).mpr hneg)).elim

/-- Repeated contraction reaches a saturated support with the stronger proper-divisor
ranks. Every original lift of one of the final labels lies in the initial support. -/
theorem exists_contracted_doubled_support {e : ℕ} [NeZero e] (T : Finset (ZMod e))
    (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hb : b ∉ T + T) :
    ∃ (d : ℕ) (U : Finset (ZMod d)), d ∣ e ∧ 1 < d ∧ 0 ∈ U ∧
      2 * U.card + 1 = d ∧ (b.cast : ZMod d) ∉ U + U ∧ ContractedTailRanks U b.cast ∧
      ∀ x : ZMod e, (x.cast : ZMod d) ∈ U → x ∈ T := by
  classical
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have he : 1 < e := by have := Finset.card_pos.mpr ⟨0, hT₀⟩; omega
    have : NeZero e := ⟨by omega⟩
    by_cases hc : ContractedTailRanks T b
    · refine ⟨e, T, dvd_rfl, he, hT₀, hT, ?_, ?_, ?_⟩
      · simpa only [ZMod.cast_id', id_eq] using hb
      · simpa only [ZMod.cast_id', id_eq] using hc
      · intro x hx
        simpa only [ZMod.cast_id', id_eq] using hx
    unfold ContractedTailRanks at hc
    push Not at hc
    obtain ⟨d, hd₀, hdlt, hde, hbd, hsmall⟩ := hc
    have : NeZero d := ⟨by omega⟩
    have hmin := saturated_doubled_image_rank hT hb hde hdlt
    have hodd : Odd d := by
      obtain ⟨q, hq⟩ := hde
      have heodd : Odd e := ⟨T.card, by omega⟩
      rw [hq] at heodd
      exact Nat.Odd.of_mul_left heodd
    have hcard : (T.image (ZMod.cast : ZMod e → ZMod d)).card = (d + 1) / 2 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨U, hU₀, hU, hUb, hpull⟩ :=
      saturated_doubled_contraction hT₀ hT hb hde hdlt hbd hcard
    obtain ⟨m, W, hmd, hm₀, hW₀, hW, hWb, hrank, hfull⟩ :=
      ih d hdlt U (b.cast : ZMod d) hU₀ hU hUb
    have hcompose (x : ZMod e) : ((x.cast : ZMod d).cast : ZMod m) = (x.cast : ZMod m) :=
      congrArg (fun ψ : ZMod e →+* ZMod m => ψ x) (ZMod.castHom_comp hmd hde)
    refine ⟨m, W, hmd.trans hde, hm₀, hW₀, hW, ?_, ?_, ?_⟩
    · simpa only [hcompose b] using hWb
    · simpa only [hcompose b] using hrank
    · intro x hx
      apply hpull x
      apply hfull (x.cast : ZMod d)
      rwa [hcompose x]

end Erdos361.A15
