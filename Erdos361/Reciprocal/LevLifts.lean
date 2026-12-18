module

public import Erdos361.Reciprocal.RepeatedSumset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max

public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Zero supplies the same residue as the right endpoint. -/
theorem cast_residue_image_erase_top {B : Finset ℕ} {L : ℕ} [NeZero L]
    (hzero : 0 ∈ B) :
    B.image (fun x : ℕ => (x : ZMod L)) = (B.erase L).image (fun x : ℕ => (x : ZMod L)) := by
  apply Finset.Subset.antisymm _ (Finset.image_mono _ (Finset.erase_subset _ _))
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  by_cases heq : x = L
  · subst x
    refine Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨NeZero.ne L |>.symm, hzero⟩, ?_⟩
    simp
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨heq, hx⟩, rfl⟩

theorem cast_residue_injOn_erase_top {B : Finset ℕ} {L : ℕ}
    (hbounded : B ⊆ Finset.Icc 0 L) :
    Set.InjOn (fun x : ℕ => (x : ZMod L)) (↑(B.erase L) : Set ℕ) := by
  intro x hx y hy hxy
  have hlt {u : ℕ} (hu : u ∈ B.erase L) : u < L := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
    exact lt_of_le_of_ne (Finset.mem_Icc.mp (hbounded hmem)).2 hne
  have hval := congrArg ZMod.val hxy
  simpa only [ZMod.val_natCast_of_lt (hlt hx), ZMod.val_natCast_of_lt (hlt hy)] using hval

theorem card_cast_residues {B : Finset ℕ} {L : ℕ} [NeZero L] (hzero : 0 ∈ B) (htop : L ∈ B)
    (hbounded : B ⊆ Finset.Icc 0 L) :
    (B.image (fun x : ℕ => (x : ZMod L))).card = B.card - 1 := by
  rw [cast_residue_image_erase_top hzero, Finset.card_image_of_injOn
    (cast_residue_injOn_erase_top hbounded), Finset.card_erase_of_mem htop]

theorem image_repeatedSumset (B : Finset ℕ) (L j : ℕ) :
    (repeatedSumset B j).image (fun x : ℕ => (x : ZMod L)) =
      j • B.image (fun x : ℕ => (x : ZMod L)) := by
  induction j with
  | zero => simp [Finset.singleton_zero]
  | succ j ih =>
    change ((j + 1) • B).image (Nat.castAddMonoidHom (ZMod L)) =
      (j + 1) • B.image (Nat.castAddMonoidHom (ZMod L))
    rw [succ_nsmul, succ_nsmul, Finset.image_add]
    exact congrArg (· + B.image (fun x : ℕ => (x : ZMod L))) ih

theorem repeatedSumset_subset_succ {B : Finset ℕ} (hzero : 0 ∈ B) (j : ℕ) :
    repeatedSumset B j ⊆ repeatedSumset B (j + 1) := by
  intro x hx
  change x ∈ (j + 1) • B
  rw [succ_nsmul, Finset.mem_add]
  exact ⟨x, hx, 0, hzero, Nat.add_zero x⟩

/-- Every residue in the larger sumset has a new integer lift. For a residue
already represented at the preceding step, add `L` to its largest old lift. -/
theorem image_repeatedSumset_sdiff {B : Finset ℕ} {L : ℕ} [NeZero L]
    (htop : L ∈ B) (j : ℕ) :
    ((repeatedSumset B (j + 1) \ repeatedSumset B j).image (fun x : ℕ => (x : ZMod L))) =
      (j + 1) • B.image (fun x : ℕ => (x : ZMod L)) := by
  rw [← image_repeatedSumset B L (j + 1)]
  refine Finset.Subset.antisymm (Finset.image_mono _ Finset.sdiff_subset) ?_
  intro z hz
  let S := (repeatedSumset B j).filter (fun x : ℕ => (x : ZMod L) = z)
  by_cases hS : S.Nonempty
  · let x := S.max' hS
    obtain ⟨hx, hcast⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hcast' : ((x + L : ℕ) : ZMod L) = z := by
      rw [Nat.cast_add, hcast, ZMod.natCast_self, add_zero]
    refine Finset.mem_image.mpr ⟨x + L, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hcast'⟩
    · change x + L ∈ (j + 1) • B
      rw [succ_nsmul, Finset.mem_add]
      exact ⟨x, hx, L, htop, rfl⟩
    · intro hold
      have hin : x + L ∈ S := Finset.mem_filter.mpr ⟨hold, hcast'⟩
      have hle : x + L ≤ x := S.le_max' _ hin
      have hL := NeZero.pos L
      omega
  · obtain ⟨x, hx, hcast⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨hx, fun hold => hS ⟨x, Finset.mem_filter.mpr ⟨hold, hcast⟩⟩⟩, hcast⟩

/-- Count one new lift for each residue outside `W`, together with all the
given new lifts whose residues belong to `W`. -/
theorem card_repeatedSumset_sdiff_ge {B T : Finset ℕ} {L : ℕ} [NeZero L]
    {W : Finset (ZMod L)} (htop : L ∈ B) (j : ℕ)
    (hT : T ⊆ repeatedSumset B (j + 1) \ repeatedSumset B j)
    (himage : T.image (fun x : ℕ => (x : ZMod L)) ⊆ W) :
    (((j + 1) • B.image (fun x : ℕ => (x : ZMod L))) \ W).card + T.card ≤
      (repeatedSumset B (j + 1) \ repeatedSumset B j).card := by
  let D := repeatedSumset B (j + 1) \ repeatedSumset B j
  have hcount : (((j + 1) • B.image (fun x : ℕ => (x : ZMod L))) \ W).card ≤ (D \ T).card := by
    apply Finset.card_le_card_of_surjOn (fun x : ℕ => (x : ZMod L))
    intro z hz
    obtain ⟨hres, hnW⟩ := Finset.mem_sdiff.mp hz
    rw [← image_repeatedSumset_sdiff htop j] at hres
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hres
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hxt => hnW (himage (Finset.mem_image_of_mem _ hxt))⟩,
      rfl⟩
  simpa only [D, Finset.card_sdiff_add_card_eq_card hT] using Nat.add_le_add_right hcount T.card

end Erdos361.Reciprocal
