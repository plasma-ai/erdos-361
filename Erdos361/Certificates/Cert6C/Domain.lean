module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Ring.Parity

/-! # Half supports and positive labels in the normalized prime quotient -/

@[expose] public section

namespace Erdos361.Certificates.Cert6C

/-- Half supports containing zero and disjoint from their target reflection. The target
is the residue `e - 1`. -/
def halfSupports (e : ℕ) : Finset (Finset ℕ) :=
  (Finset.range e).powerset.filter fun T =>
    0 ∈ T ∧ T.card = (e - 1) / 2 ∧ ∀ r ∈ T, e - 1 - r ∉ T

/-- The nonzero labels outside the reflection of the half support. -/
def eligible (e : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Finset.range e).filter fun r => r ≠ 0 ∧ e - 1 - r ∉ T

/-- Choose one label per reflection pair using the lower labels of the pairs. -/
def pairedHalf (e : ℕ) (L : Finset ℕ) : Finset ℕ :=
  insert 0 (L ∪ (((Finset.Ico 1 ((e - 1) / 2)) \ L).image (fun r => e - 1 - r)))

/-- A list of choices from the lower half generates the full half-support domain. -/
def pairedHalfSupports (e : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 1 ((e - 1) / 2)).powerset.image (pairedHalf e)

/-- A saturated half support of an odd positive order chooses exactly one from every
reflection pair and omits the fixed point. -/
theorem halfSupports_subset_paired {e : ℕ} (he : 1 < e) (hodd : Odd e) :
    halfSupports e ⊆ pairedHalfSupports e := by
  intro T hT
  unfold halfSupports at hT
  obtain ⟨hTdomain, hzero, hcard, hreflect⟩ := Finset.mem_filter.mp hT
  have hdom := Finset.mem_powerset.mp hTdomain
  let h := (e - 1) / 2
  let F := Finset.Ico 1 h
  let L := T ∩ F
  let R := (F \ L).image (fun r => e - 1 - r)
  have hL : L ⊆ F := Finset.inter_subset_right
  have heh : e = 2 * h + 1 := by
    have hp := Nat.odd_iff.mp hodd
    dsimp only [h]
    omega
  have hRlarge (r : ℕ) (hr : r ∈ R) : h < r := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hx' := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
    omega
  have hsub : T ⊆ insert 0 (L ∪ R) := by
    intro r hr
    by_cases hr₀ : r = 0
    · exact Finset.mem_insert.mpr (Or.inl hr₀)
    by_cases hrL : r < h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨hr, Finset.mem_Ico.mpr ⟨by omega, hrL⟩⟩))
    have hrN : r < e := Finset.mem_range.mp (hdom hr)
    have hrh : r ≠ h := by
      intro hre
      have hs : e - 1 - r = r := by omega
      exact hreflect r hr (hs.symm ▸ hr)
    have hrend : r ≠ e - 1 := by
      intro hre
      exact (hreflect 0 hzero) (by simpa only [Nat.sub_zero, hre] using hr)
    have hrF : e - 1 - r ∈ F := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hrnot : e - 1 - r ∉ L := fun hmem =>
      hreflect r hr (Finset.mem_inter.mp hmem).1
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨e - 1 - r, Finset.mem_sdiff.mpr ⟨hrF, hrnot⟩, by omega⟩))
  have hRcard : R.card = F.card - L.card := by
    rw [Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hL]
    intro x hx y hy hxy
    have hx' := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
    have hy' := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hy).1).2
    change e - 1 - x = e - 1 - y at hxy
    omega
  have hdis : Disjoint L R := Finset.disjoint_left.mpr fun r hl hr =>
    (not_lt_of_ge (hRlarge r hr).le) (Finset.mem_Ico.mp (hL hl)).2
  have hno : 0 ∉ L ∪ R := by
    intro hr
    rcases Finset.mem_union.mp hr with hr | hr
    · have hf := (Finset.mem_Ico.mp (hL hr)).1
      omega
    · have hf := hRlarge 0 hr
      omega
  have hsize : (insert 0 (L ∪ R)).card ≤ T.card := by
    have hle := Finset.card_le_card hL
    have hF : F.card = h - 1 := Nat.card_Ico 1 h
    rw [Finset.card_insert_of_notMem hno, Finset.card_union_of_disjoint hdis, hRcard, hF, hcard]
    omega
  exact Finset.mem_image.mpr
    ⟨L, Finset.mem_powerset.mpr hL, (Finset.eq_of_subset_of_card_le hsub hsize).symm⟩

end Erdos361.Certificates.Cert6C
