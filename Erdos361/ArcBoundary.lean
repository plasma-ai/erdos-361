module

public import Erdos361.OrbitStrips
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.Set.Finite.Range

/-!
# Arc endpoints and boundary strips on the circle

Real representatives identify the boundary of a projected open interval and
relate its endpoint neighborhoods to the finite cyclic grid counts.
-/

@[expose] public section

open Set

namespace Erdos361

/-- Image of the open interval under reduction modulo one. -/
def circleArc (a b : ℝ) : Set UnitAddCircle :=
  (fun x : ℝ => (x : UnitAddCircle)) '' Ioo a b

theorem isOpen_circleArc (a b : ℝ) : IsOpen (circleArc a b) :=
  QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo

/-- Within the fundamental interval, membership can be checked before
projection to the circle, including at the representative zero. -/
theorem coe_mem_circleArc_iff {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Ico 0 1) :
    (x : UnitAddCircle) ∈ circleArc a b ↔ x ∈ Ioo a b := by
  constructor
  · rintro ⟨y, hy, heq⟩
    have hy' : y ∈ Ico 0 (0 + (1 : ℝ)) := ⟨ha.trans hy.1.le, by simpa using hy.2.trans_le hb⟩
    have hx' : x ∈ Ico 0 (0 + (1 : ℝ)) := by simpa using hx
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hx').mp heq ▸ hy
  · intro h
    exact ⟨x, h, rfl⟩

/-- The frontier of the projected open interval is contained in its two endpoints. -/
theorem frontier_circleArc_subset (a b : ℝ) :
    frontier (circleArc a b) ⊆ {(a : UnitAddCircle), (b : UnitAddCircle)} := by
  have hc : IsClosed ((fun x : ℝ => (x : UnitAddCircle)) '' Icc a b) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hsub : closure (circleArc a b) ⊆ (fun x : ℝ => (x : UnitAddCircle)) '' Icc a b :=
    closure_minimal (Set.image_mono Ioo_subset_Icc_self) hc
  intro z hz
  rw [(isOpen_circleArc a b).frontier_eq] at hz
  obtain ⟨y, hy, rfl⟩ := hsub hz.1
  by_cases hl : y = a
  · simp [hl]
  by_cases hu : y = b
  · simp [hu]
  exact (hz.2 ⟨y, ⟨lt_of_le_of_ne hy.1 (Ne.symm hl), lt_of_le_of_ne hy.2 hu⟩, rfl⟩).elim

theorem finite_frontier_circleArc (a b : ℝ) : (frontier (circleArc a b)).Finite :=
  ((Set.finite_singleton (b : UnitAddCircle)).insert (a : UnitAddCircle)).subset
    (frontier_circleArc_subset a b)

/-- An open neighborhood of finitely many real endpoint lifts on the circle. -/
def circleStrips (ts : Finset ℝ) (β : ℝ) : Set UnitAddCircle :=
  ⋃ t ∈ ts, circleArc (t - β) (t + β)

theorem isOpen_circleStrips (ts : Finset ℝ) (β : ℝ) : IsOpen (circleStrips ts β) :=
  isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_circleArc (t - β) (t + β)

theorem coe_mem_circleStrips {ts : Finset ℝ} {t β : ℝ} (ht : t ∈ ts) (hβ : 0 < β) :
    (t : UnitAddCircle) ∈ circleStrips ts β := by
  exact Set.mem_iUnion₂.mpr ⟨t, ht, t, ⟨sub_lt_self _ hβ, lt_add_of_pos_right _ hβ⟩, rfl⟩

/-- A grid point meeting an open endpoint strip contributes to the corresponding
closed grid window. Equalities modulo one supply its integer lift. -/
theorem mem_gridBoundary_of_mem_circleStrips {ts : Finset ℝ} {β : ℝ} {q j : ℕ} (hj : j < q)
    (hs : (((j : ℝ) / q : ℝ) : UnitAddCircle) ∈ circleStrips ts β) :
    j ∈ ts.biUnion (fun t => gridWindow q (t - β) (t + β)) := by
  classical
  obtain ⟨t, ht, y, hy, heq⟩ := Set.mem_iUnion₂.mp hs
  have hzero : ((y - (j : ℝ) / q : ℝ) : UnitAddCircle) = 0 := sub_eq_zero.mpr heq
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hzero
  have hshift : (j : ℝ) / q + k = y := by
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  refine Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, k, ?_⟩⟩
  rw [hshift]
  exact ⟨hy.1.le, hy.2.le⟩

/-- A finite frontier has a finite collection of representatives on the line. -/
theorem exists_frontier_lifts {A : Set UnitAddCircle} (h : (frontier A).Finite) :
    ∃ ts : Finset ℝ, frontier A = (fun x : ℝ => (x : UnitAddCircle)) '' (ts : Set ℝ) := by
  have hall : frontier A ⊆ (fun x : ℝ => (x : UnitAddCircle)) '' (Set.univ : Set ℝ) := by
    intro z _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨x, Set.mem_univ _, rfl⟩
  obtain ⟨s, _, hs, he⟩ := h.exists_subset_finite_image_eq hall
  obtain ⟨ts, hts⟩ := hs.exists_finset_coe
  exact ⟨ts, hts ▸ he.symm⟩

end Erdos361
