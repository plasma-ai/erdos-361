module

public import Erdos361.Trimming

@[expose] public section

namespace Erdos361

/-- Indices below `n` whose normalized positions land on an endpoint of the
equal partition into `D` arcs. -/
def gridBoundary (D n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun x => n ∣ D * x

/-- Each boundary index determines a different grid endpoint. -/
theorem card_gridBoundary_le {D n : ℕ} (hD : 0 < D) (hn : 0 < n) :
    (gridBoundary D n).card ≤ D := by
  let slot (x : ℕ) := D * x / n
  have hmaps : Set.MapsTo slot (gridBoundary D n) (Finset.range D) := by
    intro x hx
    have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr <|
      (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left hxlt hD)
  have hinj : ((gridBoundary D n : Finset ℕ) : Set ℕ).InjOn slot := by
    intro x hx y hy heq
    have hxdiv := (Finset.mem_filter.mp hx).2
    have hydiv := (Finset.mem_filter.mp hy).2
    apply Nat.eq_of_mul_eq_mul_left hD
    calc
      D * x = slot x * n := (Nat.div_mul_cancel hxdiv).symm
      _ = slot y * n := congrArg (· * n) heq
      _ = D * y := Nat.div_mul_cancel hydiv
  simpa using Finset.card_le_card_of_injOn slot hmaps hinj

/-- Trimming a maximizer below the cutoff and at every grid endpoint loses
at most the cutoff plus the number of arcs. -/
theorem exists_grid_trimmed_avoiding (a : ℚ) {c : ℚ} (hc : c < 1) {D n : ℕ}
    (hD : 0 < D) (hn : 0 < n) :
    ∃ A ⊆ Finset.Icc (⌊a * n⌋₊ + 1) ⌊c * n⌋₊, Avoids A n ∧
      (∀ x ∈ A, ¬ n ∣ D * x) ∧ maximumSize c n ≤ A.card + ⌊a * n⌋₊ + D := by
  obtain ⟨S, hS, havoid, hsize⟩ := exists_trimmed_avoiding c hn ⌊a * n⌋₊
  have hupper : ⌊c * n⌋₊ < n := by
    apply (Nat.floor_lt' hn.ne').mpr
    simpa using mul_lt_mul_of_pos_right hc (Nat.cast_pos.mpr hn : (0 : ℚ) < n)
  refine ⟨S \ gridBoundary D n, Finset.sdiff_subset.trans hS, ?_, ?_, ?_⟩
  · intro B hB
    exact havoid B (Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hB).trans Finset.sdiff_subset))
  · intro x hx hdvd
    obtain ⟨hxS, hxout⟩ := Finset.mem_sdiff.mp hx
    have hxlt := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hxS)).2 hupper
    exact hxout (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hdvd⟩)
  · have hcard := Finset.card_le_card_sdiff_add_card (s := S) (t := gridBoundary D n)
    have hbound := card_gridBoundary_le hD hn
    omega

end Erdos361
