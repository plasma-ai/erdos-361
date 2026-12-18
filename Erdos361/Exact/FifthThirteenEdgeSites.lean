module

public import Erdos361.Exact.FifthThirteenEdgeLabels

/-!
# Occupancy of the strict progressions modulo thirteen

The first short segment above any active label threshold already
contains twelve chosen terms when the progression has few holes.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The strict sites of label j through the integer endpoint M. -/
def fifthThirteenSites (v M j : ℕ) : Finset ℕ :=
  (Finset.Ioc (j * v) M).filter (fun y => y ≡ j * v [MOD 13])

theorem fifth_thirteen_sites_zero (v M : ℕ) :
    fifthThirteenSites v M 0 = multiplesInInterval M 13 := by
  ext x
  simp only [fifthThirteenSites, Nat.zero_mul, Finset.mem_filter, Finset.mem_Ioc,
    Nat.modEq_zero_iff_dvd, multiplesInInterval, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx, hxM⟩, hd⟩
    exact ⟨x / 13, ⟨by omega, by omega⟩, Nat.mul_div_cancel' hd⟩
  · rintro ⟨i, ⟨hi, hiM⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, dvd_mul_right _ _⟩

/-- Twelve representatives can be taken within g / 100000 of the threshold. -/
theorem fifth_thirteen_near {A : Finset ℕ} {v M j g : ℕ}
    (hmargin : j * v + g ≤ M)
    (hh : 1000000000 * ((fifthThirteenSites v M j \ A).card + 100) ≤ g) :
    12 ≤ ((fifthThirteenClass A v j).filter (· ≤ j * v + g / 100000)).card := by
  let T := ((fifthThirteenClass A v j).filter (· ≤ j * v + g / 100000))
  let H := fifthThirteenSites v M j \ A
  let f (i : ℕ) := j * v + 13 * i
  have hinj : Function.Injective f := by
    intro i k he
    unfold f at he
    omega
  have hsub : (Finset.Icc 1 (g / 1300000)).image f ⊆ T ∪ H := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hmod : f i ≡ j * v [MOD 13] := by
      unfold f Nat.ModEq
      omega
    by_cases ha : f i ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ha, hmod⟩, by unfold f; omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by unfold f; omega), hmod⟩, ha⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc] at hcard
  change 1000000000 * (H.card + 100) ≤ g at hh
  change 12 ≤ T.card
  omega

/-- In particular the class has enough terms for every partition of twelve. -/
theorem fifth_thirteen_occupied {A : Finset ℕ} {v M j g : ℕ}
    (hmargin : j * v + g ≤ M)
    (hh : 1000000000 * ((fifthThirteenSites v M j \ A).card + 100) ≤ g) :
    12 ≤ (fifthThirteenClass A v j).card :=
  (fifth_thirteen_near hmargin hh).trans (Finset.card_filter_le _ _)

end Erdos361.Reciprocal
