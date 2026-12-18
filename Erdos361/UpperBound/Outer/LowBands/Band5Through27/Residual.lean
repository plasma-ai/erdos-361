module

public import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Finite
public import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Glue
public import Erdos361.UpperBound.Outer.LowBands.Band5DonorFloors
import Erdos361.UpperBound.Outer.LowBands.Band5DonorClosure
import Erdos361.UpperBound.Outer.LowBands.Band5Residual
import Erdos361.UpperBound.Outer.LowBands.Band9Residual

/-! # The large top quotient with sparse fibers through order 27 -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

/-- The intermediate bounds use the fixed or diverging top caps and the physical donor floors. -/
def Band5MiddleThrough27 : Prop :=
  ∀ (fixed : Bool) (D : ℕ) (a : ℝ) (mass : ℕ → ℝ),
    1 / 672 < a → a ≤ 2 / 21 →
    (∀ i, 0 ≤ mass i) →
    ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
      (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass →
    ScalarTerminalMixedRows 5 420 28 D a mass → ScalarMixedRows 5 420 28 a mass →
    (∀ c ∈ band5DonorFloors, real c.cell.lo < a → a ≤ real c.cell.hi →
      mass (c.cell.rows - 1) ≤ real c.floor) →
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ bandBaseline 5

/-- The finite row certificates and physical donor theorem give the large-top comparison. -/
theorem band5_residual_through27_of_middle (hmiddle : Band5MiddleThrough27) :
    Band5ResidualThrough27 := by
  intro U S P a hP hn hx htop hfib
  by_contra! hbig
  apply hbig.not_ge
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  rw [← hjoin] at htop hfib
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 28, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin 5 * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  have hdonors := band5_eventually_below_donorFloors hP hn hx hbig
  refine band5_residual_le_of_eventually_prefix hP (D₀ := 0) fun D hD _ => ?_
  filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn, hx, htop, hfibs, hdonors]
    with n hmiss hn0 hdiv hx0 ⟨d, hd, hdx, hdn, hsup⟩ hfibn hdon
  set x := leastPositive (S n)
  have hxS : x ∈ S n := leastPositive_mem hx0
  have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy0, hy⟩
  have hsparse := sparsePhases_of_fibers (n := n) (E := ⌊bandJoin 5 * n⌋₊) (J := 28) hx0 hxS
    fun q hq hq28 => hfibn q (Finset.mem_range.mpr hq28) hq
  have hcert (fixed : Bool) (hcase : if fixed then d < D else D ≤ d) :=
    semigroupPrefixCard_le_band5Through27_of_middleRows fixed hn0 hx0 hxS hmin hmiss
      hD hdiv hsparse hd hdx hsup hdn hcase fun hlow hhigh hnonneg hrows hterminal hmixed =>
        hmiddle fixed D _ _ hlow hhigh hnonneg hrows hterminal hmixed
          (fun c hc hlo hhi => (hdon c hc hlo hhi D).le)
  rcases lt_or_ge d D with hdD | hdD
  · exact hcert true hdD
  · exact hcert false hdD

end Erdos361
