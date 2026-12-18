module

public import Erdos361.Certificates.LowBandsResidual.Band6Slots
import Erdos361.Certificates.BandsScalar.StairSound
import Mathlib.Tactic.NormNum

/-! # The initial interval of the band-six cover -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The staircase of either top alternative through the first endpoint. -/
def band6TinyBranch (fixed : Bool) : Branch :=
  ⟨band6TopCap fixed, band6StripCap fixed, NQ.ofFrac 9 7168, NQ.ofFrac 9 7168,
    cond fixed ⟨129633227898559037, 7364354237060620799⟩ ⟨384516139506950551, 22093062711181862399⟩,
    cond fixed ⟨83, 719⟩ ⟨5, 47⟩, []⟩

/-- Both staircase integrals, variations and endpoint bounds pass the kernel checks. -/
theorem band6TinyBranch_checked (fixed : Bool) :
    branchOK 6 (band6TinyBranch fixed) = true ∧ traceOK profile6 (band6TinyBranch fixed) = true := by
  cases fixed <;> decide +kernel

/-- The initial interval closes strictly below the band-six baseline in either top alternative. -/
theorem band6_tiny_rows_lt (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a)
    (ha' : a ≤ 9 / 7168) (hmodel : ScalarRowModel 6 a residualSmall6 residualLarge6
      (real (band6TopCap fixed)) (real (band6StripCap fixed)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i < bandBaseline 6 := by
  have htrim : real (band6TinyBranch fixed).trim = 9 / 7168 := by
    norm_num [band6TinyBranch, real, NQ.ofFrac, NQ.val, NQ.den]
  obtain ⟨hbranch, htrace⟩ := band6TinyBranch_checked fixed
  exact branch_rows_lt (by decide) ha (htrim ▸ ha') hbranch (traceOK_sound profile6_ok htrace) hmodel

end Erdos361.Certificates.LowBandsResidual
