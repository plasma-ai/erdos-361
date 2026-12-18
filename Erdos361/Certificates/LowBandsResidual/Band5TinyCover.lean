module

public import Erdos361.Certificates.LowBandsResidual.Band5Profile
import Erdos361.Certificates.BandsScalar.StairSound
import Mathlib.Tactic.NormNum

/-! # The initial interval of the band-five cover -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The staircase of either top alternative through `1/672`. -/
def band5TinyBranch (fixed : Bool) : Branch :=
  ⟨band5TopCap fixed, band5StripCap fixed, NQ.ofFrac 1 672, NQ.ofFrac 1 672,
    cond fixed ⟨114541484536357, 4867742959279199⟩ ⟨113204192514577, 4867742959279199⟩,
    cond fixed ⟨31, 207⟩ ⟨11, 79⟩, []⟩

/-- Both staircase integrals, variations and endpoint bounds pass the kernel checks. -/
theorem band5TinyBranch_checked (fixed : Bool) :
    branchOK 5 (band5TinyBranch fixed) = true ∧ traceOK profile5 (band5TinyBranch fixed) = true := by
  cases fixed <;> decide +kernel

/-- The initial interval closes strictly below the band-five baseline in either top alternative. -/
theorem band5_tiny_rows_lt (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a)
    (ha' : a ≤ 1 / 672) (hmodel : ScalarRowModel 5 a residualSmall5 residualLarge5
      (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i < bandBaseline 5 := by
  have htrim : real (band5TinyBranch fixed).trim = 1 / 672 := by
    norm_num [band5TinyBranch, real, NQ.ofFrac, NQ.val, NQ.den]
  obtain ⟨hbranch, htrace⟩ := band5TinyBranch_checked fixed
  exact branch_rows_lt (by decide) ha (htrim ▸ ha') hbranch (traceOK_sound profile5_ok htrace) hmodel

end Erdos361.Certificates.LowBandsResidual
