module

public import Erdos361.Certificates.BandsScalar.Data018
public import Erdos361.Certificates.BandsScalar.Data019
public import Erdos361.Certificates.BandsScalar.Data020
public import Erdos361.Certificates.BandsScalar.Data024
public import Erdos361.Certificates.BandsScalar.Data028
public import Erdos361.Certificates.BandsScalar.Data052
public import Erdos361.Certificates.BandsScalar.Data076
public import Erdos361.Certificates.BandsScalar.Data100
public import Erdos361.Certificates.BandsScalar.Data124
public import Erdos361.Certificates.BandsScalar.Data148
public import Erdos361.Certificates.BandsScalar.Data172
public import Erdos361.Certificates.BandsScalar.Data196
public import Erdos361.Certificates.BandsScalar.Data220

/-! # Kernel-checked affine chains for bands 18 through 224 -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The checked affine cover data in band-index order. -/
def data : List (ℕ × List Branch) :=
  data018 ++ data019 ++ data020 ++ data024 ++ data028 ++ data052 ++ data076 ++ data100 ++ data124 ++ data148 ++ data172 ++ data196 ++ data220

/-- Every band index from 18 through 224 occurs exactly once. -/
theorem data_indices : data.map Prod.fst = (List.range 207).map (18 + ·) := by decide +kernel

/-- All three scalar records for each band pass the arithmetic checker. -/
theorem data_ok : data.all (fun p => p.2.all (branchOK p.1)) = true := by
  simp only [data, List.all_append, data018_ok, data019_ok, data020_ok, data024_ok, data028_ok, data052_ok, data076_ok, data100_ok, data124_ok, data148_ok, data172_ok, data196_ok, data220_ok, Bool.and_true]

end Erdos361.Certificates.BandsScalar
