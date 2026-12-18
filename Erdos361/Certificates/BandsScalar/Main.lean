module

public import Erdos361.Certificates.BandsScalar.Cover
public import Erdos361.Certificates.BandsScalar.Data

/-! # The checked scalar band covers -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- Every required band index has a list of checked records. -/
theorem data_has_band {k : ℕ} (hk : 18 ≤ k) (hk' : k ≤ 224) :
    ∃ bs, (k, bs) ∈ data := by
  have hin : k ∈ data.map Prod.fst := by
    rw [data_indices]
    exact List.mem_map.mpr ⟨k - 18, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨⟨j, bs⟩, hbs, hEq⟩ := List.mem_map.mp hin
  change j = k at hEq
  exact ⟨bs, hEq ▸ hbs⟩

/-- Any recorded branch gives the scalar bound once its row trace and model are established. -/
theorem data_branch_rows_lt {k : ℕ} {bs : List Branch} {b : Branch} {P L : ℕ → ℝ}
    {a : ℝ} {mass : ℕ → ℝ} (hdata : (k, bs) ∈ data) (hb : b ∈ bs) (hk : 2 ≤ k)
    (ha : 0 < a) (ha' : a ≤ real b.trim) (htrace : BranchTrace k b P L)
    (hrows : ScalarRowModel k a P L (real b.cap) (real b.strip) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i < bandBaseline k := by
  have hbs : bs.all (branchOK k) = true := List.all_eq_true.mp data_ok _ hdata
  exact branch_rows_lt hk ha ha' (List.all_eq_true.mp hbs _ hb) htrace hrows

end Erdos361.Certificates.BandsScalar
