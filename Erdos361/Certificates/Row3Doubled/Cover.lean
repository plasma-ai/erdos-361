module

public import Erdos361.Certificates.Row3Doubled.Sound
import Erdos361.Certificates.Row3Doubled.Census
import Erdos361.Certificates.Row3Doubled.Supports

/-! # The doubled pair of ranges B and C of row 3: the cover

The census bounds every cardinality of every admissible odd order below `251` other than `9`,
`17` and the mixed cases. At orders `9` and `17` the target, normalized at `17`, is one of the
checked targets, and every valid tail and set of occupied labels fits by its widths or by a
listed repair. -/

@[expose] public section

open scoped List

namespace Erdos361.Certificates.Row3Doubled

/-- **The census of the doubled pair.** At an admissible odd order `9 ≤ e < 251` other than `9`
and `17` and a cardinality `m ≤ (e - 1)/2` other than the mixed cases, the first
`r = min(m, (e - 1)/2 - m)` ranks by their repeated floors and the others paired fit `e μ`. -/
theorem census_cap {e m : ℕ} (he₉ : 9 ≤ e) (he : e < 251) (hodd : Odd e) (hdvd : ¬ e ∣ 60060)
    (hsupp : e ∉ supportOrders) (hm : m ≤ (e - 1) / 2) (hmix : (e, m) ∉ mixedCases) :
    widthU 0 + ∑ j ∈ Finset.Icc 1 (min m ((e - 1) / 2 - m)), widthU (reps e j) +
      (m - min m ((e - 1) / 2 - m)) * widthU 2 ≤ e * capU :=
  census_le (List.all_eq_true.mp census_checked e (mem_censusOrders he₉ he hodd hdvd hsupp)) hm
    hmix

/-- **The supports of the doubled pair.** At the targets `(e, b) = (9, 3), (9, 6), (17, 1)`,
every valid tail `T ⊆ {0, …, e - 1}` and every set `E` of occupied labels outside its reflection
fit `e μ` by their widths, or pass a repair. -/
theorem support_cap {e b : ℕ} (heb : (e, b) = (9, 3) ∨ (e, b) = (9, 6) ∨ (e, b) = (17, 1))
    {T E : List ℕ} (hT : T <+ List.range e) (hvalid : tailValid e b T = true)
    (hE : E <+ allowed e b T) :
    widthTotal e b T E ≤ e * capU ∨ ∃ r s, repairOK e b T E r s = true := by
  simp only [Prod.mk.injEq] at heb
  rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact support_le target9_3 hT hvalid hE
  · exact support_le target9_6 hT hvalid hE
  · exact support_le target17_1 hT hvalid hE

end Erdos361.Certificates.Row3Doubled
