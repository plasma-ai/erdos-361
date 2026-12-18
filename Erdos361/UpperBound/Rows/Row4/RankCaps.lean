module

public import Erdos361.UpperBound.Rows.Row4.CapAssembly
public import Erdos361.Certificates.Row4Ranks.Classes
import Erdos361.Certificates.Row4Ranks.BoundedTable
import Erdos361.Certificates.Row4Ranks.LargeCover
import Mathlib.Tactic.NormNum

/-! # The rank caps for every Row 4 tail class -/

@[expose] public section

open Filter

namespace Erdos361.Row4

open Shared Certificates Certificates.Row4Ranks

private theorem classBounds {lo C : NQ} (hm : (lo, C) ∈ rankClasses) :
    (lo.val : ℝ) ≤ 23 / 60 ∧ (C.val : ℝ) < 1 - 23 / 60 ∧
      (lo.val : ℝ) ≤ (1 - (C.val : ℝ)) / 2 ∧ (1 - (C.val : ℝ)) / 2 ≤ 23 / 60 := by
  simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals norm_num [NQ.val, NQ.den]

/-- The finite rank tests and the class-specific integral bound cover all possible orders. -/
theorem rankCapAt_of_mem {lo C : NQ} (hm : (lo, C) ∈ rankClasses) : RankCapAt C.val lo.val := by
  intro U S P a e b T θ hP h4620 ha he hodd hb₀ hT₀ hT hθ hb htail
  obtain ⟨hlo, hCs, hbase, hcutoff⟩ := classBounds hm
  have hC : (0 : ℝ) ≤ C.val := by exact_mod_cast C.val_nonneg
  have hTail (c : ZMod e) (hc : c ∈ T) : LabelTail U S e c C.val := by
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn z hz hz'
    exact hn z (by simpa only [hz] using hc) hz'.le
  have hmiss : ¬ e ∣ 4620 := by
    intro hd
    obtain ⟨n, hn, hnc⟩ := (hb.and h4620).exists
    exact hb₀ (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hnc)))
  by_cases he₁ : e ≤ 999
  · have hmOrder : e ∈ boundedIndices.map Row6PairCap.Index.e :=
      boundedIndices_orders ▸ mem_indexRange he he₁ hodd hmiss
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmOrder
    have hCells := List.all_eq_true.mp boundedIndices_ok i hi
    obtain ⟨hQ, hrep, hpair, hnum⟩ :=
      indexOK_sound (List.all_eq_true.mp hCells (lo, C) hm) (by omega : 0 < i.e)
    exact profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num)
      ha hlo hC hCs hb h4620 T hT₀ hT hTail i.arity hQ hrep hpair hnum
  · have he₀ : 1001 ≤ e := by obtain ⟨k, hk⟩ := hodd; omega
    exact profile_le_of_halfSupport_largeRankCap_of_dvd (D := 1155) (E₀ := 1001) (M := 1001)
      (K := 40) hP (by norm_num) (by norm_num) ha hbase hcutoff hC hCs (by norm_num) he₀ le_rfl
      hodd hb (h4620.mono fun _ hn => (by norm_num : 1155 ∣ 4620).trans hn) (by norm_num)
      T hT₀ hT hTail (fun z hz => largeEnvelope hm hz.1 hz.2)

/-- The tail at height 21/50 bounds the cutoff at the tiny scales. -/
theorem tinyRankCap : RankCapAt (21 / 50) 0 := by
  simpa [NQ.val, NQ.den] using rankCapAt_of_mem tiny_mem_rankClasses

/-- Each of the eight small-scale window cells has its rank cap. -/
theorem rankCaps : RankCaps := by
  intro j hj
  exact rankCapAt_of_mem (capCell_mem_rankClasses hj)

end Erdos361.Row4
