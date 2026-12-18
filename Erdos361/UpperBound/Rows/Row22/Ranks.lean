module

public import Erdos361.UpperBound.Rows.Row22.RampRankCap
import Erdos361.Certificates.Row22Ranks.Cover
import Erdos361.UpperBound.General.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The rank input to the order-eleven ramp cap -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared Certificates Certificates.Row22Ranks

private theorem rankClasses_values :
    rankClasses.map (fun p => ((p.2.val : ℝ), (p.1.val : ℝ))) =
      (5 / 12, 0) :: T7.rampCells := by
  norm_num [rankClasses, T7.rampCells, NQ.val, NQ.den]

private theorem rankClass_bounds {lo C : NQ} (hm : (lo, C) ∈ rankClasses) :
    (C.val : ℝ) < 1 - 27 / 70 ∧ (lo.val : ℝ) ≤ (1 - (C.val : ℝ)) / 2 ∧
      (1 - (C.val : ℝ)) / 2 ≤ 91 / 240 := by
  simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals norm_num [NQ.val, NQ.den]

/-- The finite witnesses and large-order integral prove the cap input for every ramp class. -/
theorem rampRankCap : RampRankCap := by
  intro U S P a s C₀ a₀ e b T θ hP hclass hs₁ hs₂ hcell ha hodd he hb₀ hT₀ hT _ hθ hb htail
  have hmem : (C₀, a₀) ∈ rankClasses.map (fun p => ((p.2.val : ℝ), (p.1.val : ℝ))) := by
    rw [rankClasses_values]
    rcases hcell with h | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_self
  obtain ⟨⟨lo, C⟩, hLC, hval⟩ := List.mem_map.mp hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hval
  obtain ⟨hCs, hbase, hcut⟩ := rankClass_bounds hLC
  have hC : (0 : ℝ) ≤ C.val := by exact_mod_cast C.val_nonneg
  have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n :=
    hclass.mono fun _ hn => (by norm_num : 105 ∣ 420).trans hn.1
  have hmiss : ¬ e ∣ 105 := by
    intro hd
    obtain ⟨n, hn, hnc⟩ := (hb.and h105).exists
    exact hb₀ (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hnc)))
  have hTail (c : ZMod e) (hc : c ∈ T) : LabelTail U S e c C.val := by
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn z hz hz'
    exact hn z (by simpa only [hz] using hc) hz'.le
  have hlo := hbase.trans hcut
  have hs₀ : 0 ≤ s := by linarith only [hs₁]
  have hs' : s ≤ 1 := by linarith only [hs₂]
  have hCe : (C.val : ℝ) < 1 - s := by linarith only [hCs, hs₂]
  by_cases h199 : e ≤ 199
  · obtain ⟨i, rfl, hq, hrep, hpair, hnum⟩ := boundedEnvelope hLC hs₁ hs₂ he h199 hodd hmiss
    exact profile_le_of_halfSupport_boundedRankCaps hP hs₀ hs' ha (hlo.trans hs₁) hC hCe
      hb h105 T hT₀ hT hTail i.arity hq hrep hpair hnum
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := hodd; omega
    exact profile_le_of_halfSupport_largeRankCap (E₀ := 201) (M := 399) (K := 40)
      hP hs₀ hs' ha hbase (hcut.trans hs₁) hC hCe (by decide) he201 (by decide) hodd
      hb h105 T hT₀ hT hTail
      (fun z hz => largeEnvelope hLC hs₁ hs₂ hlo (by linarith only [hCs]) hcut hz.1 hz.2)

end Erdos361.Row22
