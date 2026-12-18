module

public import Erdos361.Exact.FinalNumericUnitData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Equality in the signed unit archive

Only entry 1388 can attain the ramp. On its equality face the span
strictly exceeds the mass, and the first monotonicity row has positive weight.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

private theorem unit_tie_ok :
    numericStrict ((strip115.withThreshold 9).constraints ++
      [(Form.const 0).sub (ramp.sub entry1388.cost)]) (span.sub mass)
      (45 / 77, [(4, 103 / 231), (25, 590 / 231)]) = true := by
  decide +kernel

theorem final_numeric_unit {c : CheckedStrip} {h : ℕ} {d : Certificate} {x : Point}
    (hc : c ∈ unitArchive) (h₀ : 1 ≤ h) (h₁ : h ≤ 12) (he : c.caseAt h = .rows d)
    (hx : NumericRegion x) (hcs : ∀ g ∈ (c.cell.withThreshold h).constraints, 0 ≤ g.val x)
    (ht : d.cost.val x = ramp.val x) : d = entry1388 ∧ x.p < x.w := by
  rcases unitStrip_check hc with rfl | ⟨v, hv⟩
  · have hh : h = 9 := by
      interval_cases h <;> first | rfl | contradiction
    subst h
    change Evidence.rows entry1388 = Evidence.rows d at he
    have hd : d = entry1388 := (Evidence.rows.inj he).symm
    subst d
    refine ⟨rfl, ?_⟩
    have hcs' : ∀ g ∈ (strip115.withThreshold 9).constraints ++
        [(Form.const 0).sub (ramp.sub entry1388.cost)], 0 ≤ g.val x := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hcs g hg
      · rw [List.mem_singleton.mp hg]
        simp only [Form.val_sub, Form.val_const, ht, sub_self, Rat.cast_zero, le_refl]
    simpa only [Form.val_sub, val_span, val_mass, sub_pos] using
      numericStrict_sound hx hcs' unit_tie_ok
  · have hm : h ∈ List.range' 1 12 := by
      exact List.mem_range'.mpr ⟨h - 1, by omega, by omega⟩
    unfold unitStripOK at hv
    have hok := List.all_eq_true.mp hv h hm
    have hw := c.checked h h₀ h₁
    rw [he] at hok hw
    simp only [Evidence.ok, Certificate.ok, Certificate.okWith, Bool.and_eq_true] at hw
    have hg := numeric_sound hx hcs hw.2 hok
    rw [Form.val_sub, ht, sub_self] at hg
    exact (lt_irrefl 0 hg).elim

theorem positive_unit_row : ∃ wr ∈ entry1388.rows, 0 < wr.weight ∧
    wr.row = .mono ⟨2, 0, 0, 0, 0⟩ ⟨2, 0, -2, 2, 0⟩ := by
  refine ⟨⟨.mono ⟨2, 0, 0, 0, 0⟩ ⟨2, 0, -2, 2, 0⟩, 81 / 590, [[(5, 2)]]⟩,
    List.mem_cons_self, ?_, rfl⟩
  norm_num

end Erdos361.Certificates.Row24Signed
