module

public import Erdos361.UpperBound.Rows.Row24.ParameterFourArchive
public import Erdos361.Exact.FinalNumeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tight parameter-four boxes

For each leaf, strengthen the checked affine upper bound to a strict bound
or pin down the exceptional certificate and five inequalities at equality.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def ParameterStrict (cs : List Form) (e : Evidence) : Prop :=
  ∀ d : Certificate, e = .rows d → ∀ x : Point, NumericRegion x →
    (∀ g ∈ cs, 0 ≤ g.val x) → d.cost.val x = ramp.val x →
    (d = parameterFourCert519 ∨ d = parameterFourCert694) ∧
      2 * (1 - 2 * x.s - x.a) < x.w ∧ 1 - 2 * x.s - x.a < 3 * x.p ∧
      1 - 2 * x.s - x.a < x.s - 25 * x.a / 6 ∧ 10 * x.a < 1 ∧ 1 < 10 * (x.a + x.p)

def ParameterBoxTree.Strict (c : Cell) : ParameterBoxTree → ParameterBox → Prop
  | .leaf e, box => e.okParameterFour c box = true → ParameterStrict (box.constraints c) e
  | .massCut q l r, box =>
    l.Strict c { box with pHi := some q } ∧ r.Strict c { box with pLo := some q }
  | .spanCut q l r, box =>
    l.Strict c { box with wHi := some q } ∧ r.Strict c { box with wLo := some q }

def CheckedParameterFourStrip.Strict (strip : CheckedParameterFourStrip) : Prop :=
  ∀ h : ℕ, 7 ≤ h → h ≤ 12 →
    (strip.casesAt h).Strict (strip.cell.withThreshold h) ParameterBox.unbounded

theorem ParameterBoxTree.cover_strict {c : Cell} {tree : ParameterBoxTree} {box : ParameterBox}
    (hok : tree.ok c box = true) (hst : tree.Strict c box) {p w : ℝ} (hm : box.Mem p w) :
    ∃ leaf : ParameterBox, ∃ e : Evidence, leaf.Mem p w ∧ e.okParameterFour c leaf = true ∧
      ParameterStrict (leaf.constraints c) e := by
  induction tree generalizing box with
  | leaf e => exact ⟨box, e, hm, hok, hst hok⟩
  | massCut q lower upper ihL ihR =>
    simp only [ParameterBoxTree.ok, Bool.and_eq_true] at hok
    rw [ParameterBoxTree.Strict] at hst
    rcases le_total p (q : ℝ) with h | h
    · exact ihL hok.1 hst.1 ⟨hm.1, by simpa using h, hm.2.2⟩
    · exact ihR hok.2 hst.2 ⟨by simpa using h, hm.2⟩
  | spanCut q lower upper ihL ihR =>
    simp only [ParameterBoxTree.ok, Bool.and_eq_true] at hok
    rw [ParameterBoxTree.Strict] at hst
    rcases le_total w (q : ℝ) with h | h
    · exact ihL hok.1 hst.1 ⟨hm.1, hm.2.1, hm.2.2.1, by simpa using h⟩
    · exact ihR hok.2 hst.2 ⟨hm.1, hm.2.1, by simpa using h, hm.2.2.2⟩

variable {c : Cell} {box : ParameterBox} {d : Certificate}

theorem parameter_empty {ws : Witness} :
    (ParameterBoxTree.leaf (.empty ws)).Strict c box := by
  intro _ _ h
  contradiction

theorem parameter_strict (v : NumericWitness)
    (hv : numericOK (box.constraints c) (ramp.sub d.cost) d.bound v = true) :
    (ParameterBoxTree.leaf (.rows d)).Strict c box := by
  intro hok d' hd x hx hcs he
  cases hd
  simp only [Evidence.okParameterFour, Certificate.okWith, Bool.and_eq_true] at hok
  have h := numeric_sound hx hcs hok.2 hv
  rw [Form.val_sub, he, sub_self] at h
  exact (lt_irrefl _ h).elim

/-- At equality add the reverse cost bound before testing the five gaps. -/
def parameterTightOK (cs : List Form) (d : Certificate) (v₁ v₂ v₃ v₄ v₅ : NumericWitness) :
    Bool :=
  let cs' := cs ++ [(Form.const 0).sub (ramp.sub d.cost)]
  numericStrict cs' ⟨2, 4, 0, 1, -2⟩ v₁ && numericStrict cs' ⟨1, 2, 3, 0, -1⟩ v₂ &&
    numericStrict cs' ⟨-19 / 6, 3, 0, 0, -1⟩ v₃ && numericStrict cs' ⟨-10, 0, 0, 0, 1⟩ v₄ &&
    numericStrict cs' ⟨10, 0, 10, 0, -1⟩ v₅

theorem parameter_tight (hd : d = parameterFourCert519 ∨ d = parameterFourCert694)
    (v₁ v₂ v₃ v₄ v₅ : NumericWitness)
    (hv : parameterTightOK (box.constraints c) d v₁ v₂ v₃ v₄ v₅ = true) :
    (ParameterBoxTree.leaf (.rows d)).Strict c box := by
  intro _ d' he x hx hcs hcost
  cases he
  have hcs' : ∀ g ∈ box.constraints c ++ [(Form.const 0).sub (ramp.sub d.cost)],
      0 ≤ g.val x := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hcs g hg
    · obtain rfl := List.mem_singleton.mp hg
      simp [hcost]
  simp only [parameterTightOK, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hv
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩
  · have h := numericStrict_sound hx hcs' h₁
    norm_num [Form.val] at h
    linarith only [h]
  · have h := numericStrict_sound hx hcs' h₂
    norm_num [Form.val] at h
    linarith only [h]
  · have h := numericStrict_sound hx hcs' h₃
    norm_num [Form.val] at h
    linarith only [h]
  · have h := numericStrict_sound hx hcs' h₄
    norm_num [Form.val] at h
    linarith only [h]
  · have h := numericStrict_sound hx hcs' h₅
    norm_num [Form.val] at h
    linarith only [h]

end Erdos361.Certificates.Row24Signed
