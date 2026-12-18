module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

public section

namespace Erdos361

/-- With all other coordinates fixed, vertex and edge requirements form a
rectangle whenever no edge joins the two varying coordinates. -/
theorem exists_pattern_slice_predicates {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (E : Finset (ι × ι)) (U : (l : ι) → A l → Prop)
    (R : (e : ι × ι) → A e.1 → A e.2 → Prop) (v : (l : ι) → A l) (i j : ι)
    (hsep : ∀ e ∈ E, ¬ ((e.1 = i ∨ e.2 = i) ∧ (e.1 = j ∨ e.2 = j))) :
    ∃ X : A i → Prop, ∃ Y : A j → Prop, ∀ a b,
      (let w := Function.update (Function.update v i a) j b
       (∀ l, U l (w l)) ∧ ∀ e ∈ E, R e (w e.1) (w e.2)) ↔ X a ∧ Y b := by
  let touches (e : ι × ι) := e.1 = j ∨ e.2 = j
  refine ⟨fun a => (∀ l, l ≠ j → U l (Function.update v i a l)) ∧
      ∀ e ∈ E, ¬ touches e → R e (Function.update v i a e.1) (Function.update v i a e.2),
    fun b => U j b ∧ ∀ e ∈ E, touches e →
      R e (Function.update v j b e.1) (Function.update v j b e.2), ?_⟩
  intro a b
  have away {l : ι} (hl : l ≠ i) :
      Function.update (Function.update v i a) j b l = Function.update v j b l := by
    by_cases hj : l = j
    · subst l
      simp
    · simp only [Function.update_of_ne hj, Function.update_of_ne hl]
  constructor
  · rintro ⟨hU, hR⟩
    refine ⟨⟨fun l hl => ?_, fun e he h => ?_⟩, ⟨?_, fun e he h => ?_⟩⟩
    · simpa only [Function.update_of_ne hl] using hU l
    · simpa only [Function.update_of_ne (fun hl => h (Or.inl hl)),
        Function.update_of_ne (fun hl => h (Or.inr hl))] using hR e he
    · simpa only [Function.update_self] using hU j
    · have hnot := fun hi => hsep e he ⟨hi, h⟩
      simpa only [away (fun hi => hnot (Or.inl hi)), away (fun hi => hnot (Or.inr hi))]
        using hR e he
  · rintro ⟨⟨hU, hR⟩, hj, hRj⟩
    constructor
    · intro l
      by_cases hl : l = j
      · subst l
        simpa only [Function.update_self] using hj
      · simpa only [Function.update_of_ne hl] using hU l hl
    · intro e he
      by_cases h : touches e
      · have hnot := fun hi => hsep e he ⟨hi, h⟩
        simpa only [away (fun hi => hnot (Or.inl hi)), away (fun hi => hnot (Or.inr hi))]
          using hRj e he h
      · simpa only [Function.update_of_ne (fun hl => h (Or.inl hl)),
          Function.update_of_ne (fun hl => h (Or.inr hl))] using hR e he h

end Erdos361
