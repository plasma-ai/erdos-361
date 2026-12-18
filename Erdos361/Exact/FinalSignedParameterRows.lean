module

public import Erdos361.Exact.FinalPackingExceptional
public import Erdos361.Exact.FinalSignedTight
public import Erdos361.Certificates.Row24Signed.ParameterFour.Strip061
public import Erdos361.Certificates.Row24Signed.ParameterFour.Strip080
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The positive rows at the two parameter-four ties -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

private def PositiveRow (d : Certificate) (r : Row) : Prop :=
  ∃ wr ∈ d.rows, 0 < wr.weight ∧ wr.row = r

private theorem positive_at {d : Certificate} {r : Row} (i : ℕ)
    (hi : i < d.rows.length) (hw : 0 < d.rows[i].weight) (hr : d.rows[i].row = r) :
    PositiveRow d r :=
  ⟨_, List.getElem_mem hi, hw, hr⟩

private theorem parameter_rows {d : Certificate}
    (hd : d = parameterFourCert519 ∨ d = parameterFourCert694) :
    ∃ v : Form, PositiveRow d (.mono ⟨-19 / 6, 1, 0, 0, 0⟩ v) ∧
      PositiveRow d (.mono v ⟨1, 0, 0, 1, 0⟩) ∧
      PositiveRow d (.mono ⟨1, -2, 0, 0, 1⟩ ⟨-13 / 6, 1, 0, 0, 0⟩) ∧
      PositiveRow d (.growth 3 .none) := by
  rcases hd with rfl | rfl
  · refine ⟨⟨4 / 3, 0, 0, 0, 0⟩, ?_, ?_, ?_, ?_⟩
    · exact positive_at 0 (by decide +kernel) (by decide +kernel) rfl
    · exact positive_at 1 (by decide +kernel) (by decide +kernel) rfl
    · exact positive_at 4 (by decide +kernel) (by decide +kernel) rfl
    · exact positive_at 16 (by decide +kernel) (by decide +kernel) rfl
  · refine ⟨⟨-37 / 12, 1, 0, 0, 0⟩, ?_, ?_, ?_, ?_⟩
    · exact positive_at 0 (by decide +kernel) (by decide +kernel) rfl
    · exact positive_at 1 (by decide +kernel) (by decide +kernel) rfl
    · exact positive_at 2 (by decide +kernel) (by decide +kernel) rfl
    · exact positive_at 15 (by decide +kernel) (by decide +kernel) rfl

private theorem mono_tight {P : ℝ → ℝ} {x : Point} {d : Certificate} (ht : d.Tight x P)
    {u v : Form} (h : PositiveRow d (.mono u v)) : P (u.val x) = P (v.val x) := by
  obtain ⟨wr, hm, hw, hr⟩ := h
  have he := ht.2 wr hm hw
  rw [hr] at he
  apply sub_eq_zero.mp
  simpa [Row.terms, termsValue, Row.cost, sub_eq_add_neg] using he

/-- At either tie, the first two monotonicity rows recover all the mass,
a third gives a gap, and the growth row gives equality for the triple sum. -/
theorem final_parameter_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : PackingPrefix U S P a (s - 3 * a)) {d : Certificate}
    (hd : d = parameterFourCert519 ∨ d = parameterFourCert694)
    (ht : d.Tight ⟨a, s, P (s - 3 * a), D.b - a⟩ P) :
    P (a + (s - 25 * a / 6)) = P (s - 3 * a) ∧
      P (2 * a + (1 - 2 * s - a)) = P (2 * a + (s - 25 * a / 6)) ∧
      P (3 * D.b) - P (3 * a) = 6 * P (s - 3 * a) := by
  obtain ⟨v, h₁, h₂, h₃, wr, hm, hw, hr⟩ := parameter_rows hd
  have hmass := (mono_tight ht h₁).trans (mono_tight ht h₂)
  have hgap := mono_tight ht h₃
  have htriple := ht.2 wr hm hw
  rw [hr] at htriple
  norm_num [Form.val] at hmass hgap
  norm_num [Row.terms, growthEnds, termsValue, Row.cost] at htriple
  refine ⟨?_, ?_, by linarith only [htriple]⟩
  · rw [D.mass_eq]
    convert hmass using 2
    ring
  · convert hgap using 2 <;> ring

end Erdos361.Reciprocal
