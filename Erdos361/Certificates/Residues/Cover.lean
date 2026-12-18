module

public import Erdos361.Certificates.Residues.Sound
import Erdos361.Certificates.Residues.Order4
import Erdos361.Certificates.Residues.Order5
import Erdos361.Certificates.Residues.Order7
import Erdos361.Certificates.Residues.Order8
import Erdos361.Certificates.Residues.Order9
import Erdos361.Certificates.Residues.Order10
import Erdos361.Certificates.Residues.Order11
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Coverage of the closed short-prefix strips in row 10 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The quotient, normalized target and strip combinations left by the conductor gates. -/
def Allowed (d b strip : ℕ) : Prop :=
  (d = 4 ∧ b = 2 ∨ d = 5 ∧ b = 1 ∨ d = 7 ∧ b = 1 ∨ d = 8 ∧ b = 2 ∨ d = 8 ∧ b = 4 ∨
    d = 9 ∧ b = 3 ∨ d = 10 ∧ b = 2 ∨ d = 11 ∧ b = 1) ∧
  strip ≤ 2 ∧ (9 ≤ d → 1 ≤ strip) ∧ (10 ≤ d → 2 ≤ strip)

private theorem hasStrip {d b strip : ℕ} (h : Allowed d b strip) :
    ∃ cs, stripOK d b strip cs = true := by
  obtain ⟨hdb, hs, h9, h10⟩ := h
  rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases strip
    · exact ⟨order4Target2Strip0, order4Target2Strip0_ok⟩
    · exact ⟨order4Target2Strip1, order4Target2Strip1_ok⟩
    · exact ⟨order4Target2Strip2, order4Target2Strip2_ok⟩
  · interval_cases strip
    · exact ⟨order5Target1Strip0, order5Target1Strip0_ok⟩
    · exact ⟨order5Target1Strip1, order5Target1Strip1_ok⟩
    · exact ⟨order5Target1Strip2, order5Target1Strip2_ok⟩
  · interval_cases strip
    · exact ⟨order7Target1Strip0, order7Target1Strip0_ok⟩
    · exact ⟨order7Target1Strip1, order7Target1Strip1_ok⟩
    · exact ⟨order7Target1Strip2, order7Target1Strip2_ok⟩
  · interval_cases strip
    · exact ⟨order8Target2Strip0, order8Target2Strip0_ok⟩
    · exact ⟨order8Target2Strip1, order8Target2Strip1_ok⟩
    · exact ⟨order8Target2Strip2, order8Target2Strip2_ok⟩
  · interval_cases strip
    · exact ⟨order8Target4Strip0, order8Target4Strip0_ok⟩
    · exact ⟨order8Target4Strip1, order8Target4Strip1_ok⟩
    · exact ⟨order8Target4Strip2, order8Target4Strip2_ok⟩
  · have hmin := h9 (by decide)
    interval_cases strip
    · exact ⟨order9Target3Strip1, order9Target3Strip1_ok⟩
    · exact ⟨order9Target3Strip2, order9Target3Strip2_ok⟩
  · have heq : strip = 2 := le_antisymm hs (h10 (by decide))
    subst strip
    exact ⟨order10Target2Strip2, order10Target2Strip2_ok⟩
  · have heq : strip = 2 := le_antisymm hs (h10 (by decide))
    subst strip
    exact ⟨order11Target1Strip2, order11Target1Strip2_ok⟩

/-- On a short-prefix strip, the word and zero-class loss inequalities bound the
total available width by `d` times the row 10 ramp. -/
theorem cap {d b strip : ℕ} {E : Finset ℕ} {c w : ℝ} {z : ℕ → ℝ}
    (hallowed : Allowed d b strip)
    (hlo : (endpoints strip).1.1.val ≤ c) (hhi : c ≤ (endpoints strip).2.1.val)
    (hE : ∀ r ∈ E, 0 < r ∧ r < d ∧ r ≠ b)
    (hp : ∀ r ∈ E, ∀ s ∈ E, (r + s) % d ≠ b)
    (hw : 0 ≤ w ∧ w ≤ c) (hz : ∀ r ∈ E, 0 ≤ z r ∧ z r ≤ c)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b → 2 ≤ word.length →
      1 - ceiling d strip c ≤ (word.map z).sum ∧ 1 ≤ (word.map z).sum + 2 * w) :
    ((E.card : ℝ) + 1) * c - w - (∑ r ∈ E, z r) ≤ (d : ℝ) * ramp c := by
  have hd : 0 < d := by
    rcases hallowed.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h0 : 0 ∉ E := fun h0 => Nat.lt_irrefl 0 (hE 0 h0).1
  have hw' := widthsHold_of_minima hw hz h0 hword
  obtain ⟨cs, hcs⟩ := hasStrip hallowed
  have hcap := stripOK_sound hcs hd hallowed.2.1 hlo hhi hE hp hw'
  rw [Finset.sum_insert h0, ite_eq_left rfl] at hcap
  have hcut : (∑ r ∈ E, if r = 0 then c - w else c - z r) = (∑ r ∈ E, (c - z r)) := by
    exact Finset.sum_congr rfl (fun r hr => ite_eq_right (fun hr' : r = 0 => h0 (hr' ▸ hr)))
  rw [hcut, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hcap
  linarith

end Erdos361.Certificates.Residues
