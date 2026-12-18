module

public import Erdos361.Certificates.Row6Mid.Sound
public import Erdos361.UpperBound.General.TriplePurity
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical rows of the signed-phase window certificates -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates

/-- Each checked row follows from the pair cap and the corresponding triple or density branch. -/
theorem signedWindowRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {s B : NQ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha0 : 0 < a) (hcap : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2))
    {g : T7Phase.Group} {c : Row6Mid.Cell}
    (htq : ∀ q, c.tq = some q → NoSaturatedTriple P a (s.val : ℝ) q)
    (hdq : ∀ q, c.dq = some q → ¬ NoSaturatedTriple P a (s.val : ℝ) q)
    (hg : Row6Mid.groupOKAt s B g = true) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {row : Row6Mid.Row} (hok : row.okAt s g c = true) : row.HoldsAt (s.val : ℝ) g c P a := by
  obtain ⟨-, hEK, hE⟩ := Row6Mid.edges_real hg hlo hhi
  have hEa {i : ℕ} (hi : i ≤ g.K) : a ≤ (g.edge i).real a :=
    hEK.symm.le.trans (hE i g.K hi le_rfl)
  have hwin {k : ℕ} {w : ℕ × ℕ} (hw : g.windowOK k w = true) : w.1 ≤ g.K := by
    simp only [T7Phase.Group.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
    omega
  cases row with
  | pair w v =>
    exact Row6Mid.Row.holds_pair ha0 hcap hg hlo hhi hok
  | growth i j h p gg l => exact Row6Mid.Row.holds_growth hP ha0 hg hlo hhi hok
  | reflect i j h p gg l => exact Row6Mid.Row.holds_reflect hP ha0 hg hlo hhi hok
  | pure k w =>
    simp only [Row6Mid.Row.okAt, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hk, -⟩, -⟩, -⟩, -⟩ := hok
    intro h₁ h₂ h₃
    exact pureTriple U S P a _ _ _ hP h420 (Cert8A.actualPeriod_mul hP ha0 hk) h₁ h₂ h₃
  | g31 k j w v tail =>
    simp only [Row6Mid.Row.okAt, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hk, -⟩, hw⟩, hv⟩, -⟩, -⟩, -⟩ := hok
    intro hj ht1 hbud hj2
    simp only [T7Phase.Group.edgeAt] at ht1 hbud hj2 ⊢
    have h3 : ((3 - j : ℕ) : ℝ) = 3 - j := by rcases hj with rfl | rfl <;> norm_num
    rw [h3] at hbud ⊢
    have hta := hEa (hwin hw)
    have hT := ha0.le.trans (hEa (hwin hv))
    have hL := repeatedSlotTriple U S P a _ _ ((g.edge w.1).real a)
      ((g.edge v.1).real a) j hP h420 (Cert8A.actualPeriod_mul hP ha0 hk) hj hta ht1 hT hbud hj2
    have hW : min ((k : ℝ) * a) ((g.edge w.1).real a - a) ≤
        if tail then (g.edge w.1).real a - a else k * a := by
      cases tail
      · simp
      · simp
    have hX := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) j)
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hmono (X X' : ℝ) (h : X ≤ X') : max 0 (X / (j + 1)) / 8 ≤ max 0 X' / (8 * (j + 1)) := by
      rw [mul_comm (8 : ℝ), ← div_div, ← max_div_div_right hj1.le, zero_div]
      exact div_le_div_of_nonneg_right (max_le_max le_rfl
        (div_le_div_of_nonneg_right h hj1.le)) (by norm_num)
    refine le_trans (le_of_eq (by ring)) (hL.trans (add_le_add le_rfl (hmono _ _ ?_)))
    linarith
  | triple u v w =>
    intro q hq h₁ h₂ h₃ hs
    exact htq q hq _ _ _ h₁ h₂ h₃ hs
  | dens i i' =>
    intro q hq h₁ h₂ h₃ h₄
    exact dens_of_saturatedTriple hP h420 ha0 (hdq q hq) h₄ h₁ h₂ h₃

end Erdos361
