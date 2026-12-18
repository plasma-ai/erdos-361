module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row22.StepThreePacking
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Step-three donors in a nonzero residue above three eighths

Use the ends of the reflected threefold donor interval, divided by
three, to cut the second window into three parts. In the central
part all residues are excluded. In each other part at most one
residue survives.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row22

/-- The allowed parts of the second window have combined length
`a + w / 3 - 4 * p`, too small for equality in the unsaturated case. -/
theorem eighth_ramp_step {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s) {p w : ℝ} {ρ : ZMod 3}
    (hρ : ρ ≠ 0) (hal : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a)
    (hu : 2 * windowMass P a s + windowMass P a (s - a) ≤ a)
    (hp : p = P (s - 2 * a)) (hpl : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ p)
    (hl : 3 * p ≤ w) (hh : w ≤ 6 * p) (hw : w ≤ s - 3 * a)
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ lo hi : ℝ,
      (h : ℝ) * a + 2 * w - 6 * p < lo → hi < (h : ℝ) * a + ((h : ℝ) - 2) * w + 6 * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = h * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    False := by
  let t := s - 2 * a
  let T := s - a
  let x := (1 - 3 * a - w - 6 * p) / 3
  let y := (1 - 3 * a - 2 * w + 6 * p) / 3
  have ht : 0 ≤ t := by unfold t; linarith only [D.ha, hl, hh, hw]
  have htx : t ≤ x := by unfold t x; linarith only [D.hu, hal, hl, hw]
  have hxy : x ≤ y := by unfold x y; linarith only [hl, hh]
  have hyT : y ≤ T := by unfold y T; linarith only [D.hl, hl]
  have htT := htx.trans (hxy.trans hyT)
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![t, t, x, y, t, x, y]
  let R : Fin 7 → ℝ := ![T, x, y, T, x, y, T]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) := ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh := stepThree_shell_le hρ D.hP.toIsProfile ht htT c L R excluded chains
    (by
      intro i
      fin_cases i <;> simp [L] <;> first | exact ht | exact ht.trans htx | exact ht.trans (htx.trans hxy))
    (by
      intro i
      fin_cases i <;> simp [L, R] <;> first | exact htT | exact htx | exact hxy | exact hyT)
    (by intro r; fin_cases r <;> simp [StepThreeChain, c, L, R, chains])
    (by
      intro i hi δ hδ
      fin_cases i
      · simpa [c, L, R] using
          stepThree_shadow_trim (c := 0) (h := 6) (k := 1) (L := t) (R := T)
            D.hP D.hD D.ha hl (by decide) (by decide)
            (by norm_num [t]; linarith only [D.hl, hpl, hl, hw])
            (by norm_num [T]; linarith only [hal, hpl, hl, hw])
            (hfill 6 (by decide)) δ hδ
      · simp [excluded] at hi
      · simpa [c, L, R] using
          stepThree_shadow_trim (c := 1) (h := 3) (k := 3) (L := x) (R := y)
            D.hP D.hD D.ha hl (by decide) (by decide)
            (by norm_num [x]; linarith only) (by norm_num [y]; linarith only)
            (hfill 3 (by decide)) δ hδ
      · simpa [c, L, R] using
          stepThree_shadow_trim (c := 1) (h := 4) (k := 2) (L := y) (R := T)
            D.hP D.hD D.ha hl (by decide) (by decide)
            (by norm_num [y]; linarith only [D.hl, hpl, hl, hw])
            (by norm_num [T]; linarith only [D.hu, hal, hpl, hw])
            (hfill 4 (by decide)) δ hδ
      · simpa [c, L, R] using
          stepThree_shadow_trim (c := 2) (h := 5) (k := 2) (L := t) (R := x)
            D.hP D.hD D.ha hl (by decide) (by decide)
            (by norm_num [t]; linarith only [D.hl, hpl, hl, hw])
            (by norm_num [x]; linarith only [D.hl, hpl, hl, hw])
            (hfill 5 (by decide)) δ hδ
      · simpa [c, L, R] using
          stepThree_shadow_trim (c := 2) (h := 3) (k := 3) (L := x) (R := y)
            D.hP D.hD D.ha hl (by decide) (by decide)
            (by norm_num [x]; linarith only) (by norm_num [y]; linarith only)
            (hfill 3 (by decide)) δ hδ
      · simp [excluded] at hi)
  simp [Fin.sum_univ_succ, L, R, excluded, t, T, x, y] at hsh
  unfold windowMass at hu
  rw [show s - a - a = s - 2 * a by ring] at hu
  linarith only [D.hl, D.hm, hu, hp, hpl, hl, hw, hsh]

end Erdos361.Reciprocal
