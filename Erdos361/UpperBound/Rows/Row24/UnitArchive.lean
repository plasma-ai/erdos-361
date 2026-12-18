module

public import Erdos361.Certificates.Row24Signed.Unit.Slabs
public import Erdos361.UpperBound.Rows.Row24.UnitSigned
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the unit-donor cells

The half-dense donor makes the three consecutive windows unsaturated, so
excess gives the donor floor required by the cells. Every trapezoid has
certificates for all twelve possible Lev thresholds.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Membership in a certified trapezoid for the `(1,1)` donor. -/
def UnitArchiveCovers (a s : ℝ) : Prop :=
  ∃ c ∈ unitArchive, (c.cell.sLo : ℝ) ≤ s ∧ s ≤ (c.cell.sHi : ℝ) ∧
    (c.cell.aLoConst : ℝ) + c.cell.aLoSlope * s ≤ a ∧
    a ≤ (c.cell.aHiConst : ℝ) + c.cell.aHiSlope * s

/-- The cells prove the ramp for their entire unit-donor region. -/
theorem profile_le_on_unit_archive (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 2 * P (s - 3 * a))
    (hcover : UnitArchiveCovers a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨c, -, hsLo, hsHi, haLo, haHi⟩ := hcover
  have hwidth := D.span
  simp only [hd, hk, Nat.cast_one, one_mul] at hwidth
  have hab : a < D.b := by linarith
  have hb := D.b_le
  let v : Fin 3 → ℝ := ![s, s - a, s - 2 * a]
  have hsum : ∑ i, v i = 3 * s - 3 * a := by
    simp [Fin.sum_univ_three, v]
    ring
  have hthree := densePrefix_word_le hP h420 (by linarith) hab
    (by rw [← D.mass_eq]; exact hw) (m := 3) v
    (fun i => by fin_cases i <;> simp [v] <;> linarith)
    (by rw [hsum]; linarith) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    (by simp [v]; linarith) (by simp [v]; linarith) (by simp [v]; linarith)
  have hmass : P s - P (s - 3 * a) ≤ a := by
    simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, windowMass] at hthree
    rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at hthree
    linarith
  by_contra! hex
  exact hex.not_ge (profile_le_of_unit_strip hP h420 D hd hk ha (by linarith) hp (by linarith) hw
    c.cell c.caseAt c.checked hsLo hsHi haLo haHi)

/-- The X7 region R is covered by the cells of the unit donor. -/
theorem profile_le_on_unit_R (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 2 * P (s - 3 * a))
    (hR : ∃ slab ∈ unitRSlabs, slab.region.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨slab, hslab, hm⟩ := hR
  have hcover := Slab.cover (List.all_eq_true.mp unitRSlabs_ok slab hslab) hm
  exact profile_le_on_unit_archive hP h420 ha hs D hd hk hp hw hcover

end Erdos361.Row24
