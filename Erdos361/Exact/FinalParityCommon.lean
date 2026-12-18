module

public import Erdos361.Certificates.Row6O1.Sound
public import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import Erdos361.UpperBound.Rows.Row6.O1
import all Erdos361.UpperBound.Rows.Row6.O1
import Erdos361.Exact.FinalPair

/-! # The O1 pair row at equality -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem o1_pair_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : P (37 / 84) = 3 / 28) (ha₁ : 1 / 25 ≤ a) (_ha₂ : a ≤ 4 / 49)
    {kd : Kind} (prm : ℕ × ℕ × ℕ) {m : ℕ} {t u : Pt} (hst : (Row.pair m t u).static kd = true)
    (hg : ∀ g ∈ (Row.pair m t u).gates, 0 ≤ g.real a) :
    (Row.pair m t u).Holds P a prm := by
  simp [Row.static] at hst
  simp [Row.gates] at hg
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  have hy := Cert8A.actualPeriod_mul hP (by linarith) hst.1
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ _ hP.toIsProfile hy
  have := pairTrimAt (by positivity)
    (Reciprocal.final_windowPairCap hP hclass hexcess ha₁ hy) hLip _ _ hg.1 hg.2
  simp [costReal, partReal]
  rw [max_comm]
  simp only [div_eq_inv_mul] at this
  linarith

end Erdos361.Row6
