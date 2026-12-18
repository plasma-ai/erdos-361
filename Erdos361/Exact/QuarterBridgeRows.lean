module

public import Erdos361.Exact.QuarterBridgeTight
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Two rows of windows for small positive minima

The first shell excludes small remainders. At the transition
the second shell forces equality in every reversed pair and
a flat interval above the last complete window.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

set_option maxHeartbeats 800000 in
theorem quarter_bridge_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {K : ℕ} (hP : StandingProfile U S P a)
    (hev : ∀ᶠ n in U, 2 ∣ n) (ha : 0 < a) (hpair : QuarterBridgePair P a)
    (hk : 4 ≤ K) (hk' : K ≤ 6) (hs : K * a < s) (hs' : s ≤ K * a + a)
    (hhi : s < 4 / 9) (hm : P s = s / 4) (hroom : K * a - a ≤ 3 * s - 1)
    (hbound : K * a + 3 * a < 2 - 3 * s) : False := by
  have h₄ := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K by exact_mod_cast hk) ha.le
  have h₆ := mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ 6 by exact_mod_cast hk') ha.le
  have hb : 2 * s + a ≤ 1 := by linarith
  let t := (1 + 2 * (K : ℝ) * a - a) / 2 - s
  have ht : t = (1 + 2 * (K : ℝ) * a - a) / 2 - s := rfl
  have hrev := quarter_bridge_reverse (K := K) (s := s) (t := t) hP ha hpair
    (by linarith) hs' (by linarith) (by linarith) (by linarith)
  have hst := hrev.1
  have hsh := reflectedShell_minimum (t := t) (s := s) hP ha 2 (by linarith) (by linarith)
  push_cast at hsh
  rcases lt_or_ge (K * a + 2 * a) (1 - s) with hsmall | hlarge
  · have he : s = K * a + a := by rcases le_max_iff.mp hsh with h | h <;> linarith
    have hsucc : ((K + 1 : ℕ) : ℝ) * a = s := by push_cast; linarith
    exact quarter_bridge_tight (K := K + 1) (s := s) (t := s) hP hev ha hpair
      (by omega) (by linarith) (by linarith) (by linarith) (by linarith) hb (by linarith)
      (by rw [hsucc]) (by linarith) (Or.inr ⟨by linarith, hsucc.symm⟩)
  let T := (1 + 2 * (K : ℝ) * a - 3 * a) / 4
  have hT : T = (1 + 2 * (K : ℝ) * a - 3 * a) / 4 := rfl
  have hpred : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hTcap := (quarter_bridge_reverse (K := K - 1) (s := T) (t := T) hP ha hpair
    (by rw [hpred]; linarith) (by rw [hpred]; linarith)
    (by rw [hpred]; linarith) (by rw [hpred]; linarith) (by rw [hpred]; linarith)).1
  rw [hpred] at hTcap
  have hTs := reflectedShell_minimum (t := T) (s := s) hP ha 2 (by linarith) (by linarith)
  push_cast at hTs
  have htrans : K * a + 2 * a = 1 - s := by
    rcases le_max_iff.mp hTs with h | h <;> linarith
  have htight : K * a / 2 ≤ P s + P t := by
    rcases le_max_iff.mp hsh with h | h <;> linarith
  have hr := T3.profile_sub_le_of_reflect (j := 2) (α := K * a) (β := s)
    hP (by linarith) hs.le (by push_cast; linarith)
  have hflat : P t = P (K * a) := by
    have hmono := profile_monotone hP.toIsProfile (show K * a ≤ t by linarith)
    linarith
  have hk₅ : K ≤ 5 := by
    by_contra! h
    have hK : K = 6 := by omega
    rw [hK] at hroom htrans
    push_cast at hroom htrans
    linarith
  exact quarter_bridge_tight (K := K) (s := s) (t := t) hP hev ha hpair hk
    (by linarith) hs' (by linarith) (by linarith) hb (by linarith) hflat htight
    (Or.inl (by
      have h := mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ 5 by exact_mod_cast hk₅) ha.le
      linarith))

end Erdos361.Reciprocal
