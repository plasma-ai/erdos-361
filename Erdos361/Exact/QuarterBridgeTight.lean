module

public import Erdos361.Exact.QuarterBridgeReverse
public import Erdos361.Exact.QuarterBridgeHalf
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Ruling out simultaneous equality in the reversed pairs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

set_option maxHeartbeats 600000 in
theorem quarter_bridge_tight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} {K : ℕ} (hP : StandingProfile U S P a)
    (hev : ∀ᶠ n in U, 2 ∣ n) (ha : 0 < a) (hpair : QuarterBridgePair P a)
    (hk : 4 ≤ K) (hs : K * a - a ≤ s) (hs' : s ≤ K * a + a)
    (ht : K * a ≤ t) (ht' : t ≤ K * a + a) (hb : 2 * s + a ≤ 1)
    (hbud : 2 * (s + t - K * a + a) ≤ 1 + a)
    (hflat : P t = P (K * a)) (hm : K * a / 2 ≤ P s + P t)
    (hcase : s ≤ 6 * a ∨ s ≤ 7 * a ∧ t = K * a) : False := by
  have he := (quarter_bridge_reverse hP ha hpair hs hs' (by linarith) ht' hbud).2 hm
  have hK : (4 : ℝ) ≤ K := by exact_mod_cast hk
  have hKa := mul_le_mul_of_nonneg_right hK ha.le
  have hx := leastPositive_actualPeriod hP ha
  have hflat' (i : ℕ) (hi : i ≤ K) : P (t - K * a + i * a) ≤ P (i * a) := by
    have hg := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 1) (K - i)
      (bot := i * a) (top := t - K * a + i * a)
      (mul_nonneg (Nat.cast_nonneg _) ha.le) (by linarith)
    rw [Nat.cast_sub hi, Nat.cast_one, one_mul, one_mul, one_mul,
      show t - K * a + i * a + (K - i : ℝ) * a = t by ring,
      show i * a + (K - i : ℝ) * a = K * a by ring, hflat] at hg
    linarith
  have hzero : P a = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl
  have hpos (x : ℝ) : 0 ≤ P x :=
    ge_of_tendsto (hP.tendsto x) (Eventually.of_forall fun n => by unfold prefixDensity; positivity)
  have h₁ : a / 2 ≤ windowMass P a s := by
    have h := he 0 (by omega)
    have hf := hflat' 1 (by omega)
    norm_num at h hf
    unfold windowMass at *
    linarith [hpos (t - K * a + a - a)]
  have h₂ := quarter_bridge_half_zero (v := 2 * a) hP hev ha (by linarith)
    (by linarith) (by linarith) h₁
  have h₃ : a / 2 ≤ windowMass P a (s - a) := by
    have h := he 1 (by omega)
    have hf := hflat' 2 (by omega)
    norm_num at h hf
    unfold windowMass at h h₂ ⊢
    rw [show 2 * a - a = a by ring] at h₂
    linarith [hpos (t - K * a + 2 * a - a)]
  have hz {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 4 * a) : windowMass P a v ≤ 0 :=
    quarter_bridge_half_zero hP hev ha (by linarith) hv (by linarith) h₃
  rcases hcase with h | ⟨h, ht⟩
  · have hf := he 2 (by omega)
    norm_num at hf
    linarith [hz (v := s - 2 * a) (by linarith) (by linarith),
      hz (v := t - K * a + 3 * a) (by linarith) (by linarith)]
  · have hf := he 3 (by omega)
    norm_num at hf
    linarith [hz (v := s - 3 * a) (by linarith) (by linarith),
      hz (v := t - K * a + 4 * a) (by linarith) (by linarith)]

end Erdos361.Reciprocal
