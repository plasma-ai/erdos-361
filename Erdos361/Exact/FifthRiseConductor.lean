module

public import Erdos361.Exact.FifthRiseProjection
import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.UpperBound.Rows.Row6.PairCapNine
import Erdos361.UpperBound.Rows.Row17.Conductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Retained prefixes on the rise to two fifths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A denser prefix would force a tail of multiples below one fifth.
The bound on the average density increases with the cutoff. -/
theorem fifth_rise_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a r s : ℝ} (D : FifthRiseData U S P a r s) {t B : ℝ}
    (ht : 1 / 20 ≤ t) (ht' : t ≤ B) (hb : B ≤ 2 / 5) :
    P t ≤ t * B / (1 + B - B ^ 2 / 4) := by
  have hp : P t ≤ Row17.prefixCap t := by
    by_contra! hex
    have h60 := D.hS.mono fun _ hn => (by decide : 60 ∣ 420).trans hn.1
    obtain ⟨d, hd, hd', _, htail⟩ := Row17.densePrefix_tail D.hP h60 ht (ht'.trans hb) hex
    have : NeZero d := ⟨by omega⟩
    exact fifth_rise_no_tail D (Row6.labelTail_mono htail
      (by linarith [Certificates.Row17Dense.ceiling_lt_fifth hd hd']))
  have ht₀ : 0 ≤ t := by linarith
  have hb₀ := ht₀.trans ht'
  have hden (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2 / 5) : 0 < 1 + x - x ^ 2 / 4 := by
    nlinarith only [mul_nonneg hx (show 0 ≤ 1 - x / 4 by linarith)]
  refine hp.trans ((div_le_div_iff₀ (hden t ht₀ (ht'.trans hb)) (hden B hb₀ hb)).mpr ?_)
  nlinarith only [mul_nonneg (mul_nonneg ht₀ (sub_nonneg.mpr ht'))
    (show 0 ≤ 1 + t * B / 4 by positivity)]

end Erdos361.Reciprocal
