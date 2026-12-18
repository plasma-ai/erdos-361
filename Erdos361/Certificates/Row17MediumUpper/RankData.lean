module

public import Erdos361.Certificates.Row17MediumUpper.Rank

/-! # Generated mixed-triple ranks for the upper-middle cutoff band -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumUpper

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem block7 : checkRankBlock 7 8 = true := by
  decide +kernel

private theorem block15 : checkRankBlock 15 8 = true := by
  decide +kernel

private theorem block23 : checkRankBlock 23 8 = true := by
  decide +kernel

private theorem block31 : checkRankBlock 31 8 = true := by
  decide +kernel

private theorem block39 : checkRankBlock 39 8 = true := by
  decide +kernel

private theorem block47 : checkRankBlock 47 8 = true := by
  decide +kernel

private theorem block55 : checkRankBlock 55 6 = true := by
  decide +kernel

/-- The full finite comparison for orders seven through sixty. -/
theorem bounded_mixed_rank {e i j : ℕ} (he₀ : 7 ≤ e) (he₁ : e ≤ 60) (hn : ¬ e ∣ 60)
    (hi₀ : 1 ≤ i) (hi₁ : i ≤ (e - 1) / 2) (hj₀ : 1 ≤ j) (hji : j ≤ i)
    (h : 2 * i + j ≤ e + 1) (growing : Bool) :
    (i : ℝ) / e + min ((j : ℝ) / e) (middleRate growing) - topDeficit e i ≤ mixedRate growing := by
  by_cases hb7 : e < 15
  · exact checkRankBlock_sound block7 (by omega) (by omega) (by omega)
      hn hi₀ hi₁ hj₀ hji h growing
  by_cases hb15 : e < 23
  · exact checkRankBlock_sound block15 (by omega) (by omega) (by omega)
      hn hi₀ hi₁ hj₀ hji h growing
  by_cases hb23 : e < 31
  · exact checkRankBlock_sound block23 (by omega) (by omega) (by omega)
      hn hi₀ hi₁ hj₀ hji h growing
  by_cases hb31 : e < 39
  · exact checkRankBlock_sound block31 (by omega) (by omega) (by omega)
      hn hi₀ hi₁ hj₀ hji h growing
  by_cases hb39 : e < 47
  · exact checkRankBlock_sound block39 (by omega) (by omega) (by omega)
      hn hi₀ hi₁ hj₀ hji h growing
  by_cases hb47 : e < 55
  · exact checkRankBlock_sound block47 (by omega) (by omega) (by omega)
      hn hi₀ hi₁ hj₀ hji h growing
  exact checkRankBlock_sound block55 (by omega) (by omega) (by omega)
    hn hi₀ hi₁ hj₀ hji h growing

end Erdos361.Certificates.Row17MediumUpper
