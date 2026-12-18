module

public import Erdos361.Exact.TwoBandDefs
import Erdos361.Exact.TwoBandReflectedCount
import Erdos361.Exact.TwoBandReflectedRank
import Erdos361.Exact.TwoBandReflectedSplit
import Erdos361.Exact.TwoBandReflectedTransfer
import Erdos361.Exact.TenSplit

/-!
# The reflected upper bound for two bands of order seven

The lower sides give the rounding correction at multiples of four.
The upper sides account for each site lost to the truncation of
band two, including when the cutoff approaches two sevenths.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem two_band_reflected_bound {U V t r N D : ℕ} {A : Finset ℕ}
    (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1) (hw : U + t = V)
    (hl : 282 * (7 * V) ≤ 1000 * N) (hu : 1000 * N ≤ 300 * (7 * V))
    (hA : A ⊆ Icc 1 (7 * V - N - 1)) (ha : Avoids A (7 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card ≤ twoBandHigh N (7 * V) := by
  simp only [twoBandHigh, show 7 * V / 7 = V by omega]
  have hround : (3 * (7 * V) + 55) / 56 + r = 3 * t := by
    rcases show r = 0 ∨ r = 1 by omega with h | h <;> omega
  by_contra! hbad
  have hsize : 7 * V / 2 + 3 * t ≤ A.card + N + (2 * V - N) := by omega
  obtain ⟨hlo, hhi, h₃, h₄, hcount⟩ := two_band_reflected_split hn hr hw hl hu hA ha hsize
    hD ht hH
  obtain ⟨h₂₃₃, h₁₁₃₃, hm⟩ := two_band_left_rank hn hr hw ha hD ht hlo h₃
  have h₁₂ := two_band_left_transfer hn hr hw ha hD ht hH hlo
  have hleft := two_band_reflected_left hr h₂₃₃ h₁₁₃₃ hm h₁₂
  obtain ⟨S, hs, he, hp⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  obtain ⟨h₁₃₃, h₂₂₃⟩ := two_band_right_rank hn hr hw ha hD ht hs rfl hp hhi h₄
  have h₁₂' := two_band_right_transfer hn hr hw ha hD ht hH hs rfl hp hhi
  obtain ⟨h₂, h₁₁⟩ := two_band_second_transfer hn hr hw hl ha hD ht hH hs rfl hp hhi
  have hright := two_band_reflected_right he h₁₃₃ h₂₂₃ h₁₂' h₂ h₁₁
  unfold tenRoundHighA at hleft
  unfold tenRoundHighB at hright
  clear h₂₃₃ h₁₁₃₃ hm h₁₂ h₁₃₃ h₂₂₃ h₁₂' h₂ h₁₁
  omega

/-- A dense first band suffices for the reflected bound on the
whole range from 79/280 through 921/3080. -/
theorem two_band_high_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 18 ≤ n) (hl : 282 * n ≤ 1000 * N) (hu : 1000 * N ≤ 300 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hH : 10 ^ 12 * (Ioc (n / 8) (n / 7) \ A).card ≤ n) : A.card ≤ twoBandHigh N n := by
  obtain ⟨w, rfl⟩ := hd
  rw [show 420 * w / 7 = 60 * w by omega] at hH
  rw [show 420 * w = 7 * (60 * w) by omega] at hA ha ⊢
  exact two_band_reflected_bound (U := 420 * w / 8) (t := 60 * w - 420 * w / 8)
    (r := w % 2) (D := 420 * w / 10 ^ 8) (by omega) (by omega) (by omega)
    (by omega) (by omega) hA ha (by omega) (by omega) (by omega)

end Erdos361.Reciprocal
