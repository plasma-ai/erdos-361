module

public import Erdos361.Exact.TenHighDefs
import Erdos361.Exact.TenHighCount
import Erdos361.Exact.TenHighLeft
import Erdos361.Exact.TenSideReflectedRight
import Erdos361.Exact.TenSideReflectedSplit
import Erdos361.Exact.TenSplit

/-! # The reflected count with three complete bands -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The lower sides gain at most two sites. The upper sides and
the low terms together lose at least one. -/
theorem ten_side_high {t N D : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 (110 * t - N - 1)) (ha : Avoids A (110 * t))
    (hsize : 61 * t ≤ A.card + N) (hN : N ≤ 34 * t) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    A.card + N ≤ 61 * t + 1 := by
  obtain ⟨hlo, hhi, hcount⟩ := ten_side_split hA ha hsize hN hD ht hH
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ten_high_left ha hD ht hH hlo
  have hl := ten_high_count_left h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨S, hs, he, hu⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  have hr := ten_side_right ha hD ht hH hs rfl hu he hhi
  unfold tenHighA at hl
  unfold tenHighB at hr
  omega

/-- A dense first band suffices for the reflected three-band bound
from three tenths through eleven thirty-sixths. -/
theorem ten_side_band_hi {n N : ℕ} {A : Finset ℕ} (hd : 4620 ∣ n) (hn : 10 ^ 12 ≤ n)
    (_hl : 3 * n ≤ 10 * N) (hu : 110 * N ≤ 34 * n) (hA : A ⊆ Icc 1 (n - N - 1))
    (ha : Avoids A n) (hH : 10 ^ 12 * (Ioc (n / 11) (n / 10) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + 3 * n / 55 + 1 := by
  obtain ⟨t, rfl⟩ := (by decide : 110 ∣ 4620).trans hd
  rw [show 110 * t / 11 = 10 * t by omega, show 110 * t / 10 = 11 * t by omega] at hH
  by_contra! h
  have := ten_side_high (D := t / 1000000) hA ha (by omega) (by omega) (by omega)
    (by omega) (by omega)
  omega

end Erdos361.Reciprocal
