module

public import Erdos361.Exact.TenRoundHighDefs
import Erdos361.Exact.TenHighCount
import Erdos361.Exact.TenRoundHighLeft
import Erdos361.Exact.TenRoundHighRight
import Erdos361.Exact.TenRoundHighSplit
import Erdos361.Exact.TenRoundHighTransfer
import Erdos361.Exact.TenSplit
import Mathlib.Tactic.Linarith

/-!
# The three-band bound at seven tenths for every residue modulo eleven

The partition 1 + 2 + 3 + 5 accounts for the remainder r of n upon
division by eleven. Its combination with four transfers bounds the
lower sides. The upper sides use the count independent of r.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem ten_round_high_count_left {a b c d f : ℤ} {r l m : ℕ}
    (h₁₂₃₅ : a + b + c + f + r ≤ 3)
    (h₁₃ : a + c ≤ d + l + 1) (h₂₂ : 2 * b ≤ d + l + 2)
    (h₂₃ : b + c ≤ f + m + 1) (h₁₄ : a + d ≤ f + m + 1) :
    11 * (a + b + c) + 6 * r ≤ 3 * (l : ℤ) + 6 * m + 28 := by
  linarith only [h₁₂₃₅, h₁₃, h₂₂, h₂₃, h₁₄]

/-- An avoiding set that fills almost all the first band satisfies
the upper bound with the correction rounded after adding 17/11. -/
theorem ten_round_high_upper {U V t r D : ℕ} {A : Finset ℕ}
    (hn : 10 * V = 11 * U + r) (hr : r ≤ 10) (hw : U + t = V)
    (hA : A ⊆ Icc 1 (7 * V)) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card ≤ 2 * V + (6 * V + 17) / 11 := by
  by_contra! hbad
  have hsize : 2 * V + 6 * t ≤ A.card + 4 := by omega
  obtain ⟨hlo, hhi, hcount⟩ := ten_round_high_split hn hr hw hA ha hsize hD ht hH
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ten_round_high_left hn hr hw ha hD ht hH hlo
  have hl := ten_round_high_count_left h₁ h₂ h₃ h₄ h₅
  obtain ⟨S, hs, he, hu⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  obtain ⟨hr₁, hr₂⟩ := ten_round_high_right hn hr hw ha hD ht hs rfl hu hhi
  obtain ⟨hr₃, hr₄, hr₅⟩ := ten_round_high_transfer hn hr hw ha hD ht hH hs rfl hu hhi
  have hright := ten_high_count_right he hr₁ hr₂ hr₃ hr₄ hr₅
  unfold tenRoundHighA at hl
  unfold tenRoundHighB at hright
  omega

end Erdos361.Reciprocal
