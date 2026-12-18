module

public import Erdos361.Exact.TenHighDefs
import Erdos361.Exact.TenHighCount
import Erdos361.Exact.TenHighLeft
import Erdos361.Exact.TenHighRight
import Erdos361.Exact.TenHighSplit
import Erdos361.Exact.TenHighTransfer
import Erdos361.Exact.TenSplit

/-!
# The upper bound at seven tenths

A competitive set filling the first band satisfies the endpoint
constraints. After charging the empty complementary pairs the lower
side gains at most two sites, while the upper side loses at least two.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- For n = 110t the exact upper bound is 28t+1 once the first band
has sufficiently few holes. -/
theorem ten_high_upper {t D : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (77 * t))
    (ha : Avoids A (110 * t)) (hsize : 28 * t ≤ A.card) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    A.card ≤ 28 * t + 1 := by
  obtain ⟨hlo, hhi, hcount⟩ := ten_high_split hA ha hsize hD ht hH
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ten_high_left ha hD ht hH hlo
  have hl := ten_high_count_left h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨S, hs, he, hu⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  obtain ⟨hr₁, hr₂⟩ := ten_high_right ha hD ht hs rfl hu hhi
  obtain ⟨hr₃, hr₄, hr₅⟩ := ten_high_transfer ha hD ht hH hs rfl hu hhi
  have hr := ten_high_count_right he hr₁ hr₂ hr₃ hr₄ hr₅
  unfold tenHighA at hl
  unfold tenHighB at hr
  omega

end Erdos361.Reciprocal
