module

public import Erdos361.Certificates.Row0Planes.Data2_0
public import Erdos361.Certificates.Row0Planes.Data3_0
public import Erdos361.Certificates.Row0Planes.Data3_1
public import Erdos361.Certificates.Row0Planes.Data4_0
public import Erdos361.Certificates.Row0Planes.Data4_1
public import Erdos361.Certificates.Row0Planes.Data5_0
public import Erdos361.Certificates.Row0Planes.Data5_1
public import Erdos361.Certificates.Row0Planes.Data5_2
import Erdos361.Certificates.Row0Planes.Sound

/-! # Certified planar bounds at the row-zero cutoff -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row0Planes

/-- **Two to five lines.** For two to five lines with the zero line in the first half, every
scale index `5 ≤ K ≤ 21` and every branch of the zero line, a nonnegative solution of the
case's rows has total line mass at most `1/30`. With two lines the zero line has small
doubling. -/
theorem planes_bound {q z d k : ℕ} (hq₂ : 2 ≤ q) (hq₅ : q ≤ 5) (hz : 2 * z < q) (hd : d ∈ steps)
    (htwo : q = 2 → d ≠ 0) (hk₁ : 5 ≤ k) (hk₂ : k ≤ 21) {x : ℕ → ℝ}
    (hx : ∀ j < 2 * q + 1, 0 ≤ x j) (hrows : RowsHold q z k d x) :
    ∑ i ∈ Finset.range q, x i ≤ 1 / 30 := by
  obtain rfl | rfl | rfl | rfl : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  · obtain rfl : z = 0 := by omega
    have hd' : d ∈ smallSteps := by
      rcases List.mem_cons.mp hd with h | h
      · exact absurd h (htwo rfl)
      · exact h
    exact casesOK_sound cases2_0_ok hd' hk₁ hk₂ hx hrows
  · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · exact casesOK_sound cases3_0_ok hd hk₁ hk₂ hx hrows
    · exact casesOK_sound cases3_1_ok hd hk₁ hk₂ hx hrows
  · obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · exact casesOK_sound cases4_0_ok hd hk₁ hk₂ hx hrows
    · exact casesOK_sound cases4_1_ok hd hk₁ hk₂ hx hrows
  · obtain rfl | rfl | rfl : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    · exact casesOK_sound cases5_0_ok hd hk₁ hk₂ hx hrows
    · exact casesOK_sound cases5_1_ok hd hk₁ hk₂ hx hrows
    · exact casesOK_sound cases5_2_ok hd hk₁ hk₂ hx hrows

end Erdos361.Certificates.Row0Planes
