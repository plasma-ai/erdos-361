module

public import Erdos361.Exact.SevenEndpointTransfer
import Erdos361.Exact.SevenEndZero
import Erdos361.Exact.SevenEndSmall
import Erdos361.Exact.SevenEndMid
import Erdos361.Exact.SevenEndDonor
import Erdos361.Exact.SevenEndHigh

/-! # Exact values at eleven and thirteen twenty-fourths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A positive least scale forces the interval. At zero scale the
multiples of seven fill the zero class. -/
theorem seven_endpoint_profile : SevenEndpointProfile := by
  intro U S P a hP hS hm ha
  rcases ha.eq_or_lt with rfl | hpos
  · exact Or.inr (seven_end_zero hP hS hm)
  rcases le_total a (1 / 16) with h | hl
  · exact False.elim (hm.not_gt (seven_end_small hP (hS.mono fun _ hn => hn.1) hpos h))
  rcases le_total a (5 / 42) with h | hd
  · exact False.elim (seven_endpoint_mid hP hS hm hl h)
  rcases le_total a (1 / 6) with h | hh
  · exact False.elim (seven_endpoint_donor hP hS hm hd h)
  exact Or.inl (seven_endpoint_high hP hS hm hh)

/-- The interval gives both maxima at the fixed real cutoffs. -/
theorem seven_endpoint_real :
    ∀ᶠ n in atTop, 30 ∣ n →
      maximumSizeReal (11 / 24) n =
        11 * n / 24 - n / 3 + 1 + triangularInverse (n - 2 * (11 * n / 24)) ∧
      maximumSizeReal (13 / 24) n = n / 6 + 1 :=
  seven_endpoint_of_profile seven_endpoint_profile

end Erdos361.Reciprocal
