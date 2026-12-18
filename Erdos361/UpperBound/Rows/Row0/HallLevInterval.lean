module

public import Erdos361.Reciprocal.RepeatedSumset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.LevInterval

/-! # A threefold interval for a fiber of small doubling -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- The containing interval of a normalized small-doubling set has at most `2 * |A| - 4`
as its upper endpoint. -/
theorem length_le_of_small_doubling {A : Finset ℕ} {L : ℕ}
    (hzero : 0 ∈ A) (htop : L ∈ A) (hbounded : A ⊆ Finset.Icc 0 L)
    (hgcd : A.gcd id = 1) (hcard : 3 ≤ A.card) (hsmall : (A + A).card + 4 ≤ 3 * A.card) :
    L + 4 ≤ 2 * A.card := by
  have hLev := Shared.freiman3k4 A L hzero htop hbounded hgcd hcard
  rw [min_def] at hLev
  split at hLev <;> omega

/-- A normalized small-doubling fiber has every threefold sum in
`[2 * (L + 1 - |A|), 3 * L - 2 * (L + 1 - |A|)]`.
The interval spans at least `L`, so it can be used with a padding period at most the
original fiber's span. -/
theorem threefold_interval_of_small_doubling {A : Finset ℕ} {L t : ℕ}
    (hzero : 0 ∈ A) (htop : L ∈ A) (hbounded : A ⊆ Finset.Icc 0 L)
    (hgcd : A.gcd id = 1) (hcard : 3 ≤ A.card) (hsmall : (A + A).card + 4 ≤ 3 * A.card)
    (hlower : 2 * (L + 1 - A.card) ≤ t) (hupper : t + 2 * (L + 1 - A.card) ≤ 3 * L) :
    Reciprocal.HasRepeatedSum A 3 t := by
  have hL := length_le_of_small_doubling hzero htop hbounded hgcd hcard hsmall
  have hpack : A.card ≤ L + 1 := by simpa using Finset.card_le_card hbounded
  have hk : 1 = (L - 1) / (A.card - 2) := by
    symm
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hγ : 1 * (2 * L - 2 - (1 + 1) * (A.card - 2)) = 2 * (L + 1 - A.card) := by omega
  apply lev_thm2 hzero htop hbounded hgcd hcard hk (by omega)
  · rwa [hγ]
  · rwa [hγ]

/-- In the small-doubling range the threefold Lev interval spans at least the original span. -/
theorem threefold_interval_span_ge {L k : ℕ} (hL : L + 4 ≤ 2 * k) :
    L + 4 * (L + 1 - k) ≤ 3 * L := by
  omega

end Erdos361.Row0
