module

public import Erdos361.Certificates.A15Powers.Data
public import Erdos361.Certificates.A15Powers.Checker

/-! # Sixfold caps in the upper transition left of `7/23` -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left

open A15Powers

/-- The existing order-16 support widths still suffice at the transition's least scale and pair
occupancy. -/
def transitionSixteen : Gate :=
  { six with
    scaleLo := NQ.ofFrac 623 10000
    scaleHi := NQ.ofFrac 8 125
    pair := NQ.ofFrac 168 125
    total := NQ.ofFrac 48 55 }

theorem transitionSixteen_ok : certificateOK transitionSixteen sixRows = true := by
  decide +kernel

/-- In every rounded case the largest possible input rank is the only excessive rank. -/
def transitionRank (e : ℕ) : ℕ :=
  (e + if e % 2 = 0 then 2 else 3) / 6

/-- The maximum difference between the rounded rank and the projected mass in fiber units. -/
def transitionDeficit (e j : ℕ) : ℚ :=
  (j : ℚ) - (167 / 1000) * e

/-- The top of the fifth-tail layer after reflecting the tail that omits one label. -/
def transitionTopFive (e j : ℕ) : ℚ :=
  min (7 / 23) (1 - (5 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
    4 * transitionDeficit e j * (623 / 10000)))

/-- The reflected sixth-tail height. At order 23 all sixth-power labels have tails. -/
def transitionTopSix (e j : ℕ) : ℚ :=
  min (transitionTopFive e j) (1 - (6 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
    (if e = 23 then 6 else 5) * transitionDeficit e j * (623 / 10000)))

/-- The number of labels excluded by the sixth tail. -/
def transitionSixExcluded (e j : ℕ) : ℕ :=
  6 * (j - 1) + if e = 23 then 1 else 0

/-- The three reflected layers bound the transition score through `7/23` after the three
small exceptional orders are removed. -/
def transitionSixScore (e j : ℕ) : ℚ :=
  ((e - transitionSixExcluded e j : ℕ) : ℚ) * (transitionTopSix e j - 623 / 10000) +
    ((e - 5 * (j - 1) : ℕ) : ℚ) * (transitionTopFive e j - transitionTopSix e j) +
    (e : ℚ) * (7 / 23 - transitionTopFive e j)

theorem transitionSix_arithmetic : ∀ e : Fin 1500, let j := transitionRank e.val
    0 < e.val → ¬ e.val ∣ 4620 → 167 * e.val < 1000 * j →
    1000 * (j - 1) ≤ 167 * e.val ∧
      (e.val ∈ [9, 16, 17] ∨ transitionSixScore e.val j ≤ (e.val : ℚ) * (3 / 55)) := by
  decide +kernel

end Erdos361.Certificates.Row26Left
