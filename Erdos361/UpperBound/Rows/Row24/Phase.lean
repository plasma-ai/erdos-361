module

public import Erdos361.Certificates.Row24Phase.Cover
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row24Phase.BandB1
import Erdos361.Certificates.Row24Phase.BandB2
import Erdos361.Certificates.Row24Phase.BandG6
import Erdos361.Certificates.Row24Phase.BandG7
import Erdos361.UpperBound.Rows.Row24.Cap
import Erdos361.UpperBound.Rows.Row24.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: the signed-phase bands

Signed-phase cells bound `P(s)` on four bands of the least scale. The kernel checks
every cell of each band and the cover of the band by the cells' trapezoids
(`Erdos361.Certificates.Row24Phase`). Under excess at `s` the pair cap at the least scale holds
(`windowPairCap`), and `band_le` gives `P(s) ≤ (5s - 1)/11` on the band:

| Band | Range of `a` |
| --- | --- |
| G7 | `[(20s - 4)/77, (24s - 7)/55]` |
| G6 | `[(10s - 2)/33, 2/25]` |
| B1 | `[(20s - 4)/55, (4 + 2s)/55]` |
| B2 | `[(7 - 2s)/66, (15 - 20s)/66]` |

The bands hold on every multiple of 420, so these estimates complete the proof on zone Z2
(`profile_le_z2`). -/

@[expose] public section

namespace Erdos361.Row24

open Shared Erdos361.Certificates.Row24Phase

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- **A checked band.** On a band whose cells, trapezoids and cover from `61/140` to `4/9` pass,
on multiples of 420 with least scale at least `3/100`, `P(s) ≤ (5s - 1)/11`. -/
theorem profile_le_band (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha : 3 / 100 ≤ a) {band : List (Cell × List Piece)}
    (hband : band.all (fun cp => cp.1.headOK && cp.2.all cp.1.pieceOK) = true) {lo hi : Line}
    {hs : List (ℕ × ℕ)} {rs : List (List (ℕ × ℕ))}
    (hcov : coverOK band lo hi (61, 140) (4, 9) hs rs = true) (ha₀ : lo.val s ≤ a)
    (ha₁ : a ≤ hi.val s) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  exact hB.not_ge (band_le hP h420 (windowPairCap hP h420 hs₀ hs₁ hB ha) hband hcov
    (by norm_num; linarith) (by norm_num; linarith) (by linarith) ha₀ ha₁)

/-- **Seam G7.** On multiples of 420, `P(s) ≤ (5s - 1)/11` for
`(20s - 4)/77 ≤ a ≤ (24s - 7)/55`. -/
theorem profile_le_G7 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (20 * s - 4) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 55) : P s ≤ (5 * s - 1) / 11 :=
  profile_le_band hP h420 hs₀ hs₁ (by linarith) bandG7_ok coverG7_ok
    (by norm_num [Line.val, loG7]; linarith) (by norm_num [Line.val, hiG7]; linarith)

/-- **Seam G6.** On multiples of 420, `P(s) ≤ (5s - 1)/11` for
`(10s - 2)/33 ≤ a ≤ 2/25`. -/
theorem profile_le_G6 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (10 * s - 2) / 33 ≤ a) (ha₁ : a ≤ 2 / 25) :
    P s ≤ (5 * s - 1) / 11 :=
  profile_le_band hP h420 hs₀ hs₁ (by linarith) bandG6_ok coverG6_ok
    (by norm_num [Line.val, loG6]; linarith) (by norm_num [Line.val, hiG6]; linarith)

/-- **Band B1.** On multiples of 420, `P(s) ≤ (5s - 1)/11` for
`(20s - 4)/55 ≤ a ≤ (4 + 2s)/55`. -/
theorem profile_le_B1 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (20 * s - 4) / 55 ≤ a)
    (ha₁ : a ≤ (4 + 2 * s) / 55) : P s ≤ (5 * s - 1) / 11 :=
  profile_le_band hP h420 hs₀ hs₁ (by linarith) bandB1_ok coverB1_ok
    (by norm_num [Line.val, loB1]; linarith) (by norm_num [Line.val, hiB1]; linarith)

/-- **Band B2.** On multiples of 420, `P(s) ≤ (5s - 1)/11` for
`(7 - 2s)/66 ≤ a ≤ (15 - 20s)/66`. -/
theorem profile_le_B2 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (7 - 2 * s) / 66 ≤ a)
    (ha₁ : a ≤ (15 - 20 * s) / 66) : P s ≤ (5 * s - 1) / 11 :=
  profile_le_band hP h420 hs₀ hs₁ (by linarith) bandB2_ok coverB2_ok
    (by norm_num [Line.val, loB2]; linarith) (by norm_num [Line.val, hiB2]; linarith)

/-- **Zone Z2.** On multiples of 420, `P(s) ≤ (5s - 1)/11` for `1/400 ≤ a ≤ 2/25`. -/
theorem profile_le_z2 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : 1 / 400 ≤ a) (ha₂ : a ≤ 2 / 25) :
    P s ≤ (5 * s - 1) / 11 :=
  profile_le_z2_of_seams hP h420 hs₀ hs₁ (profile_le_G7 hP h420 hs₀ hs₁)
    (profile_le_G6 hP h420 hs₀ hs₁) ha₁ ha₂

end Erdos361.Row24
