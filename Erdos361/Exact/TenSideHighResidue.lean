module

public import Erdos361.Exact.TenSideHighMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding steps two, three and five from the shortest prefix

At steps two and three the crossing inequalities determine the
minimum, width and prefix mass exactly. At step five the bounds
on the remaining intervals hold throughout the crossing region.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem ten_side_high_two (D : TenSideHighData U S P a)
    (R : TenSideHighResidue U S P a 2 12) : False := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨Q, hsum, hzero, hlen, hcut⟩ := ten_side_high_mass (by decide) D R
  have hp := R.hp
  have hw := R.hlo
  have hu := R.hu
  have hl := R.hl
  norm_num at hw hu hl
  have ha : a = 1 / 14 := by linarith
  have hwidth : R.w = 1 / 84 := by linarith
  have hmass : P (43 / 220 - 3 * a / 2) = 1 / 168 := by linarith
  rw [hmass, hwidth, ha] at hcut
  have hz := hzero (110 / 7) (by rw [ha]; norm_num)
  have h₀ := hcut 0 12 1 (110 / 7) (220 / 7) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₁ := hlen 0 (220 / 7) (110 / 3) (by norm_num)
  have h₂ := hcut 0 10 1 (110 / 3) (440 / 7) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₃ := hlen 0 (440 / 7) 67 (by norm_num)
  have h₄ := hlen 1 (110 / 7) (55 / 3) (by norm_num)
  have h₅ := hcut 1 11 1 (55 / 3) (330 / 7) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₆ := hlen 1 (330 / 7) 55 (by norm_num)
  have h₇ := hcut 1 9 1 55 67 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  norm_num only [Nat.cast_ofNat] at h₁ h₃ h₄ h₆
  linarith only [hsum, hz 0, hz 1, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

private theorem ten_side_high_three (D : TenSideHighData U S P a)
    (R : TenSideHighResidue U S P a 3 12) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨Q, hsum, hzero, hlen, hcut⟩ := ten_side_high_mass (by decide) D R
  have hp := R.hp
  have hw := R.hlo
  have hu := R.hu
  have hl := R.hl
  norm_num at hw hu hl
  have ha : a = 1 / 15 := by linarith
  have hwidth : R.w = 1 / 60 := by linarith
  have hmass : P (43 / 220 - 3 * a / 2) = 1 / 180 := by linarith
  rw [hmass, hwidth, ha] at hcut
  have hz := hzero (44 / 3) (by rw [ha]; norm_num)
  have h₀ := hcut 0 12 1 (44 / 3) 44 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₁ := hlen 0 44 55 (by norm_num)
  have h₂ := hcut 0 9 1 55 67 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₃ := hlen 1 (44 / 3) (55 / 3) (by norm_num)
  have h₄ := hcut 1 11 1 (55 / 3) (176 / 3) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₅ := hlen 1 (176 / 3) 67 (by norm_num)
  have h₆ := hcut 2 13 1 (44 / 3) (88 / 3) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have h₇ := hlen 2 (88 / 3) (110 / 3) (by norm_num)
  have h₈ := hcut 2 10 1 (110 / 3) 67 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  norm_num only [Nat.cast_ofNat] at h₁ h₃ h₅ h₇
  linarith only [hsum, hz 0, hz 1, hz 2, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

set_option maxHeartbeats 800000 in
private theorem ten_side_high_five (D : TenSideHighData U S P a)
    (R : TenSideHighResidue U S P a 5 10) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨Q, hsum, hzero, hlen, hcut⟩ := ten_side_high_mass (by decide) D R
  have hp := R.hp
  have hw := R.hw
  have hlo := R.hlo
  have hhi := R.hhi
  have hu := R.hu
  have hl := R.hl
  norm_num at hlo hhi hu hl
  have hz := hzero (146 / 10) (by linarith)
  -- In units of n/220 the widths left are 0, 9.4, 16.8, 24 and 9.2.
  have h₀ := hcut 0 10 1 (146 / 10) 67 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₁ := hlen 1 (146 / 10) 24 (by norm_num)
  have h₂ := hcut 1 6 4 24 32 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₃ := hcut 1 8 2 32 40 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₄ := hcut 1 9 1 40 67 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₅ := hcut 2 11 2 (146 / 10) (289 / 10) (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₆ := hlen 2 (289 / 10) (457 / 10) (by norm_num)
  have h₇ := hcut 2 4 3 (457 / 10) 52 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₈ := hcut 2 6 2 52 60 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₉ := hcut 2 8 1 60 67 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₁₀ := hcut 3 12 1 (146 / 10) 43 (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₁₁ := hlen 3 43 67 (by norm_num)
  have h₁₂ := hcut 4 11 1 (146 / 10) (578 / 10) (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have h₁₃ := hlen 4 (578 / 10) 67 (by norm_num)
  rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  norm_num only [Nat.cast_ofNat] at h₁ h₆ h₁₁ h₁₃
  linarith only [hsum, hz 0, hz 1, hz 2, hz 3, hz 4, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    h₁₀, h₁₁, h₁₂, h₁₃]

theorem ten_side_high_residue {d h : ℕ} (D : TenSideHighData U S P a)
    (R : TenSideHighResidue U S P a d h)
    (hc : d = 2 ∧ h = 12 ∨ d = 3 ∧ h = 12 ∨ d = 5 ∧ h = 10) : False := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ten_side_high_two D R
  · exact ten_side_high_three D R
  · exact ten_side_high_five D R

end Erdos361.Reciprocal
