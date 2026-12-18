module

public import Erdos361.Exact.ThirdJoinData
import Erdos361.Exact.SevenLateRetained
import Erdos361.Exact.ThirdExtendProfileBands
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row14.NearHalf
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Small minimum scales on the last part of the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Below the retained cutoff threshold, two doubled periods leave
less than twice the prefix mass in available sites. The sixteenfold
interval then contains the target when the minimum is below 1/16. -/
private theorem seven_late_sixteen (D : SevenLateData U S P a s)
    (ha : a < 1 / 16) (ht : s - 4 * a < 69 / 1000)
    (hm : (2 * s - 1 / 6) / 7 - a ≤ P (s - 4 * a)) : False := by
  have hl := D.hl
  have hu := D.hu
  have hp : 0 < P (s - 4 * a) := by linarith
  obtain ⟨B⟩ := A10.exists_prefixDonor D.hP (by linarith) hp
  have hdk : B.d * B.k = 1 := by
    have hpos : 1 ≤ B.d * B.k := Nat.mul_pos B.d_pos B.k_pos
    by_contra h
    have hprod : (2 : ℝ) ≤ (B.d : ℝ) * B.k := by
      exact_mod_cast (show 2 ≤ B.d * B.k by omega)
    linarith [mul_le_mul_of_nonneg_right hprod hp.le, B.b_le, B.span]
  have hd : B.d = 1 := Nat.dvd_one.mp ⟨B.k, hdk.symm⟩
  have hk : B.k = 1 := by simpa [hd] using hdk
  apply B.no_straddle_of_dvd D.hP (h := 16) (by simp [hk]) (by simp [hd])
    (Eventually.of_forall fun _ => by simp [hd])
  have hspan := B.span
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan ⊢
  constructor <;> linarith [B.b_le]

/-- The two pairs count the portion above the retained cutoff twice.
The shorter period gives the higher of the two tail thresholds. -/
private theorem seven_late_trim (D : SevenLateData U S P a s) (hc : SevenLateCap U S P a s)
    {y z : ℕ → ℕ} {Y Z : ℝ} (hy : IsActualPeriod U S y Y) (hz : IsActualPeriod U S z Z)
    (ha : a ≤ Y) (hle : Y ≤ Z) (hb : 4 * s - 1 ≤ 2 * Y + Z)
    (ht : Y + Z < 4 * ((2 * s - 1 / 6) / 7))
    (hd : 4 * s - 1 ≤ 3 * Y / 2 + Z + 3 * a / 4) :
    s - (Y + Z) < 69 / 1000 ∧ 3 * (Y + Z) + 4 * a ≤ 4 * (s - (2 * s - 1 / 6) / 7) ∧
      (2 * s - 1 / 6) / 7 - (Y + Z) / 4 ≤ P (s - (Y + Z)) := by
  have hl := D.hl
  have hheight : s - Z + s - 3 * Y / 2 ≤ sevenLateHeight a s := by
    unfold sevenLateHeight
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (le_max_of_le_right (by linarith))
  have h₁ := hc (u := s - Z) hy (by linarith [hy.pos]) (by linarith [hz.pos])
    (by linarith) hheight
  have h₂ := hc (u := s - Y) hz (by linarith [hz.pos]) (by linarith [hy.pos])
    (by linarith) (by linarith)
  unfold windowMass at h₁ h₂
  rw [show s - Z - Y = s - (Y + Z) by ring] at h₁
  rw [show s - Y - Z = s - (Y + Z) by ring] at h₂
  have hmass : (2 * s - 1 / 6) / 7 - (Y + Z) / 4 ≤ P (s - (Y + Z)) := by linarith [D.hm]
  have hzero := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hlow : a ≤ s - (Y + Z) := by
    by_contra! h
    linarith [hzero _ h.le]
  refine ⟨?_, ?_, hmass⟩
  · by_contra! h
    linarith [seven_late_retained D h (by linarith)]
  · linarith [Shared.profile_sub_le D.hP.toIsProfile hlow, hzero a le_rfl]

/-- For small scales take adjacent multiples with mean near two fifths
of the fourfold excess. Larger scales need only the first two multiples.
The sole equality at 1/16 forces the full first band at the join. -/
theorem seven_late_small (D : SevenLateData U S P a s) (hc : SevenLateCap U S P a s)
    (hb : a < 2 * ((2 * s - 1 / 6) / 7)) : False := by
  have ha := D.ha
  have hl := D.hl
  have hu := D.hu
  have hP := D.hP
  rcases le_or_gt a (6 / 125) with h | h
  · obtain ⟨y, z, Y, Z, hy, hz, hL, hH, hle, hdiff⟩ :=
      T7.exists_adjacentPeriods hP (D.hS.mono fun _ hn => hn.2) ha le_rfl
        (show a < 2 * (4 * s - 1) / 5 - a / 6 by linarith)
    obtain ⟨hsize, _⟩ := seven_late_trim D hc hy hz (by linarith) hle
      (by linarith) (by linarith) (by linarith)
    linarith
  have hpos : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP hpos
  have h₂ := Row14.mulLeast_actualPeriod hP hpos 2 (by decide)
  rw [Nat.cast_ofNat] at h₂
  rcases le_or_gt (4 * ((2 * s - 1 / 6) / 7)) (3 * a) with ha' | ha'
  · obtain ⟨hsize, hpack, _⟩ := seven_late_trim D hc hx hx le_rfl le_rfl
      (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_or_gt ((2 * s - 1 / 6) / 7) a with ha'' | ha''
  · obtain ⟨hsize, hpack, _⟩ := seven_late_trim D hc hx h₂ le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  obtain ⟨hsize, hpack, hmass⟩ := seven_late_trim D hc h₂ h₂ (by linarith) le_rfl
    (by linarith) (by linarith) (by linarith)
  rw [show 2 * a + 2 * a = 4 * a by ring] at hmass hsize
  rcases lt_or_eq_of_le (show a ≤ 1 / 16 by linarith) with hlt | rfl
  · exact seven_late_sixteen D hlt hsize (by linarith)
  have hs : s = 19 / 60 := by linarith
  subst s
  rw [show (19 : ℝ) / 60 - 4 * (1 / 16) = 1 / 15 by norm_num] at hmass
  have hz := Shared.profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  exact third_extend_bands hP (by
    linarith [Shared.profile_sub_le hP.toIsProfile (by norm_num : (1 : ℝ) / 16 ≤ 1 / 15)])
    (by linarith [D.hm])

end Erdos361.Reciprocal
