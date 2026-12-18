module

public import Erdos361.Exact.ThirdExtendProfileTrim
import Erdos361.Exact.ThirdExtendProfileBands
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row14.NearHalf
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding small minimum scales at the transition below one third

Two adjacent periods suffice through one twentieth. Above that use
the first two multiples of the minimum. The only possible retained
prefix has width less than twice its mass. Its sixteenfold interval
reaches the target except at the full-band equality.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- On the strict side of one sixteenth the target is interior
to the sixteenfold interval of the retained prefix. -/
private theorem third_extend_sixteen (hP : StandingProfile U S P a)
    (ha : 749 / 3000 < 4 * a) (hb : a < 1 / 16)
    (hm : 1 / 15 - a ≤ P (19 / 60 - 4 * a)) : False := by
  have hp : 0 < P (19 / 60 - 4 * a) := by linarith
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (by linarith) hp
  have hdk : D.d * D.k = 1 := by
    have hpos : 1 ≤ D.d * D.k := Nat.mul_pos D.d_pos D.k_pos
    by_contra h
    have hprod : (2 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 2 ≤ D.d * D.k by omega)
    linarith [mul_le_mul_of_nonneg_right hprod hp.le, D.b_le, D.span]
  have hd : D.d = 1 := Nat.dvd_one.mp ⟨D.k, hdk.symm⟩
  have hk : D.k = 1 := by simpa [hd] using hdk
  apply D.no_straddle_of_dvd hP (h := 16) (by simp [hk]) (by simp [hd])
    (Eventually.of_forall fun _ => by simp [hd])
  have hspan := D.span
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan ⊢
  constructor <;> linarith [D.b_le]

/-- Every minimum scale below two fifteenths leads to a contradiction. -/
theorem third_extend_small (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 19 / 60 < s) (hu : s ≤ 1 / 3) (htail : P s - P (19 / 60) = s - 19 / 60)
    (hm : P (19 / 60) = 1 / 15) (ha : 0 ≤ a) (hb : a < 2 / 15) : False := by
  have h60 := hS.mono fun _ hn => hn.1
  rcases le_or_gt a (1 / 20) with h | h
  · obtain ⟨y, z, Y, Z, hy, hz, hL, hH, hle, hdiff⟩ :=
      T7.exists_adjacentPeriods hP (hS.mono fun _ hn => hn.2) ha h
        (by norm_num : (1 : ℝ) / 20 < 7 / 72)
    obtain ⟨hsize, _⟩ := third_extend_trim hP h60 hl hu htail hm hy hz hle
      (by linarith) (by linarith)
    linarith
  have hpos : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP hpos
  have h₂ := Row14.mulLeast_actualPeriod hP hpos 2 (by decide)
  rw [Nat.cast_ofNat] at h₂
  rcases le_or_gt (4 / 45) a with ha' | ha'
  · obtain ⟨hsize, hpack, _⟩ := third_extend_trim hP h60 hl hu htail hm hx hx le_rfl
      (by linarith) (by linarith)
    linarith
  rcases le_or_gt (1 / 15) a with ha'' | ha''
  · obtain ⟨hsize, hpack, _⟩ := third_extend_trim hP h60 hl hu htail hm hx h₂
      (by linarith) (by linarith) (by linarith)
    linarith
  obtain ⟨hsize, hpack, hmass⟩ := third_extend_trim hP h60 hl hu htail hm h₂ h₂ le_rfl
    (by linarith) (by linarith)
  rw [show 2 * a + 2 * a = 4 * a by ring] at hmass
  rcases lt_or_eq_of_le (show a ≤ 1 / 16 by linarith) with hlt | rfl
  · exact third_extend_sixteen hP (by linarith) hlt (by linarith)
  rw [show (19 : ℝ) / 60 - 4 * (1 / 16) = 1 / 15 by norm_num] at hmass
  have hz := Shared.profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  exact third_extend_bands hP (by
    linarith [Shared.profile_sub_le hP.toIsProfile (by norm_num : (1 : ℝ) / 16 ≤ 1 / 15)]) hm

end Erdos361.Reciprocal
