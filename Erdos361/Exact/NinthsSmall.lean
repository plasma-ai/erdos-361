module

public import Erdos361.Exact.NinthsSmallMid
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The smallest positive scales at four ninths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The period may be larger than the minimum. The residual prefix
must still end below the minimum so that its mass vanishes. -/
private theorem ninths_reverse (D : NinthsData U S P a) (hc : NinthsCap U S P)
    {y : ℕ → ℕ} {b t : ℝ} (hy : IsActualPeriod U S y b) {k : ℕ}
    (ht : k * b ≤ t) (hz : t - k * b ≤ a)
    (hb : 4 * t ≤ 1 + (2 * k - 1) * b) (hs : 2 * t ≤ 4 / 9 + (k + 1 / 2) * b) :
    P t ≤ k * b / 4 := by
  have hpos (i : ℕ) (hi : i ≤ k) : 0 ≤ t - i * b :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hy.pos.le).trans ht)
  have hpair (i : ℕ) (hi : i < k) :
      windowMass P b (t - i * b) +
        windowMass P b (t - ((k - 1 - i : ℕ) : ℝ) * b) ≤ b / 2 := by
    apply hc hy _ _ (hpos _ hi.le) (hpos _ (by omega)) <;>
      rw [T3.reversePair_sum hi] <;> linarith
  have hrev := Finset.sum_range_reflect (fun i : ℕ => windowMass P b (t - i * b)) k
  have hle := Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, hrev, sum_windowMass_range,
    profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hz,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  linarith

/-- Moving the period slightly above the minimum makes the residual
length strictly smaller than the period, even at integral ratios.
Both pair budgets then permit a trim of less than one quarter of
that length, contradicting equality at four ninths. -/
theorem ninths_tiny (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (hp : ∀ t : ℝ, a < t → 0 < P t) (ha : 0 < a) (hu : a < 1 / 18) : False := by
  have hpos : 0 < ⌈4 / 9 / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (4 / 9 / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / 9 / a)
  rw [hk, Nat.cast_succ] at hlow hhigh
  have hak := (div_le_iff₀ ha).mp hlow
  have hka := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  have hk' : 0 < (k : ℝ) := pos_of_mul_pos_left (by linarith : 0 < k * a) ha.le
  obtain ⟨y, b, hab, hb, hy⟩ := ninths_period D hp
    (lt_min ((lt_div_iff₀ hk').mpr (by linarith : a * k < 4 / 9)) hu)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb
  have hkb := (lt_div_iff₀ hk').mp h₁
  have hka' := mul_lt_mul_of_pos_left hab hk'
  let t := min (4 / 9) (min ((1 + (2 * k - 1) * b) / 4) ((4 / 9 + (k + 1 / 2) * b) / 2))
  have ht : (3 * (4 / 9) + k * b) / 4 < t := by
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨hts, hbound⟩ := le_min_iff.mp (le_refl t)
  obtain ⟨hleft, hright⟩ := le_min_iff.mp hbound
  have h := ninths_reverse D hc hy (k := k) (t := t) (by linarith) (by linarith)
    (by linarith) (by linarith)
  linarith [D.hm, profile_sub_le D.hP.toIsProfile hts]

/-- No positive minimum below two twenty-firsts can attain the quarter
bound at four ninths. -/
theorem ninths_small (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (hp : ∀ t : ℝ, a < t → 0 < P t) (ha : 0 < a) (hu : a < 2 / 21) : False := by
  rcases lt_or_ge a (1 / 18) with h | h
  · exact ninths_tiny D hc hp ha h
  exact ninths_small_mid D hc hp h hu

end Erdos361.Reciprocal
