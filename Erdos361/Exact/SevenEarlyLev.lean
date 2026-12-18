module

public import Erdos361.Exact.SevenEarlyData
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Translated Lev tests on the order-seven ramp below eight twenty-sevenths

For minima at least 99/1000, the prefix has step times parameter
at most three. The fivefold and sixfold tests leave only the
unit lattice with parameter three.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Strict growth of the ramp forces the prefix to reach the cutoff. -/
private theorem seven_early_top (D : SevenEarlyData U S P a s)
    (F : A10.PrefixDonor U S P a s) : F.b = s := by
  let t := max F.b (31 / 120)
  have hbt : F.b ≤ t := le_max_left _ _
  have ht : 31 / 120 ≤ t := le_max_right _ _
  have ht' : t ≤ 19 / 60 := max_le (by linarith [F.b_le, D.hu]) (by norm_num)
  have hcap := (Row16.scaled_all ht ht').profile_le D.hP (D.hd.and D.hx) D.ha (F.b_ge.trans hbt)
  have hmass := Shared.profile_monotone D.hP.toIsProfile hbt
  have hle : s ≤ t := by linarith [F.mass_eq, D.hm]
  exact le_antisymm F.b_le ((le_max_iff.mp hle).resolve_right D.hl.not_ge)

/-- In the last surviving triangle the sixfold left endpoint is
at least one and the prefix has room for three times its mass. -/
theorem seven_early_lev (D : SevenEarlyData U S P a s) (ha : 99 / 1000 ≤ a) (hb : a ≤ 1 / 7) :
    5 / 18 ≤ s ∧ a ≤ s - 3 * ((2 * s - 1 / 6) / 7) := by
  have hl := D.hl
  have hu := D.hu
  have hm := D.hm
  have hp : 0 < P s := by linarith
  obtain ⟨F, hw⟩ := A10.exists_prefixDonor_with_span D.hP (by linarith) hp
  have htop := seven_early_top D F
  have hspan := F.span
  have hdk : F.d * F.k ≤ 3 := by
    by_contra! h
    have hprod : (4 : ℝ) ≤ F.d * (F.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd := F.d_pos
  have hk := F.k_pos
  have hd₃ := (Nat.le_mul_of_pos_right F.d hk).trans hdk
  have hk₃ := (Nat.le_mul_of_pos_left F.k hd).trans hdk
  have hd₆ : F.d ∣ 6 := by
    rcases (show F.d = 1 ∨ F.d = 2 ∨ F.d = 3 by omega) with h | h | h <;> simp [h]
  have hdiv : ∀ᶠ n in U, F.d ∣ n :=
    D.hd.mono fun _ hn => hd₆.trans ((by decide : 6 ∣ 60).trans hn)
  have h₆ := F.no_straddle_of_dvd D.hP (h := 6) (by omega) hd₆ hdiv
  by_cases hd₁ : F.d = 1
  · rcases (show F.k = 1 ∨ F.k = 2 ∨ F.k = 3 by omega) with h | h | h
    · norm_num [hd₁, h] at hw
      linarith
    · have h₅ := F.no_straddle_of_dvd D.hP (h := 5) (by omega) (by simp [hd₁]) hdiv
      have hr : F.right 5 ≤ 1 := le_of_not_gt fun hr => h₅ ⟨by
        norm_num [A10.PrefixDonor.left, hd₁, h]
        linarith, hr⟩
      exfalso
      apply h₆
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd₁, h] at hr ⊢
      constructor <;> linarith
    · have hc : 1 ≤ F.left 6 := le_of_not_gt fun hc => h₆ ⟨hc, by
        norm_num [A10.PrefixDonor.right, hd₁, h]
        linarith⟩
      norm_num [A10.PrefixDonor.left, hd₁, h] at hc hspan
      constructor <;> linarith
  · have hd₂ : 2 ≤ F.d := by omega
    have hk₁ : F.k = 1 := by
      have := Nat.mul_le_mul_right F.k hd₂
      omega
    have hmul := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ F.d by exact_mod_cast hd₂) hp.le
    exfalso
    apply h₆
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hk₁]
    constructor <;> linarith

/-- Uniform upper bound on the minimum for the two-window tests. -/
theorem seven_early_lev_bound (D : SevenEarlyData U S P a s) (hb : a ≤ 1 / 7) :
    a ≤ 7 / 60 := by
  rcases le_total (99 / 1000) a with ha | ha
  · linarith [(seven_early_lev D ha hb).2, D.hu]
  · linarith

/-- The minimum is strictly below twice the mass unless the cutoff
and minimum take the unique boundary values. -/
theorem seven_early_lev_exception (D : SevenEarlyData U S P a s)
    (ha : 99 / 1000 ≤ a) (hb : a ≤ 1 / 7) :
    a < 2 * ((2 * s - 1 / 6) / 7) ∨ (s = 5 / 18 ∧ a = 1 / 9) := by
  obtain ⟨hs, hpack⟩ := seven_early_lev D ha hb
  rcases lt_or_ge a (2 * ((2 * s - 1 / 6) / 7)) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
