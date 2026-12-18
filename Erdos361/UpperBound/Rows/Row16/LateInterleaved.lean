module

public import Erdos361.UpperBound.Rows.Row16.LateInterleavedWitness
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row16.G15Main
import Erdos361.UpperBound.Rows.Row16.G15Shifted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interleaved windows and the translated donor on the late upper strip -/

@[expose] public section

open Filter

namespace Erdos361.Row16

private theorem late_period_mul {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (k : ℕ) (hk : 0 < k) :
    IsActualPeriod U S (fun n => k * leastPositive (S n)) ((k : ℝ) * a) := by
  have hp := leastPositive_actualPeriod hP ha
  refine ⟨hp.mem.mono (fun n hn => by simpa [nsmul_eq_mul] using (S n).nsmul_mem hn k), ?_,
    mul_pos (Nat.cast_pos.mpr hk) ha⟩
  simpa only [Nat.cast_mul, mul_div_assoc] using hp.tendsto.const_mul (k : ℝ)

/-- The two actual periods bound the top mass after counting each segment
twice. The retained cutoff and both pair budgets may lie on their boundaries. -/
theorem late_interleaved_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60) (ha₀ : 0 < a) (ha₁ : a ≤ 17 / 200)
    (hex : lateRamp s < P s) (W : UpperInterleavedWitness s a) :
    P s ≤ ((W.p + W.q : ℕ) : ℝ) * a / 4 + P (lateRetained s a W.p W.q) := by
  let p := W.p
  let q := W.q
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast W.p_le_q
  have hq : 0 < q := W.p_pos.trans_le W.p_le_q
  have hpY : 0 ≤ (p : ℝ) * a := by positivity
  have hqY : 0 ≤ (q : ℝ) * a := by positivity
  have horder := mul_le_mul_of_nonneg_right hpq ha₀.le
  have hA : 0 ≤ s - ((p : ℝ) + q) * a := by
    simpa only [lateRetained, Nat.cast_add, p, q] using W.retained_nonneg
  have hB : 4 * s - 1 - ((p : ℝ) + q) * a ≤ (p : ℝ) * a := by
    simpa only [lateResidue, Nat.cast_add, p, q] using W.doubled_budget
  have hH : 4 * s - 1 - ((p : ℝ) + q) * a ≤ (p : ℝ) * a / 2 + W.extra * a := by
    simpa only [lateResidue, Nat.cast_add, p, q] using W.tail_budget
  have hz (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : 0 ≤ u) (hus : u ≤ s)
      (hbudget : 2 * (u + s) ≤ 1 + (k : ℝ) * a)
      (hheight : u + s - 3 * ((k : ℝ) * a) / 2 ≤ 1 - 2 * s + W.extra * a) :
      windowMass P ((k : ℝ) * a) u + windowMass P ((k : ℝ) * a) s ≤ (k : ℝ) * a / 2 := by
    have hkP := late_period_mul hP ha₀ k hk
    rcases W.mode with hzero | ⟨hslack, ha⟩
    · rw [hzero, zero_mul, add_zero] at hheight
      exact halfPairCap hP h60 (by linarith only [hs₀]) hs₁ hkP hu hus hbudget hheight hex
    · rw [hslack] at hheight
      exact halfPairCap_slack hP h60 hs₀ hs₁ ha ha₁ hkP hu hus hbudget
        (by linarith only [hheight]) hex
  have h₁ := hz p W.p_pos (s - (q : ℝ) * a) (by linarith only [hA, hpY])
    (by linarith only [hqY]) (by linarith only [hB, horder]) (by linarith only [hH])
  have h₂ := hz q hq (s - (p : ℝ) * a) (by linarith only [hA, hqY])
    (by linarith only [hpY]) (by linarith only [hB]) (by linarith only [hH, horder])
  have hsum :
      windowMass P ((p : ℝ) * a) (s - (q : ℝ) * a) + windowMass P ((p : ℝ) * a) s +
        (windowMass P ((q : ℝ) * a) (s - (p : ℝ) * a) + windowMass P ((q : ℝ) * a) s) =
        2 * (P s - P (lateRetained s a p q)) := by
    unfold windowMass lateRetained
    push_cast
    rw [show s - (q : ℝ) * a - (p : ℝ) * a = s - ((p : ℝ) + q) * a by ring,
      show s - (p : ℝ) * a - (q : ℝ) * a = s - ((p : ℝ) + q) * a by ring]
    ring
  change P s ≤ ((p + q : ℕ) : ℝ) * a / 4 + P (lateRetained s a p q)
  push_cast
  linarith only [hsum, h₁, h₂]

/-- The short retained prefix forces the step and the Lev parameter to be one.
Its sixteenfold interval then straddles the omitted target. -/
theorem late_interleaved_sixteenfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hA : 0 ≤ s - 4 * a) (hT : 0 ≤ lateRamp s - a)
    (hspan : s - 2 * lateRamp s ≤ 3 * a)
    (hleft : 8 * a ≤ 1 - 2 * s + 2 * lateRamp s) (hright : 1 ≤ 16 * lateRamp s) :
    P (s - 4 * a) ≤ lateRamp s - a := by
  by_contra! h
  obtain ⟨D⟩ := A10.exists_prefixDonor hP hA (hT.trans_lt h)
  have hdk : D.d * D.k = 1 := by
    have hf : 1 ≤ D.d * D.k := Nat.mul_pos D.d_pos D.k_pos
    by_contra hneq
    have hprod : (2 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 2 ≤ D.d * D.k by omega)
    have hsize := mul_le_mul_of_nonneg_right hprod (hT.trans h.le)
    have hpack := D.span
    have hmax := D.b_le
    linarith only [hsize, hpack, hmax, hspan, h]
  have hd : D.d = 1 := Nat.dvd_one.mp ⟨D.k, hdk.symm⟩
  have hk : D.k = 1 := by simpa [hd] using hdk
  have hL : D.left 16 < 1 := by
    have hmax := D.b_le
    unfold A10.PrefixDonor.left
    norm_num [hd, hk]
    linarith only [hmax, hleft, h]
  have hR : 1 < D.right 16 := by
    have hsize := D.span
    norm_num [hd, hk] at hsize
    unfold A10.PrefixDonor.right
    norm_num [hd, hk]
    linarith only [hsize, hright, h]
  exact (D.no_straddle_of_dvd hP (h := 16) (by simp [hk]) (by simp [hd])
    (Eventually.of_forall fun _ => by simp [hd])) ⟨hL, hR⟩

/-- Each certified closed interleaved region excludes strict profile excess
once the retained-prefix bound is available. -/
theorem late_interleaved_profile_of_witness {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60) (ha₀ : (2 / 3) * (1 / 3 - s) ≤ a)
    (ha₁ : a ≤ 17 / 200) (W : UpperInterleavedWitness s a)
    (hretain : lateRamp s < P s → ∀ A, 0 ≤ A → A ≤ 1 / 5 →
      P A ≤ max (g15PrefixCap A) (A / 16)) :
    P s ≤ lateRamp s := by
  by_contra! hex
  have ha : 0 < a := by linarith only [hs₁, ha₀]
  let A := lateRetained s a W.p W.q
  let T := lateAllowance s a W.p W.q
  have hA : 0 ≤ A := W.retained_nonneg
  have htrim := late_interleaved_trim hP h60 hs₀ hs₁ ha ha₁ hex W
  have hex' : T < P A := by
    dsimp [T, lateAllowance]
    change P s ≤ ((W.p + W.q : ℕ) : ℝ) * a / 4 + P A at htrim
    linarith only [htrim, hex]
  have hfinish := W.finish
  change (0 ≤ T ∧ A - a ≤ T) ∨ (A ≤ 1 / 5 ∧ A ≤ 16 * T ∧ g15PrefixCap A ≤ T) ∨
    (W.p + W.q = 4 ∧ 0 ≤ T ∧ s - 2 * lateRamp s ≤ 3 * a ∧
      8 * a ≤ 1 - 2 * s + 2 * lateRamp s ∧ 1 ≤ 16 * lateRamp s) at hfinish
  rcases hfinish with ⟨hT, hpacking⟩ | ⟨hA₁, hcost, hcap⟩ | ⟨hK, hT, hW, hleft, hright⟩
  · by_cases hle : A ≤ a
    · have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale A hle
      linarith only [hz, hT, hex']
    · have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
      have hm := Shared.profile_sub_le hP.toIsProfile (le_of_not_ge hle)
      linarith only [hz, hpacking, hm, hex']
  · have hm := (hretain hex A hA hA₁).trans (max_le hcap (by linarith only [hcost]))
    exact hex'.not_ge hm
  · have hAeq : A = s - 4 * a := by norm_num [A, lateRetained, hK]
    have hTeq : T = lateRamp s - a := by norm_num [T, lateAllowance, hK]
    rw [hAeq, hTeq] at hex'
    exact hex'.not_ge (late_interleaved_sixteenfold hP (hAeq ▸ hA) (hTeq ▸ hT) hW hleft hright)

end Erdos361.Row16
