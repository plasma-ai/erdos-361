module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row24UpperPacking.PeriodRanks
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row24.Receiver
import Erdos361.UpperBound.Rows.Row0.PrimeConductor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Actual-period cap on the Row 24 upper ramp -/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Erdos361.Row24

open Shared Certificates.Row24UpperPacking

/-- An actual period in the generator interval caps pairs with cutoffs up to the ramp cutoff. -/
theorem upperPacking_periodCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (ha : 2 / 21 ≤ a) (hex : (5 * s - 1) / 11 < P s) (hy : IsActualPeriod U S y Y)
    (hβ : (24 * s - 7) / 33 ≤ Y) (_hYB : Y ≤ (5 * s - 1) / 11) :
    WindowPairCapUpTo P Y s := by
  have hYa : 2 / 21 ≤ Y := by linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := h420.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n := h420.mono fun _ => (by decide : 105 ∣ 420).trans
  have key {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := 1 / 2 - Y) hP hEven hy
      (by linarith) hex _ hu huv (by linarith)
    intro x z e b A B L R _ _ _ he hOdd hb₀ hA₀ hAB _ hrank _ _ hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hmiss105 : ¬ e ∣ 105 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (h105.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
    have htail' : ∀ c ∈ A + B, LabelTail U S e c (17 / 42) := by
      intro c hc
      exact Row0.labelTail_mono (by linarith) (htail c hc)
    by_cases h199 : e ≤ 199
    · have he9 : 9 ≤ e := by
        by_contra! h
        interval_cases e <;> first | exact hmiss105 (by decide) | norm_num [Nat.odd_iff] at hOdd
      obtain ⟨i, rfl, hq, hrep, hpair, hceil⟩ :=
        periodBoundedRanks he9 h199 hOdd hmiss105 hs₀ hs₁
      apply profile_le_of_halfSupport_boundedRankCaps hP (by linarith) (by linarith) ha
        (by linarith) (by norm_num) (by linarith) hb h105 (A + B) hT₀ hrank htail' i.arity hq hrep hpair
      intro ν hν
      unfold boundedRankReceiverEnvelope
      apply (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr
      simpa only [mul_comm] using hceil ν hν
    · have he201 : 201 ≤ e := by
        obtain ⟨k, hk⟩ := hOdd
        omega
      exact profile_le_of_halfSupport_largeRankCap hP (by linarith) (by linarith) ha
        (by norm_num) (by linarith) (by norm_num) (by linarith) (by decide) he201 (by decide)
        hOdd hb h105 (A + B) hT₀ hrank htail' (periodLargeRanks hs₀ hs₁)
  intro u v hu _ hv _ hbud
  rcases le_total u v with huv | hvu
  · exact key hu huv hbud
  · rw [add_comm]
    exact key hv hvu (by linarith)

end Erdos361.Row24
