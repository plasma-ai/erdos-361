module

public import Erdos361.UpperBound.Rows.Row26.ShiftedPeak
public import Erdos361.UpperBound.Rows.Row26.TripledGate

import Erdos361.UpperBound.Rows.Row13.Deletion
import Erdos361.UpperBound.Rows.Row26.Widths
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the small and shifted minimum scales

Below `A_s = (1 - 3s)/5`, the `K = ⌊s/a⌋` complete windows through `s` pair in reverse with
common sum `2s - (K - 1) a ≤ min (s + 2a) ((1 + a)/3)`, so the small-minimum tripled gate
gives `P(s) ≤ K θ a ≤ s θ ≤ R13(s)` with `θ = 24/133`. A zero scale is deleted to a small
positive one (`exists_deletedProfile`). From `A_s` to `A = 133/5720`, either `K + 1` untrimmed
windows or `K` windows through `s - d` with `d = (s - 1/6 - (3K - 2) a/6)_+` pair within
budget, and the tripled gate gives the shifted allocation, whose peak is at most `R13(s)`
(`shifted_peak`). The reverse pairing is the shared `T5b.profile_le_of_reversePairs` with
`T5b.reversePairs_of_gate`, and the width comparisons are `coreWidths_small` and
`coreWidths_shifted`.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row26

open Shared

private theorem floor_window {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    (⌊s / a⌋₊ : ℝ) * a ≤ s ∧ s < (⌊s / a⌋₊ + 1) * a := by
  refine ⟨?_, ?_⟩
  · have h := Nat.floor_le (div_nonneg hs ha.le)
    rwa [le_div_iff₀ ha] at h
  · have h := Nat.lt_floor_add_one (s / a)
    rwa [div_lt_iff₀ ha] at h

/-- At a positive scale below `A_s`, strict excess at `s` is impossible. -/
private theorem small_false {sLo sHi : ℝ}
    (hwidths : CoreWidths sLo sHi (fun _ => 0) fun s => (1 - 3 * s) / 5)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (hleft : sLo ≤ s) (hright : s ≤ sHi)
    (ha : 0 < a) (haA : a ≤ (1 - 3 * s) / 5)
    (hex : bound s < P s) : False := by
  obtain ⟨hKs, hsK⟩ := floor_window (by linarith : (0 : ℝ) ≤ s) ha
  set K : ℕ := ⌊s / a⌋₊
  have h := T5b.profile_le_of_reversePairs hP hsK.le
    (T5b.reversePairs_of_gate (Q := fun T => T ≤ s + 2 * a ∧ 3 * T ≤ 1 + a) ha.le (by linarith)
      ⟨by linarith, by linarith⟩ fun t v ht hv hts hvs hQ =>
        smallTripledGate hwidths hP hclass hs₀ hs₁ hleft hright ha haA hex ht hts hv hvs hQ.1 hQ.2)
  have hb : s * (24 / 133) ≤ bound s := by
    unfold bound
    linarith
  linarith

/-- The small minimum scales follow from the width comparison at the listed keys. -/
theorem smallMinimum_of_widths {s sLo sHi : ℝ}
    (hwidths : CoreWidths sLo sHi (fun _ => 0) fun s => (1 - 3 * s) / 5)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (hleft : sLo ≤ s) (hright : s ≤ sHi) :
    ScaledPrefixBound 4620 s (bound s) 0 ((1 - 3 * s) / 5) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ _ haA hex => ?_
  rcases ha₀.lt_or_eq with ha | rfl
  · exact small_false hwidths hP hclass hs₀ hs₁ hleft hright ha haA hex
  have hε : 0 < min ((1 - 3 * s) / 5) ((P s - bound s) / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨S', P', hP', hmin', hle⟩ := exists_deletedProfile hP (hclass.mono fun _ h => h.2) hε
  refine small_false hwidths hP' ((hclass.and hmin').mono fun _ h => ⟨h.1.1, h.2⟩) hs₀ hs₁ hleft hright
    hε (min_le_left _ _) ?_
  have h₁ := hle s
  have h₂ := min_le_right ((1 - 3 * s) / 5) ((P s - bound s) / 2)
  linarith

/-- **Small minima**: on `[0, A_s]`. -/
theorem smallMinimum {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) 0 ((1 - 3 * s) / 5) :=
  smallMinimum_of_widths coreWidths_small hs₀ (by linarith) hs₀ hs₁

/-- **Small minima right of `7/23`**. -/
theorem smallMinimum_right {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ScaledPrefixBound 4620 s (bound s) 0 ((1 - 3 * s) / 5) :=
  smallMinimum_of_widths coreWidths_small_right (by linarith) hs₁ hs₀ hs₁

/-- Bound the prefix by reverse pairing, with a second allocation after trimming. -/
theorem shiftedAllocation_of_gate {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hs : 0 ≤ s) (ha : 0 < a) (hbudget : 3 * s + 2 * a ≤ 1)
    (hgate : ∀ t v : ℝ, 0 ≤ t → t ≤ s → 0 ≤ v → v ≤ s → 3 * (t + v) ≤ 1 + a →
      windowMass P a t + windowMass P a v ≤ 48 / 133 * a) :
    P s ≤ min ((⌊s / a⌋₊ + 1) * (24 / 133) * a)
      (⌊s / a⌋₊ * (24 / 133) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) := by
  obtain ⟨hKs, hsK⟩ := floor_window hs ha
  set K : ℕ := ⌊s / a⌋₊
  change (K : ℝ) * a ≤ s at hKs
  change s < ((K : ℝ) + 1) * a at hsK
  have hpair (c : ℝ) (hcs : c ≤ s) (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) (htc : t ≤ c) (hvc : v ≤ c)
      (hQ : 3 * (t + v) ≤ 1 + a) : windowMass P a t + windowMass P a v ≤ 48 / 133 * a :=
    hgate t v ht (htc.trans hcs) hv (hvc.trans hcs) hQ
  refine le_min ?_ ?_
  · have h := T5b.profile_le_of_reversePairs (K := K + 1) (c := s) hP
      (by push_cast; linarith only [ha, hsK])
      (T5b.reversePairs_of_gate (Q := fun T => 3 * T ≤ 1 + a) ha.le
        (by push_cast; linarith only [hKs]) (by push_cast; linarith only [hbudget, hsK])
        (hpair s le_rfl))
    push_cast at h
    linarith
  · set d := max 0 (s - 1 / 6 - (3 * K - 2) * a / 6)
    have hd₀ : 0 ≤ d := le_max_left _ _
    have hd : s - 1 / 6 - (3 * K - 2) * a / 6 ≤ d := le_max_right _ _
    have hds : d ≤ s - ((K : ℝ) - 1) * a :=
      max_le (by linarith only [ha, hKs]) (by linarith only [ha, hKs, hbudget])
    have h := T5b.profile_le_of_reversePairs (K := K) (c := s - d) hP (by linarith only [hd₀, hsK])
      (T5b.reversePairs_of_gate (Q := fun T => 3 * T ≤ 1 + a) ha.le
        (by linarith only [hds]) (by linarith only [hd]) (hpair (s - d) (by linarith only [hd₀])))
    have hsub := profile_sub_le hP.toIsProfile (show s - d ≤ s by linarith)
    linarith

/-- The shifted allocation from `A_s` to `7/250`. -/
theorem shiftedAllocation {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hs₀ : 133 / 440 ≤ s)
    (hs₁ : s ≤ 7 / 23) (hlo : (1 - 3 * s) / 5 ≤ a) (hhi : a ≤ 7 / 250) (hex : bound s < P s) :
    P s ≤ min ((⌊s / a⌋₊ + 1) * (24 / 133) * a)
      (⌊s / a⌋₊ * (24 / 133) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) := by
  refine shiftedAllocation_of_gate hP (by linarith) (by linarith) (by linarith) ?_
  intro t v ht hts hv hvs hb
  exact tripledGate coreWidths_shifted hs₀ hs₁ U S P a hP hclass hlo hhi hex
    t v ht hts hv hvs (by exact_mod_cast hb)

/-- **The shifted reverse pairing**: on `[A_s, A]`. -/
theorem shiftedReverse {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) ((1 - 3 * s) / 5) (133 / 5720) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ hlo hhi hex => ?_
  have ha : 0 < a := lt_of_lt_of_le (by linarith) hlo
  have h := shiftedAllocation hP hclass hs₀ hs₁ hlo (hhi.trans (by norm_num)) hex
  exact hex.not_ge (h.trans (shifted_peak hs₀ (by linarith) ha hhi))

/-- The tripled pair comparison from `A_s` to `7/250` right of `7/23`. -/
theorem tripledGate_right {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    PairGate4620On s ((1 - 3 * s) / 5) (7 / 250) s 3 (48 / 133) := by
  intro U S P a hP hclass hlo hhi hex t v ht hts hv hvs hb
  have ha : 0 < a := by linarith
  have hbase : (133 / 440 : ℝ) ≤ s := by linarith
  have hb' : (3 : ℝ) * (t + v) ≤ 1 + a := by exact_mod_cast hb
  rcases le_total t v with h | h
  · exact tripled_cap coreWidths_shifted_right hP hclass hbase hs₁ hs₀ hs₁ ha hlo hhi
      (by norm_num) hex ht h hvs hb' (Or.inr hlo)
  · rw [add_comm]
    exact tripled_cap coreWidths_shifted_right hP hclass hbase hs₁ hs₀ hs₁ ha hlo hhi
      (by norm_num) hex hv h hts (by linarith only [hb']) (Or.inr hlo)

/-- The shifted allocation from `A_s` to `7/250` right of `7/23`. -/
theorem shiftedAllocation_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 11 / 36) (hlo : (1 - 3 * s) / 5 ≤ a) (hhi : a ≤ 7 / 250) (hex : bound s < P s) :
    P s ≤ min ((⌊s / a⌋₊ + 1) * (24 / 133) * a)
      (⌊s / a⌋₊ * (24 / 133) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) := by
  refine shiftedAllocation_of_gate hP (by linarith) (by linarith) (by linarith) ?_
  intro t v ht hts hv hvs hb
  exact tripledGate_right hs₀ hs₁ U S P a hP hclass hlo hhi hex t v ht hts hv hvs
    (by exact_mod_cast hb)

/-- The shifted reverse pairing right of `7/23`, through the start of the box cover. -/
theorem shiftedReverse_right {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ScaledPrefixBound 4620 s (bound s) ((1 - 3 * s) / 5) (133 / 5720) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ hlo hhi hex => ?_
  have h := shiftedAllocation_right hP hclass hs₀ hs₁ hlo (hhi.trans (by norm_num)) hex
  exact hex.not_ge (h.trans (shifted_peak (by linarith) hs₁ (by linarith) hhi))

/-- The rectangle cases whose score is still excessive after the shifted comparison. -/
def LeftRectangleCases (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    133 / 5720 ≤ a → a ≤ 39 / 1000 → bound s < P s →
    (a ≤ 7 / 250 → bound s <
      min ((⌊s / a⌋₊ + 1) * (24 / 133) * a)
        (⌊s / a⌋₊ * (24 / 133) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6))) →
    False

/-- Below `7/250`, the shifted comparison also applies in the rectangles. -/
theorem leftRectangles_of_cases {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hcases : LeftRectangleCases s) : ScaledPrefixBound 4620 s (bound s) (133 / 5720) (39 / 1000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  refine hcases U S P a hP hclass ha₀ ha₁ hex fun ha₂ => ?_
  exact hex.trans_le (shiftedAllocation hP hclass hs₀ hs₁ (by linarith) ha₂ hex)

/-- **The low scales**: the small minima, the shifted reverse pairing
and the rectangles from `A` to `1/25` cover `[0, 1/25]`. -/
theorem low {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hrect : ScaledPrefixBound 4620 s (bound s) (133 / 5720) (1 / 25)) :
    ScaledPrefixBound 4620 s (bound s) 0 (1 / 25) := by
  refine ScaledPrefixBound.of_cover fun a ha₀ ha => ?_
  by_cases h₁ : a ≤ (1 - 3 * s) / 5
  · exact ⟨0, _, by linarith, h₁, smallMinimum hs₀ hs₁⟩
  by_cases h₂ : a ≤ 133 / 5720
  · exact ⟨_, _, by linarith, h₂, shiftedReverse hs₀ hs₁⟩
  exact ⟨_, _, by linarith, ha, hrect⟩

end Erdos361.Row26
