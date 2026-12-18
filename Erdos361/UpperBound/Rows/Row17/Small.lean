module

public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.UpperBound.Rows.Row13.Deletion
import Erdos361.UpperBound.Rows.Row17.Dense
import Erdos361.UpperBound.Rows.Row17.Rank
import Erdos361.UpperBound.Rows.Row17.RankProfile
import Erdos361.UpperBound.Rows.Row17.Saturated
import Mathlib.Tactic.Linarith

/-! # The short-minimum bound for Row 17 -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row17

/-- The sparse retained prefix and saturated quotient comparisons bound the
short positive minimum scales. -/
theorem small_profile_pos {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 0 < a) (ha₁ : a ≤ 1 / 10)
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) : P s ≤ bound s := by
  by_contra! hex
  have hprefix := sparse_prefix hP h60 ha.le hs₀ hs₁ hex
  have hpair : ShortReversePair P a s := by
    by_cases hsmall : a ≤ 1 / 24
    · by_cases hlow : s ≤ 3 / 8
      · exact reversePair_nearest_lower ha hsmall hs₀ hlow hprefix hex
      · exact reversePair_nearest_upper hP ha hsmall (le_of_not_ge hlow) hs₁ hprefix hex
    · exact reversePair_shifted hP (le_of_not_ge hsmall) ha₁ hs₀ hs₁ hprefix hex
  obtain ⟨e, b, C, he, ho, hn, _, hC₀, hC, hmiss, hb, htail⟩ :=
    shortReversePair_tail hP h60 ha hpair
  by_cases hlarge : 11 ≤ e
  · obtain ⟨m, z, hm, hz, hpack⟩ := exists_rankCosts_of_halfTails hP h60 ha.le
      (by omega) (by linarith only [hs₀]) hs₁ hb hC₀ hC hmiss htail
    exact hex.not_ge (rank_bound hlarge ho hn hm hs₀ hs₁ hz hpack)
  · have hsmall : e = 7 ∨ e = 9 := by obtain ⟨k, hk⟩ := ho; omega
    have htail' (c : ZMod e) (hc : c ∈ C) : LabelTail U S e c (1 / 2) := by
      intro ε hε
      filter_upwards [htail c hc ε hε] with n hn
      intro x hx hcut
      have hscale : (11 / 24 : ℝ) + ε ≤ 1 / 2 + ε := by linarith
      exact hn x hx ((mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n)).trans hcut)
    exact hex.not_ge (saturated_small_order_profile hP h60 (by linarith only [hs₀])
      (by linarith only [hs₁]) hsmall hb hC₀ hC hmiss htail')

/-- Deleting an arbitrarily short initial interval also gives the bound at zero scale. -/
theorem small_scaled {s : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) :
    ScaledPrefixBound 60 s (bound s) 0 (1 / 10) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha _ ha₁ hex
  have h60 := hS.mono fun _ hn => hn.1
  rcases eq_or_lt_of_le ha with heq | hpos
  · subst a
    let η := min (1 / 24) ((P s - bound s) / 2)
    have hη : 0 < η := lt_min (by norm_num) (by linarith only [hex])
    have hη' : η ≤ 1 / 10 := (min_le_left _ _).trans (by norm_num)
    have hηcost : η ≤ (P s - bound s) / 2 := min_le_right _ _
    obtain ⟨S', P', hP', _, hcost⟩ :=
      exists_deletedProfile hP (hS.mono fun _ hn => hn.2) hη
    have hbound := small_profile_pos hP' h60 hη hη' hs₀ hs₁
    linarith only [hcost s, hbound, hηcost, hex]
  · exact hex.not_ge (small_profile_pos hP h60 hpos ha₁ hs₀ hs₁)

end Erdos361.Row17
