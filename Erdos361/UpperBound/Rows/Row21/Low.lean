module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row 21 at small minima

At a positive scale `a` with `K = ⌊s/a⌋`, trim the top of the prefix through `s` by
`D = (2s - (K - 1) a - (1 + a)/3)₊ / 2` and pair the `K` windows below in reverse: every pair
has cutoff sum `min (s + a + r) ((1 + a)/3)` with `r = s - K a`, so the tripled-pair gate at
rate `4/11` gives `P(s) ≤ 2 K a / 11 + D` (`trimmed_profile_le`). This is at most `R(s)`
whenever `a ≤ (37 - 105 s)/215` or `a ≥ (210 s - 37)/(105 K - 110)`. The first holds for
`a ≤ 11/500` on all of `[3/10, 43/140]` (`θ(43/140) = 19/860 > 11/500`), which gives `low`.
Pairing the windows below the top window instead, with the top gate `z(s) ≤ a/3`, gives
`P(s) ≤ (6K + 5) a/33` (`topSeparate_profile_le`). For `11/500 ≤ a ≤ s/11` on `[3/10, 43/140]`
the two arrangements leave no gap (`lowEleven`). On the tenth wedge `s/11 ≤ a ≤ s/10` the
trimmed arrangement closes `a ≥ U_10(s)`, and below it the doubled pair `(s, s - 4a)`, the
tripled pairs `(s - ia, s - (10 - i) a)`, `i = 1, 2, 3`, and the pure-six gate at `s - 5a` and
`s - 6a` give `P(s) ≤ 43a/22` (`lowTen`). The zero scale and the tripled, top and doubled
gates enter as hypotheses.
-/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared

/-- **The tripled-pair gate** at the cutoff `s` on `[aLo, aHi]`: on multiples of 420, an excess
`R(s) < P(s)` caps two windows through `t ≤ u ≤ s` with `3(t + u) ≤ 1 + a` by `4a/11`, when
`t + u ≤ s + 2a` or `(1 - 3s)/5 ≤ a`. -/
def TripledGateOn (s aLo aHi : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    aLo ≤ a → a ≤ aHi → bound s < P s →
    ∀ t u, 0 ≤ t → t ≤ u → u ≤ s → 3 * (t + u) ≤ 1 + a →
      (t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) →
      windowMass P a t + windowMass P a u ≤ 4 / 11 * a

/-- The tripled-pair gate on a range holds on every subrange. -/
theorem TripledGateOn.mono {s aLo aHi bLo bHi : ℝ} (h : TripledGateOn s aLo aHi)
    (hlo : aLo ≤ bLo) (hhi : bHi ≤ aHi) : TripledGateOn s bLo bHi :=
  fun U S P a hP hclass ha₀ ha₁ => h U S P a hP hclass (hlo.trans ha₀) (ha₁.trans hhi)

/-- **The top gate** at the cutoff `s` on `[aLo, aHi]`: on multiples of 420 with `3s < 1 + a`, an
excess `R(s) < P(s)` caps the window through `s` by `a/3`. -/
def TopGateOn (s aLo aHi : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    aLo ≤ a → a ≤ aHi → bound s < P s → 3 * s < 1 + a → windowMass P a s ≤ a / 3

/-- The top gate on a range holds on every subrange. -/
theorem TopGateOn.mono {s aLo aHi bLo bHi : ℝ} (h : TopGateOn s aLo aHi) (hlo : aLo ≤ bLo)
    (hhi : bHi ≤ aHi) : TopGateOn s bLo bHi :=
  fun U S P a hP hclass ha₀ ha₁ => h U S P a hP hclass (hlo.trans ha₀) (ha₁.trans hhi)

/-- **The trimmed arrangement.** At a positive scale with `3s + 2a ≤ 1`, if every two windows
through `t ≤ u ≤ s` with `3(t + u) ≤ 1 + a` and `t + u ≤ s + 2a` carry at most `4a/11`, then
`P(s) ≤ 2 K a / 11 + D` with `K = ⌊s/a⌋` and `D = (2s - (K - 1) a - (1 + a)/3)₊ / 2`. -/
theorem trimmed_profile_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile l S P a) (ha : 0 < a) (hs₀ : 0 ≤ s)
    (hs : 3 * s + 2 * a ≤ 1)
    (hgate : ∀ t u, 0 ≤ t → t ≤ u → u ≤ s → 3 * (t + u) ≤ 1 + a → t + u ≤ s + 2 * a →
      windowMass P a t + windowMass P a u ≤ 4 / 11 * a) :
    P s ≤ 2 * ⌊s / a⌋₊ * a / 11 + max 0 ((2 * s - (⌊s / a⌋₊ - 1) * a - (1 + a) / 3) / 2) := by
  set K := ⌊s / a⌋₊
  set D := max 0 ((2 * s - (K - 1) * a - (1 + a) / 3) / 2)
  have hK₀ : (K : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs₀ ha.le))
  have hK₁ : s < ((K : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
  have hD₀ : 0 ≤ D := le_max_left _ _
  have hD₁ : (2 * s - (K - 1) * a - (1 + a) / 3) / 2 ≤ D := le_max_right _ _
  have hDr : D ≤ s - K * a := max_le (by linarith) (by linarith)
  have hpair := T5b.reversePairs_of_gate (P := P) (c := s - D) (ρ := 4 / 11) (K := K)
    (Q := fun x => 3 * x ≤ 1 + a ∧ x ≤ s + 2 * a) ha.le (by linarith)
    ⟨by linarith, by linarith⟩ fun t v ht hv htc hvc hQ => by
      rcases le_total t v with htv | hvt
      · exact hgate t v ht htv (by linarith) hQ.1 hQ.2
      · rw [add_comm]
        exact hgate v t hv hvt (by linarith) (by linarith [hQ.1]) (by linarith [hQ.2])
  have h := T5b.profile_le_of_reversePairs_trim hP hD₀ (by linarith) hpair
  linarith

/-- **The top-separate arrangement.** At a positive scale with `K = ⌊s/a⌋ ≥ 1` and
`3s + 2a ≤ 1`, if the window through `s` carries at most `a/3` and every two windows through
`t ≤ u ≤ s` with `3(t + u) ≤ 1 + a` and `t + u ≤ s + 2a` carry at most `4a/11`, then
`P(s) ≤ (6K + 5) a/33`. -/
theorem topSeparate_profile_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {K : ℕ} (hP : StandingProfile l S P a) (ha : 0 < a) (hK : 1 ≤ K)
    (hK₀ : (K : ℝ) * a ≤ s) (hK₁ : s < ((K : ℝ) + 1) * a) (hs : 3 * s + 2 * a ≤ 1)
    (htop : windowMass P a s ≤ a / 3)
    (hgate : ∀ t u, 0 ≤ t → t ≤ u → u ≤ s → 3 * (t + u) ≤ 1 + a → t + u ≤ s + 2 * a →
      windowMass P a t + windowMass P a u ≤ 4 / 11 * a) :
    P s ≤ (6 * K + 5) * a / 33 := by
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  push_cast at hK₀ hK₁ ⊢
  have hpair := T5b.reversePairs_of_gate (P := P) (c := s - a) (ρ := 4 / 11) (K := M)
    (Q := fun x => 3 * x ≤ 1 + a ∧ x ≤ s + 2 * a) ha.le (by linarith)
    ⟨by linarith, by linarith⟩ fun t v ht hv htc hvc hQ => by
      rcases le_total t v with htv | hvt
      · exact hgate t v ht htv (by linarith) hQ.1 hQ.2
      · rw [add_comm]
        exact hgate v t hv hvt (by linarith) (by linarith [hQ.1]) (by linarith [hQ.2])
  have h := T5b.profile_le_of_reversePairs hP (c := s - a) (K := M) (by linarith) hpair
  unfold windowMass at htop
  linarith

/-- **The small positive scales.** Given the tripled-pair gate up to `11/500`, the trimmed
arrangement excludes an excess `R(s) < P(s)` at every scale `0 < a ≤ 11/500` of a cutoff of
`[3/10, 43/140]`, on multiples of 420. -/
theorem low_profile_le {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 43 / 140)
    (htrip : TripledGateOn s 0 (11 / 500)) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a) (ha₁ : a ≤ 11 / 500) :
    P s ≤ bound s := by
  by_contra hex
  have hex : bound s < P s := not_le.mp hex
  have h := trimmed_profile_le hP ha (by linarith) (by linarith)
    fun t u ht htu hu hb hsum => htrip U S P a hP hclass ha.le ha₁ hex t u ht htu hu hb
      (Or.inl hsum)
  have hK₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hK₁ : s < ((⌊s / a⌋₊ : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
  have hle : 2 * ⌊s / a⌋₊ * a / 11 +
      max 0 ((2 * s - (⌊s / a⌋₊ - 1) * a - (1 + a) / 3) / 2) ≤ bound s := by
    unfold bound
    rcases le_total ((2 * s - (⌊s / a⌋₊ - 1) * a - (1 + a) / 3) / 2) 0 with hD | hD
    · rw [max_eq_left hD]
      linarith
    · rw [max_eq_right hD]
      linarith
  linarith

/-- **Row 21 at small minima.** Given the zero scale and the tripled-pair gate up to `11/500`,
on multiples of 420 every cutoff of `[3/10, 43/140]` has density at most `R(s)` at the scales
`0 ≤ a ≤ 11/500`. -/
theorem low {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 43 / 140)
    (hzero : ScaledPrefixBound 420 s (bound s) 0 0) (htrip : TripledGateOn s 0 (11 / 500)) :
    ScaledPrefixBound 420 s (bound s) 0 (11 / 500) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ _ ha₁ hex => ?_
  rcases ha₀.eq_or_lt with rfl | ha
  · exact hex.not_ge (hzero.profile_le hP hclass le_rfl le_rfl)
  exact hex.not_ge (low_profile_le hl hr htrip hP hclass ha ha₁)

/-- **Row 21 below the eleventh wedge.** Given the tripled-pair and top gates on
`[11/500, s/11]`, on multiples of 420 every cutoff of `[3/10, 43/140]` has density at most
`R(s)` at these scales, where `⌊s/a⌋ ∈ {11, 12, 13}`. The trimmed arrangement closes
`a ≥ U_K(s)` and the top-separate arrangement closes `a ≤ L_K(s)`. These ranges overlap
for each of the three values of `K`. -/
theorem lowEleven {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 43 / 140)
    (htrip : TripledGateOn s (11 / 500) (s / 11)) (htop : TopGateOn s (11 / 500) (s / 11)) :
    ScaledPrefixBound 420 s (bound s) (11 / 500) (s / 11) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have ha : 0 < a := by linarith
  have hgate := fun t u ht htu hu hb hsum =>
    htrip U S P a hP hclass ha₀ ha₁ hex t u ht htu hu hb (Or.inl hsum)
  have h2a := trimmed_profile_le hP ha (by linarith) (by linarith) hgate
  have hK₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hK₁ : s < ((⌊s / a⌋₊ : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
  have h11 : 11 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith)
  have h2b := topSeparate_profile_le hP ha (by omega) hK₀ hK₁ (by linarith)
    (htop U S P a hP hclass ha₀ ha₁ hex (by linarith)) hgate
  have h13 : ⌊s / a⌋₊ < 14 := Nat.floor_lt (by positivity) |>.mpr (by
    rw [div_lt_iff₀ ha]
    norm_num
    linarith)
  generalize ⌊s / a⌋₊ = K at h2a h2b hK₀ hK₁ h11 h13
  unfold bound at hex
  rcases le_total ((2 * s - ((K : ℝ) - 1) * a - (1 + a) / 3) / 2) 0 with hD | hD
  · rw [max_eq_left hD] at h2a
    linarith
  rw [max_eq_right hD] at h2a
  rcases (show K = 11 ∨ K = 12 ∨ K = 13 by omega) with rfl | rfl | rfl
  · push_cast at h2a h2b
    rcases le_total a ((210 * s - 37) / 1045) with hU | hU <;> linarith
  · push_cast at h2a h2b
    rcases le_total a ((210 * s - 37) / 1150) with hU | hU <;> linarith
  · push_cast at h2a h2b
    rcases le_total a ((210 * s - 37) / 1255) with hU | hU <;> linarith

/-- **Row 21 on the tenth wedge.** Given the doubled gate from `11/500` and the tripled-pair
gate on `[s/11, s/10]`, on multiples of 420 every cutoff of `[3/10, 7/23]` has density at most
`R(s)` at the scales `s/11 ≤ a ≤ s/10`. -/
theorem lowTen {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 7 / 23) (hdouble : DoubledGate (11 / 500))
    (htrip : TripledGateOn s (s / 11) (s / 10)) :
    ScaledPrefixBound 420 s (bound s) (s / 11) (s / 10) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have ha : 0 < a := by linarith
  have hgate := fun t u ht htu hu hb hsum =>
    htrip U S P a hP hclass ha₀ ha₁ hex t u ht htu hu hb (Or.inl hsum)
  rcases le_total a ((210 * s - 37) / 940) with hU | hU
  · -- Below `U_10`: the doubled, tripled and pure-six gates.
    have hpair := hdouble U S P a s hP hclass (by linarith) (by linarith) hl hr hex
    have hd := hpair s (s - 4 * a) (by linarith) hr (by linarith) (by linarith) (by linarith)
    have h19 := hgate (s - 9 * a) (s - a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have h28 := hgate (s - 8 * a) (s - 2 * a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have h37 := hgate (s - 7 * a) (s - 3 * a) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hP43 : 591 / 12320 < P (43 / 140) := by
      have := profile_monotone hP.toIsProfile (show s ≤ 43 / 140 by linarith)
      unfold bound at hex
      linarith
    have h5 := T5b.pureSixGate (t := s - 5 * a) hP hclass (by linarith) (by linarith) hP43
      (by linarith) (by linarith)
    have h6 := T5b.pureSixGate (t := s - 6 * a) hP hclass (by linarith) (by linarith) hP43
      (by linarith) (by linarith)
    have hzero : P (s - 9 * a - a) = 0 :=
      profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
    have k1 : P (s - a - a) = P (s - 2 * a) := by congr 1; ring
    have k2 : P (s - 2 * a - a) = P (s - 3 * a) := by congr 1; ring
    have k3 : P (s - 3 * a - a) = P (s - 4 * a) := by congr 1; ring
    have k4 : P (s - 4 * a - a) = P (s - 5 * a) := by congr 1; ring
    have k5 : P (s - 5 * a - a) = P (s - 6 * a) := by congr 1; ring
    have k6 : P (s - 6 * a - a) = P (s - 7 * a) := by congr 1; ring
    have k7 : P (s - 7 * a - a) = P (s - 8 * a) := by congr 1; ring
    have k8 : P (s - 8 * a - a) = P (s - 9 * a) := by congr 1; ring
    simp only [windowMass] at hd h19 h28 h37 h5 h6
    unfold bound at hex
    linarith
  · -- Above `U_10`: the trimmed arrangement, with `⌊s/a⌋ ∈ {10, 11}`.
    have h2a := trimmed_profile_le hP ha (by linarith) (by linarith) hgate
    have hK₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have hK₁ : s < ((⌊s / a⌋₊ : ℝ) + 1) * a :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
    have h10 : 10 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith)
    have h11 : ⌊s / a⌋₊ ≤ 11 := Nat.floor_le_of_le (by rw [div_le_iff₀ ha]; push_cast; linarith)
    generalize ⌊s / a⌋₊ = K at h2a hK₀ hK₁ h10 h11
    unfold bound at hex
    rcases le_total ((2 * s - ((K : ℝ) - 1) * a - (1 + a) / 3) / 2) 0 with hD | hD
    · rw [max_eq_left hD] at h2a
      linarith
    rw [max_eq_right hD] at h2a
    rcases (show K = 10 ∨ K = 11 by omega) with rfl | rfl
    · push_cast at h2a
      linarith
    · push_cast at h2a
      linarith

end Erdos361.Row21
