module

public import Erdos361.UpperBound.Rows.Row2.Reverse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The positive short scales of middle row 2

The sparse-prefix envelope and the tripled-pair gate enter as explicit inputs.
The reverse-window step covers the positive scales through `shortEnd`.
-/

@[expose] public section

open Filter

namespace Erdos361.Row2

open Shared

/-- The meeting point of the two reverse pairings and the six-cell calculation. -/
noncomputable def smallMeshStart : ℝ := 48698097134 / 4214561566985

/-- The prefix envelope yielded by the bounded-conductor argument. -/
noncomputable def sparseEnvelope (t : ℝ) : ℝ := t ^ 2 / (1 + t - t ^ 2 / 4)

/-- The sparse envelope on multiples of `4620`, assuming excess at the row cutoff. -/
def SparsePrefixGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ cutoff → bound < P cutoff →
    ∀ t : ℝ, 1 / 30 ≤ t → t ≤ cutoff → P t ≤ sparseEnvelope t

private theorem small_mesh {a : ℝ} (ha : smallMeshStart ≤ a) (hb : a ≤ shortEnd) :
    ∃ (k : ℕ) (d : ℝ) (twice : Bool),
      0 < k ∧ 0 ≤ d ∧ 0 ≤ cutoff - d - (k : ℝ) * a ∧
      3 * (2 * (cutoff - d) - ((k : ℝ) - 1) * a) ≤ 1 + a ∧
      cutoff - d - (k : ℝ) * a + (if twice then a else 0) ≤ 1 / 30 ∧
      (twice = true → cutoff - d - (k : ℝ) * a ≤ 2 * a) ∧
      d + (k : ℝ) * (3 / 16) * a + (if twice then 2 / 3719 else 4 / 3719) ≤ bound := by
  rcases le_or_gt a (11045 / 937188) with h₁ | h₁
  · refine ⟨24, 0, true, ?_⟩
    norm_num [smallMeshStart, cutoff, bound] at ha ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases le_or_gt a (1223 / 103180) with h₂ | h₂
  · refine ⟨23, cutoff - 1 / 6 - 67 * a / 6, false, ?_⟩
    norm_num [cutoff, bound]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases le_or_gt a (21866 / 1796277) with h₃ | h₃
  · refine ⟨23, 0, false, ?_⟩
    norm_num [cutoff, bound]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases le_or_gt a (22090 / 1796277) with h₄ | h₄
  · refine ⟨23, 0, true, ?_⟩
    norm_num [cutoff, bound]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases le_or_gt a (1223 / 98560) with h₅ | h₅
  · refine ⟨22, cutoff - 1 / 6 - 64 * a / 6, false, ?_⟩
    norm_num [cutoff, bound]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨22, 0, false, ?_⟩
    norm_num [shortEnd, cutoff, bound] at hb ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The six short-scale cells, conditional on the sparse and tripled-pair bounds. -/
theorem smallMeshRange (hsparse : SparsePrefixGate)
    (htripled : TripledWindowGate 0 shortEnd (3 / 8)) :
    ScaledPrefixBound 4620 cutoff bound smallMeshStart shortEnd := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS ha hlo hhi hex
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num [smallMeshStart]) hlo
  have hcut : a ≤ cutoff := hhi.trans (by norm_num [shortEnd, cutoff])
  have hfloor := hsparse U S P a hP hS ha hcut hex (1 / 30) le_rfl (by norm_num [cutoff])
  have hflat : P (1 / 30) ≤ 4 / 3719 := by norm_num [sparseEnvelope] at hfloor ⊢; exact hfloor
  have hgate := htripled U S P a hP hS hapos ha hhi hex
  obtain ⟨k, d, twice, hk, hd, hq, hbudget, hshift, htwo, hfinal⟩ := small_mesh hlo hhi
  let q := cutoff - d - (k : ℝ) * a
  have hrev := reverse_windowMass hk ha (sub_le_self cutoff hd)
    (show 0 ≤ cutoff - d - ((k : ℝ) - 1) * a by nlinarith)
    hbudget hgate
  have hshell := profile_sub_le hP.toIsProfile (sub_le_self cutoff hd)
  have hqcap : P q ≤ (if twice then 2 / 3719 else 4 / 3719) := by
    cases twice
    · have hshift' : q ≤ (1 / 30 : ℝ) := by simpa [q] using hshift
      exact (profile_monotone hP.toIsProfile hshift').trans hflat
    · have hshift' : q + a ≤ (1 / 30 : ℝ) := by simpa [q] using hshift
      have hfirst := htwo rfl
      have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (q - a)
        (by dsimp [q]; linarith)
      have hperiod := minimumPeriod hP (hS.mono fun _ hn => hn.2) hapos
      have hmono := (windowMassBounds U S P _ a hP.toIsProfile hperiod).1
        (show q ≤ q + a by linarith)
      have hprefix := (profile_monotone hP.toIsProfile hshift').trans hflat
      rw [windowMass, windowMass, add_sub_cancel_right, hzero, sub_zero] at hmono
      change P q ≤ 2 / 3719
      linarith
  change P (cutoff - d) - P q ≤ _ at hrev
  linarith

/-- The positive scales up to the six-cell calculation, conditional on the two short-scale gates. -/
theorem smallPositive_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hsparse : SparsePrefixGate) (htripled : TripledWindowGate 0 shortEnd (3 / 8))
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (ha₀ : a ≤ smallMeshStart) : P cutoff ≤ bound := by
  by_contra hn
  have hex := lt_of_not_ge hn
  have hs : smallMeshStart ≤ shortEnd := by norm_num [smallMeshStart, shortEnd]
  have hac : a ≤ cutoff := ha₀.trans (by norm_num [smallMeshStart, cutoff])
  have hgate := htripled U S P a hP hS ha ha.le (ha₀.trans hs) hex
  let t : ℝ := 1 / 3 - cutoff
  let T := 2 * cutoff - 1 / 3 + 2 * a / 3
  let K := ⌈T / a⌉₊
  let k : ℝ := K
  let r := k * a - T
  let d := (a - r) / 2
  have hT : 0 ≤ T := by dsimp [T]; norm_num [cutoff]; linarith
  have hK : 2 ≤ K := by
    have hneeded : (1 : ℝ) < T / a := by
      rw [lt_div_iff₀ ha]
      dsimp [T]
      norm_num [smallMeshStart, cutoff] at ha₀ ⊢
      linarith
    have hceil : T / a ≤ (K : ℝ) := Nat.le_ceil _
    have hstrict : (1 : ℝ) < (K : ℝ) := hneeded.trans_le hceil
    exact_mod_cast hstrict
  have hr : 0 ≤ r := by
    have hceil : T / a ≤ k := Nat.le_ceil _
    dsimp [r]
    linarith [(div_le_iff₀ ha).mp hceil]
  have hra : r < a := by
    have hceil : k < T / a + 1 := Nat.ceil_lt_add_one (div_nonneg hT ha.le)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ ha] at hceil
    dsimp [r]
    linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hrEq : k * a = T + r := by dsimp [r]; ring
  have hkone : ((K - 1 : ℕ) : ℝ) = k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hsmall : 5 * a / 3 ≤ t := by
    dsimp [t]
    norm_num [smallMeshStart, cutoff] at ha₀ ⊢
    linarith
  have hq₁ : cutoff - k * a = t - 2 * a / 3 - r := by dsimp [t, T] at hrEq ⊢; linarith
  have hq₂ : cutoff - d - (k - 1) * a = t - a / 6 - r / 2 := by
    dsimp [t, T, d] at hrEq ⊢
    linarith
  have h₁ := reverse_windowMass (k := K) (u := cutoff) (by omega) ha.le le_rfl
    (show 0 ≤ cutoff - (k - 1) * a by linarith)
    (show 3 * (2 * cutoff - (k - 1) * a) ≤ 1 + a by dsimp [T] at hrEq; linarith)
    hgate
  have h₂ := reverse_windowMass (k := K - 1) (u := cutoff - d) (by omega) ha.le
    (sub_le_self _ hd)
    (by rw [hkone]; linarith)
    (by rw [hkone]; dsimp [d, T] at hrEq ⊢; linarith)
    hgate
  change P cutoff - P (cutoff - k * a) ≤ k * (3 / 8 / 2) * a at h₁
  rw [hkone] at h₂
  have hres := hsparse U S P a hP hS ha.le hac hex t (by norm_num [t, cutoff])
    (by norm_num [t, cutoff])
  have hp₁ := profile_monotone hP.toIsProfile (show cutoff - k * a ≤ t by linarith)
  have hp₂ := profile_monotone hP.toIsProfile (show cutoff - d - (k - 1) * a ≤ t by linarith)
  have hstrip := profile_sub_le hP.toIsProfile (sub_le_self cutoff hd)
  have hu : P cutoff ≤ sparseEnvelope t + (3 / 16) * (T + (5 / 8) * a) := by
    rcases le_or_gt r (5 / 8 * a) with h | h
    · nlinarith
    · dsimp [d] at hstrip
      nlinarith
  have hnum : sparseEnvelope t + (3 / 16) * (T + (5 / 8) * a) ≤ bound := by
    dsimp [t, T]
    norm_num [cutoff, bound, sparseEnvelope, smallMeshStart] at ha₀ ⊢
    linarith
  exact (not_lt_of_ge (hu.trans hnum)) hex

end Erdos361.Row2
