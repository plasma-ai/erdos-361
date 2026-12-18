module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Donor
import Erdos361.UpperBound.Rows.Row18.MixedCaps
import Erdos361.UpperBound.Rows.Row18.Sixfold
import Erdos361.UpperBound.Rows.Row18.Terminal
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Fivefold gap and the reflected third multiple at equality -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

set_option maxHeartbeats 800000 in
theorem quarter_bridge_five {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hhi : s < 4 / 9)
    (hR : P s = s / 4) (ha₁ : 3 * s / 10 < a) (ha₂ : 1 - 2 * s < a) (ha₃ : a < (4 - 3 * s) / 20)
    (hp : s / 3 - a < P (s - 2 * a))
    (hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a)
    (hbc : b ≤ s - 2 * a) (hwLo : 2 * P (s - 2 * a) ≤ b - a)
    (hwLim : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hyev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hfill : ∀ lo hi : ℝ, 5 * a + 4 * (b - a) - 6 * P (s - 2 * a) < lo →
      hi < 5 * a + (b - a) + 6 * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    False := by
  have ha : 0 < a := by linarith
  have hxP := leastPositive_actualPeriod hP ha
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  have h3 := hzero (s - 2 * a - a) (by linarith)
  -- The doubled top through `v = 1 - 2s + a` carries at most one period.
  have hcap : 2 * (P s - P (s - a)) + (P (1 - 2 * s + a) - P (1 - 2 * s + a - a)) ≤ a := by
    by_contra! hΔ
    obtain ⟨e, q, he8, hq1, hq3, hz, hEp⟩ := twoTop_short hP h210 ha (v := 1 - 2 * s + a)
      (by linarith) (by linarith) (by linarith) (by linarith) hΔ
    set Δ := 2 * (P s - P (s - a)) + (P (1 - 2 * s + a) - P (1 - 2 * s + a - a)) - a with hΔdef
    have heΔ := mul_nonneg (show (0 : ℝ) ≤ e by linarith) (show 0 ≤ Δ by linarith)
    have hM := mul_le_mul_of_nonneg_left (max_le (show (0 : ℝ) ≤ s - 3 * a by linarith)
      (show s - 2 * a - (1 - (2 * s + (1 - 2 * s + a)) + 2 * a + e * Δ) ≤ s - 3 * a by linarith))
      (show (0 : ℝ) ≤ q - 1 by linarith)
    have h₁ := congrArg (fun x : ℝ => (e : ℝ) * x) hR
    have h₂ := mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith)
      (show 0 ≤ a - 6 * (s / 3 - a) by linarith)
    have h₃ := mul_nonneg (show (0 : ℝ) ≤ e + 1 - 3 * q by linarith)
      (show 0 ≤ s / 3 - a by linarith)
    have h₄ := mul_nonneg (show (0 : ℝ) ≤ e - 8 by linarith) (show 0 ≤ s / 3 - a by linarith)
    have h₅ := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 2 * e by linarith)
    rcases hq1.eq_or_lt with h | h
    · rw [← h] at hEp
      rw [sub_self, zero_mul] at hEp
      linarith [mul_le_mul_of_nonneg_right he8 (show 0 ≤ P (s - 2 * a) by linarith)]
    · have h₆ := mul_pos (sub_pos.mpr h) (show 0 < a - 6 * (s / 3 - a) by linarith)
      linarith
  rw [show 1 - 2 * s + a - a = 1 - 2 * s by ring, hzero (1 - 2 * s) (by linarith), sub_zero]
    at hcap
  -- The fivefold gap `(I_l, I_u)` holds `v`.
  have hgap := T3.gap_of_fill hP (d := 1) (k := 5) (h := 1) (ρ := 0) (by linarith)
    (fun lo hi h₁ h₂ => (hfill lo hi h₁ h₂).mono fun n hn z _ => hn z)
    (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
  have hgap' (lo hi : ℝ) (h₁ : 1 - 5 * a - (b - a) - 6 * P (s - 2 * a) < lo)
      (h₂ : hi < 1 - 5 * a - 4 * (b - a) + 6 * P (s - 2 * a)) :=
    hgap lo hi (by push_cast; linarith) (by push_cast; linarith)
  have hv0 : 0 ≤ 1 - 2 * s + a := by linarith
  rcases le_or_gt (s - a) (1 - 5 * a - 4 * (b - a) + 6 * P (s - 2 * a)) with hIu | hIu
  · -- The gap reaches `s - a`, so the shell above `v` is empty.
    have hflat := T3.profile_eq_of_gap hP hv0 (show 1 - 2 * s + a ≤ s - a by linarith)
      fun lo hi h₁ h₂ => hgap' lo hi (by linarith) (by linarith)
    linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = 1 - 5 * a - 4 * (b - a) + 6 * P (s - 2 * a) := ⟨_, rfl⟩
  rw [← hI] at hIu
  have hflat := T3.profile_eq_of_gap hP hv0 (show 1 - 2 * s + a ≤ I by linarith)
    fun lo hi h₁ h₂ => hgap' lo hi (by linarith) (by linarith)
  have h3m : 3 * P s ≤ 2 * a + 2 * P (s - 2 * a) + (P (s - a) - P I) := by linarith
  -- No member `3x + o` has `o/n` strictly between `L` and `T`.
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 * (b - a) - 8 * P (s - 2 * a) - (1 - 13 * s / 6) -
      11 * (s / 3 - a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 - 13 * s / 6) + 5 * (s / 3 - a) - 4 * P (s - 2 * a) :=
    ⟨_, rfl⟩
  have hband (lo hi : ℝ) (hlo : L < lo) (hhi : hi < T) : ∀ᶠ n in U, ∀ o : ℕ,
      3 * leastPositive (S n) + o ∈ S n → lo * n ≤ o → (o : ℝ) ≤ hi * n → False := by
    classical
    by_contra hcon
    have hev : ∀ᶠ n in U, ∃ o : ℕ, 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧
        (o : ℝ) ≤ hi * n := by
      filter_upwards [Ultrafilter.eventually_not.mpr hcon] with n hn
      by_contra hno
      exact hn fun o h₁ h₂ h₃ => hno ⟨o, h₁, h₂, h₃⟩
    have hchoice (n : ℕ) : ∃ o : ℕ, (∃ o : ℕ, 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧
        (o : ℝ) ≤ hi * n) → 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧
        (o : ℝ) ≤ hi * n := by
      by_cases h : ∃ o : ℕ, 3 * leastPositive (S n) + o ∈ S n ∧ lo * n ≤ o ∧ (o : ℝ) ≤ hi * n
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose o ho using hchoice
    replace ho := hev.mono ho
    obtain ⟨γ, hγlo, hγhi, hγ⟩ := Shared.boundedTendsto U (fun n => (o n : ℝ) / n) lo hi (by
      filter_upwards [ho, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      exact ⟨(le_div_iff₀ hn').mpr hn.2.1, (div_le_iff₀ hn').mpr hn.2.2⟩)
    have hg : Tendsto (fun n => ((3 * leastPositive (S n) + o n : ℕ) : ℝ) / n) U
        (𝓝 (3 * a + γ)) := by
      refine ((hP.scale.const_mul 3).add hγ).congr fun n => ?_
      push_cast
      ring
    have hrefl := T3.shell_le_of_reflect_mem hP (y := fun n => 3 * leastPositive (S n) + o n)
      (s := s - a) (δ := s - a - I) (ho.mono fun n hn => hn.1) hg (by linarith) (by linarith)
    rw [sub_sub_cancel] at hrefl
    have hmx : max (s - a - (1 - (3 * a + γ)) / 2) ((1 - (3 * a + γ)) / 2 - (s - a) + (s - a - I))
        < 3 * (s / 4) - 2 * a - 2 * P (s - 2 * a) := max_lt (by linarith) (by linarith)
    linarith
  -- The members `3x` and `2x + y` lie outside the band, so `0 ≤ L` and `T ≤ w`.
  have hL0 : 0 ≤ L := by
    by_contra! hL0
    obtain ⟨n, hn, hxS, hn0⟩ := ((hband (L / 2) (T / 2) (by linarith) (by linarith)).and
      (hxP.mem.and (hP.le_atTop (eventually_gt_atTop 0)))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine hn 0 ?_ (by push_cast; nlinarith) (by push_cast; nlinarith)
    rw [add_zero, show 3 * leastPositive (S n) = leastPositive (S n) +
      (leastPositive (S n) + leastPositive (S n)) by ring]
    exact (S n).add_mem hxS ((S n).add_mem hxS hxS)
  have hTw : T ≤ b - a := by
    by_contra! hTw
    have hwin := hwLim.eventually (Ioo_mem_nhds (show (L + (b - a)) / 2 < b - a by linarith)
      (show b - a < (b - a + T) / 2 by linarith))
    obtain ⟨n, hn, hw, hy, hxS, hn0⟩ := ((hband ((L + (b - a)) / 2) ((b - a + T) / 2)
      (by linarith) (by linarith)).and (hwin.and (hyev.and (hxP.mem.and
      (hP.le_atTop (eventually_gt_atTop 0)))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxy := (Finset.mem_Icc.mp (hy.2 hy.1)).1
    refine hn (y n - leastPositive (S n)) ?_ ((le_div_iff₀ hn').mp hw.1.le)
      ((div_le_iff₀ hn').mp hw.2.le)
    rw [show 3 * leastPositive (S n) + (y n - leastPositive (S n)) =
      y n + (leastPositive (S n) + leastPositive (S n)) by omega]
    exact (S n).add_mem (mem_prefixMembers.mp hy.1).2 ((S n).add_mem hxS hxS)
  -- The pairing count inside the band.
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 1000) ((T - L) / 4) := ⟨_, rfl⟩
  have hη₁ : η ≤ 1 / 1000 := hη ▸ min_le_left _ _
  have hη₂ : η ≤ (T - L) / 4 := hη ▸ min_le_right _ _
  have hη₀ : 0 < η := hη ▸ lt_min (by norm_num) (by linarith)
  have hpair := T3.profile_le_of_band hP ha (c := s - 2 * a) (lo := L + η) (hi := T - η)
    (by linarith) (by linarith) (by linarith) hwLim (hyev.mono fun n hn => hn.2)
    (hband (L + η) (T - η) (by linarith) (by linarith))
  linarith

end Erdos361.Reciprocal
