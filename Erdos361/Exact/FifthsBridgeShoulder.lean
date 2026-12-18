module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public import Erdos361.Exact.FifthsBridgeStrips
import Erdos361.UpperBound.Anchors.A4.WedgeShoulder

/-! # The shortened donor of parameter three -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A4

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxHeartbeats 1500000 in
theorem fifths_bridge_shoulder (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : P (59 / 140) = 1 / 10) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a < 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 3 := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := fifths_bridge_join_entry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, hhi, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  push_cast at hlo hhi
  have h7 := sevenfold_le hP ha₀ (by linarith) hp₀ hType hβ
  have ha₂ : a ≤ 23 / 196 := by linarith
  obtain ⟨lo, f, p', d', j', ρ, hf, hp', hd', hj', hlow, hup, hloLim, hρ, hblock⟩ :=
    exists_shoulder hP ha₁ ha₂ hβ (by linarith) (by linarith)
  -- The join shell's members: an even one, and one of class `n - 4 min D'_n` modulo 3.
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  obtain ⟨y, ζ, hy, hyζ, hζt, hζu⟩ := exists_shell_residue (m := 2) hP hT hE hts
    (fun _ => 0) (by push_cast; linarith)
  obtain ⟨z, ξ, hz, hzξ, hξt, hξu⟩ := exists_shell_residue (m := 3) hP hT hE hts
    (fun n => (n : ZMod 3) - 4 * (lo n : ZMod 3)) (by push_cast; linarith)
  set p := P ((1 - 4 * a) / 3)
  -- The shoulder's type has `d' j' ≤ 3`.
  have hp'pos : 0 < p' := by linarith
  have hdj3 : d' * j' ≤ 3 := by
    by_contra hcon
    have h4 : (4 : ℝ) ≤ d' * j' := by exact_mod_cast (by omega : 4 ≤ d' * j')
    have := mul_le_mul_of_nonneg_right h4 hp'pos.le
    linarith
  have hd3 : d' ≤ 3 := le_trans (Nat.le_mul_of_pos_right d' hj') hdj3
  have hj3 : j' ≤ 3 := le_trans (Nat.le_mul_of_pos_left j' hd') hdj3
  have hn2 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr (dvd_trans (by norm_num) hn)
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n :=
    (donor_extrema (donorCard_tendsto hP ha₀ (by linarith)) hp₀).mono fun _ h =>
      (Finset.mem_filter.mp h.1).2
  have h0 : ∀ᶠ n in U, (fun _ => 0) n ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h0lim : Tendsto (fun n : ℕ => (((fun _ => 0) n : ℕ) : ℝ) / n) U (𝓝 0) := by
    simp
  -- The words: `h D'_n + g_n` on the class of `n`.
  have hword (h : ℕ) (hh : 2 * j' ≤ h) {g : ℕ → ℕ} {γ : ℝ} (hg : ∀ᶠ n in U, g n ∈ S n)
      (hgγ : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 γ))
      (hres : ∀ᶠ n : ℕ in U, (n : ZMod d') = h * ρ + g n)
      (hα : 0 < h * f + 2 * j' * (β - f) - j' * (j' + 1) * d' * p') :
      1 ≤ h * f + 2 * j' * (β - f) - j' * (j' + 1) * d' * p' + γ ∨
        h * f + (h - 2 * j') * (β - f) + j' * (j' + 1) * d' * p' + γ ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
    exact one_le_or_le_one_of_shifted_block hP hg hgγ hres hα hA hZ hfill
  have hsub (x y : ZMod 1) : x = y := Subsingleton.elim x y
  interval_cases d' <;> interval_cases j' <;> try omega
  · -- `(1,1)`: the word `6 D'_n + x_n`.
    norm_num at hlow hup
    have h6 := hword 6 (by norm_num) hx hP.scale (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h6
    rcases h6 with h6 | h6 <;> linarith
  · -- `(1,2)`: the word `7 D'_n`.
    norm_num at hlow hup
    have h7' := hword 7 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h7'
    rcases h7' with h7' | h7' <;> linarith
  · -- `(1,3)`: the word `7 D'_n`.
    norm_num at hlow hup
    have h7' := hword 7 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h7'
    rcases h7' with h7' | h7' <;> linarith
  · -- `(2,1)`: the word `4 D'_n` shifted by an even shell member.
    norm_num at hlow hup
    have h4 := hword 4 (by norm_num) (hy.mono fun _ h => h.1) hyζ
      ((hn2.and hy).mono fun n hn => by
        rw [hn.1, hn.2.2, show ((4 : ℕ) : ZMod 2) = 0 by decide]; simp)
      (by push_cast; linarith)
    norm_num at h4
    rcases h4 with h4 | h4 <;> linarith
  · -- `(3,1)`: the word `4 D'_n` shifted by a shell member of class `n - 4 min D'_n`.
    norm_num at hlow hup
    have h4 := hword 4 (by norm_num) (hz.mono fun _ h => h.1) hzξ
      ((hρ.and hz).mono fun n hn => by rw [hn.2.2, ← hn.1]; push_cast; ring)
      (by push_cast; linarith)
    norm_num at h4
    rcases h4 with h4 | h4 <;> linarith

end Erdos361.Reciprocal
