module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.JoinStrips
public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A4 on the wedge: donors of product at least four

Work at `u = 59/140`, `B = 1/10` on multiples of 420 with excess, on the wedge
`7/60 ≤ a ≤ 23/196`. A donor of type `(d, j)` with `d j ≥ 4` packs into `4 p ≤ w ≤ W`, so the
join shell has vacancy `L < W/4 - c₀ < (u - t)/3`. The shell gap leaves no member of scale in
`(r + 2L, q - 2L)`, and the donor clipped at `v = r + 2L` keeps the mass `p' ≥ p - 2L`, which
the recovery bound raises above `c₀`. Then `w' < 4 p'`, and each of the five clipped types
straddles `n` with at most two words: `8 D'_n` for `(1,1)` and `(2,1)`, `8 D'_n` and
`6 D'_n + β_n` for `(1,2)`, `6 D'_n + β_n` and `7 D'_n` for `(1,3)`, and `4 D'_n` shifted by a
shell member of class `n - 4 x_n` modulo 3 for `(3,1)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Mass recovery on the wedge.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420
with excess and `7/60 ≤ a ≤ 23/196`, let the join shell have vacancy `0 ≤ L < W/4 - c₀` and let
the clip at `v = r + 2L` keep the mass `P(v) = P(q - 2L)` above `2 c₀ - W/4`. If the clipped top
has scale `a + w ≤ v` and `P(a + w) = P(v)`, then `P(v) > c₀ = 1/84`. The argument is that of
`clippedMass_recovery`, except that for a clipped top below `r` the window `P(σ - Y)` of the
last triple is also bounded by `P(a + w)`. Near `a = 7/60` the first bound alone exceeds `B`. -/
theorem clippedMass_recovery_wedge (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a) (ha₂ : a ≤ 23 / 196) {L v w : ℝ}
    (hL0 : 0 ≤ L) (hLW : L < (1 - 7 * a) / 12 - 1 / 84) (hvdef : v = 1 - 2 * (59 / 140) + 2 * L)
    (hPv : P v = P ((1 - 4 * a) / 3 - 2 * L)) (hPv' : 2 / 84 - (1 - 7 * a) / 12 < P v)
    (hwv : w ≤ v - a) (htopS : ∀ᶠ n in U, (prefixMembers (S n) ⌊v * n⌋₊).sup id ∈ S n)
    (htop : Tendsto (fun n => (((prefixMembers (S n) ⌊v * n⌋₊).sup id : ℕ) : ℝ) / n) U
      (𝓝 (a + w)))
    (hPtop : P (a + w) = P v) : 1 / 84 < P v := by
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha₀), hl (eventually_gt_atTop 0)]
      with n hn hn0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    exact leastPositive_mem_of_pos (by exact_mod_cast (div_pos_iff_of_pos_right hnr).mp hn)
  by_contra! hle
  -- A member of scale `Y ∈ [2a + 3L, K]` is a period through `(1 + Y)/3` with `P` at most
  -- `P(v) ≤ c₀` below it, so `P(σ) ≤ c₀ + σ - 1/3 = B`.
  have hno (y : ℕ → ℕ) (Y : ℝ) (hy : ∀ᶠ n in U, y n ∈ S n)
      (hyY : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y)) (h₁ : 2 * a + 3 * L ≤ Y)
      (h₂ : Y ≤ 37 / 140) : False := by
    have htri := pureTriple U S P a y Y ((1 + Y) / 3) hP h420 ⟨hy, hyY, by linarith⟩
      (by linarith) (by linarith) (by linarith)
    rw [windowMass] at htri
    have h₃ := profile_monotone hP.toIsProfile
      (show (1 + Y) / 3 - Y ≤ (1 - 4 * a) / 3 - 2 * L by linarith)
    have h₄ := profile_sub_le hP.toIsProfile (show (1 + Y) / 3 ≤ 59 / 140 by linarith)
    linarith
  -- So no member has scale in `(a + 3L/2, K - a)`: its double or its sum with `x_n` would.
  have hconst := (exclusion U S P (a + 3 * L / 2) (37 / 140 - a) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzζ => by
      exfalso
      rcases le_or_gt ζ (37 / 280) with h | h
      · exact hno (fun n => 2 * z n) (2 * ζ) (hz.mono fun n hn => by
          rw [two_mul]; exact (S n).add_mem hn hn)
          ((hzζ.const_mul 2).congr fun n => by push_cast; ring) (by linarith) (by linarith)
      · exact hno (fun n => leastPositive (S n) + z n) (a + ζ)
          ((hx.and hz).mono fun n hn => (S n).add_mem hn.1 hn.2)
          ((hP.scale.add hzζ).congr fun n => by push_cast; ring) (by linarith)
          (by linarith)).2
  have hPa := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hgapL := profile_sub_le hP.toIsProfile (show a ≤ a + 3 * L / 2 by linarith)
  have hPK := hP.toIsProfile.eq_of_const (show a + 3 * L / 2 < 37 / 140 - a by linarith)
    hconst (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  -- The clipped top `β' = a + w` lies above `K - a`, by at least `P(v) - 3L/2`.
  have hβK : 37 / 140 - a < a + w := by
    by_contra! h
    have := profile_monotone hP.toIsProfile h
    linarith
  have hβm := profile_sub_le hP.toIsProfile hβK.le
  -- The pure triple through `σ` with period `x_n + β'_n` of scale `Y = 2a + w`.
  have htri := pureTriple U S P a
    (fun n => leastPositive (S n) + (prefixMembers (S n) ⌊v * n⌋₊).sup id) (a + (a + w))
    (59 / 140) hP h420 ⟨(hx.and htopS).mono fun n hn => (S n).add_mem hn.1 hn.2,
      (hP.scale.add htop).congr fun n => by push_cast; ring, by linarith⟩ (by linarith)
    (by linarith) (by linarith)
  rw [windowMass] at htri
  rcases le_or_gt (11 / 70) (a + w) with h | h
  · have := profile_monotone hP.toIsProfile
      (show 59 / 140 - (a + (a + w)) ≤ 37 / 140 - a by linarith)
    linarith
  · -- The window `P(σ - Y)` is at most both `3L/2 + (σ - Y) - (K - a)` and
    -- `P(q - 2L) = P(a + w) ≤ 3L/2 + (a + w) - (K - a)`.
    have := profile_sub_le hP.toIsProfile
      (show 37 / 140 - a ≤ 59 / 140 - (a + (a + w)) by linarith)
    have hu := profile_monotone hP.toIsProfile
      (show 59 / 140 - (a + (a + w)) ≤ (1 - 4 * a) / 3 - 2 * L by linarith)
    linarith

/-- **Excluding products of at least four.** At `σ = 59/140`, `B = 1/10` on eventual multiples
of 420 with excess and `7/60 ≤ a ≤ 23/196`, the donor has no type `(d, j)` with `d j ≥ 4`. -/
theorem not_donorType_productFour_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {d j : ℕ}
    (hdj : 4 ≤ d * j) : ¬ DonorType U S d j := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hpack, -, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  have hdj' : (4 : ℝ) ≤ d * j := by exact_mod_cast hdj
  have hpack4 := (mul_le_mul_of_nonneg_right hdj' hp₀.le).trans hpack
  -- The donor maximum `b_n`, a member of scale `β`.
  have hb : ∀ᶠ n in U, (donor (S n) n).sup id ∈ S n :=
    (donor_extrema (donorCard_tendsto hP ha₀ (by linarith)) hp₀).mono fun _ h =>
      (Finset.mem_filter.mp h.2.1).2
  -- The join shell `(t n, u n]`, with members of class `n - 4 x_n` modulo 3.
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  obtain ⟨-, hgap⟩ := shellGap U S P a _ _ _ _ hP hT hE hts
  set L := (59 / 140 - t) - P (59 / 140) + P t with hLdef
  obtain ⟨z₃, ζ₃, hz₃, hz₃ζ, hζ₃t, hζ₃u⟩ := exists_shell_residue (m := 3) hP hT hE hts
    (fun n => (n : ZMod 3) - 4 * (leastPositive (S n) : ZMod 3)) (by push_cast; linarith)
  -- The clip at `v = r + 2L`, below the gap `(v, q - 2L)`.
  set v := 1 - 2 * (59 / 140) + 2 * L with hvdef
  have hvq : v < 1 - 2 * t - 2 * L := by linarith
  have hconst := (exclusion U S P v (1 - 2 * t - 2 * L) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzζ => absurd ⟨h₁, h₂⟩ (hgap z ζ hz hzζ)).2
  have hPv := hP.toIsProfile.eq_of_const hvq hconst (Set.left_mem_Icc.mpr hvq.le)
    (Set.right_mem_Icc.mpr hvq.le)
  have hq2 : 1 - 2 * t - 2 * L = (1 - 4 * a) / 3 - 2 * L := by rw [htdef]; ring
  rw [hq2] at hPv
  have hlip := profile_sub_le hP.toIsProfile (show (1 - 4 * a) / 3 - 2 * L ≤ (1 - 4 * a) / 3 by
    linarith)
  have hmono := profile_monotone hP.toIsProfile (show v ≤ (1 - 4 * a) / 3 by linarith)
  have hp'pos : 0 < P v := by linarith
  obtain ⟨w, d', j', ρ, -, hwv, hd', hj', hlow, hup, hρ, hblock, htopS, htop, hPtop⟩ :=
    shortDonor_levBlock_top hP (by linarith) hp'pos
  clear_value L v t
  have hrec : 1 / 84 < P v := clippedMass_recovery_wedge hP h420 hB ha₁ ha₂ hL0
    (by linarith) hvdef hPv (by linarith) hwv htopS htop hPtop
  clear htopS htop hPtop
  -- The clipped type has `d' j' ≤ 3`.
  have hdj3 : d' * j' ≤ 3 := by
    by_contra hcon
    have h4 : (4 : ℝ) ≤ d' * j' := by exact_mod_cast (by omega : 4 ≤ d' * j')
    have := mul_le_mul_of_nonneg_right h4 hp'pos.le
    linarith
  have hd3 : d' ≤ 3 := le_trans (Nat.le_mul_of_pos_right d' hj') hdj3
  have hj3 : j' ≤ 3 := le_trans (Nat.le_mul_of_pos_left j' hd') hdj3
  have hn2 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr (dvd_trans (by norm_num) hn)
  have h0 : ∀ᶠ n in U, (fun _ => 0) n ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h0lim : Tendsto (fun n : ℕ => (((fun _ => 0) n : ℕ) : ℝ) / n) U (𝓝 0) := by
    simp
  -- The words: `h D'_n + g_n` on the class of `n`.
  have hword (h : ℕ) (hh : 2 * j' ≤ h) {g : ℕ → ℕ} {γ : ℝ} (hg : ∀ᶠ n in U, g n ∈ S n)
      (hgγ : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 γ))
      (hres : ∀ᶠ n : ℕ in U, (n : ZMod d') = h * ρ + g n)
      (hα : 0 < h * a + 2 * j' * w - j' * (j' + 1) * d' * P v) :
      1 ≤ h * a + 2 * j' * w - j' * (j' + 1) * d' * P v + γ ∨
        h * a + (h - 2 * j') * w + j' * (j' + 1) * d' * P v + γ ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
    exact one_le_or_le_one_of_shifted_block hP hg hgγ hres hα hA hZ hfill
  have hsub (x y : ZMod 1) : x = y := Subsingleton.elim x y
  interval_cases d' <;> interval_cases j' <;> try omega
  · -- `(1,1)`: the word `8 D'_n`.
    norm_num at hlow hup
    have h8 := hword 8 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h8
    rcases h8 with h8 | h8 <;> linarith
  · -- `(1,2)`: the words `8 D'_n` and `6 D'_n + b_n`.
    norm_num at hlow hup
    have h8 := hword 8 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    have h6 := hword 6 (by norm_num) hb hβ (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h8 h6
    rcases h8 with h8 | h8 <;> rcases h6 with h6 | h6 <;> linarith
  · -- `(1,3)`: the words `6 D'_n + b_n` and `7 D'_n`.
    norm_num at hlow hup
    have h6 := hword 6 (by norm_num) hb hβ (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    have h7 := hword 7 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h6 h7
    rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7 <;> linarith
  · -- `(2,1)`: the even word `8 D'_n`.
    norm_num at hlow hup
    have h8 := hword 8 (by norm_num) h0 h0lim (hn2.mono fun n hn => by
      rw [hn, show ((8 : ℕ) : ZMod 2) = 0 by decide]; simp) (by push_cast; linarith)
    norm_num at h8
    rcases h8 with h8 | h8 <;> linarith
  · -- `(3,1)`: the word `4 D'_n` shifted by a shell member of class `n - 4 x_n`.
    norm_num at hlow hup
    have h4 := hword 4 (by norm_num) (hz₃.mono fun _ h => h.1) hz₃ζ
      ((hρ.and hz₃).mono fun n hn => by rw [hn.2.2, ← hn.1]; push_cast; ring)
      (by push_cast; linarith)
    norm_num at h4
    rcases h4 with h4 | h4 <;> linarith

end Erdos361.A4
