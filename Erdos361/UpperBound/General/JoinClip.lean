module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinStrips
public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The clipped donor at the join

A donor of product four packs into `4 p ≤ w ≤ W`, so its mass is at most `W/4` and the join
shell `(t n, u n]` has vacancy `L < W/4 - 1/84`. Below a third of the shell's length, the shell
has members of every residue modulo 2 and modulo 3. The shell gap leaves no members of scale in
`(r + 2L, q - 2L)`, so the clipped donor `S_n ∩ [1, (r + 2L) n]` keeps mass `p' ≥ p - 2L`. The
recovery bound raises this to `p' > c₀` through two pure triples, so the span is below `4 p'`.
The five possible clipped types each straddle `n` with a word shifted by `0`, by the donor
maximum or by a shell member. The argument does not use the original type beyond `d j = 4`, so
it excludes `(1,4)` and `(2,2)` on `[23/196, 6/49]`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Shell members of each residue.** If the shell `(T n, E n]` of limiting cutoffs
`t < σ` has vacancy `(σ - t) - P(σ) + P(t)` below `(σ - t)/m`, then for any residues
`c n` modulo `m` it has members `z n ∈ S n` of residue `c n`, with scales tending to some
`ζ ∈ [t, σ]`. -/
theorem exists_shell_residue (hP : StandingProfile U S P a) {T E : ℕ → ℕ} {t σ : ℝ}
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 σ)) (hts : t < σ) {m : ℕ} [NeZero m]
    (c : ℕ → ZMod m) (hL : (σ - t) - P σ + P t < (σ - t) / m) :
    ∃ (z : ℕ → ℕ) (ζ : ℝ), (∀ᶠ n in U, z n ∈ S n ∧ (z n : ZMod m) = c n) ∧
      Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) ∧ t ≤ ζ ∧ ζ ≤ σ := by
  classical
  have hl := hP.le_atTop
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have hTE : ∀ᶠ n in U, T n ≤ E n := by
    filter_upwards [hT.eventually_lt hE hts, hl (eventually_gt_atTop 0)] with n h hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast ((div_lt_div_iff_of_pos_right hnr).mp h).le
  have hex : ∀ᶠ n in U, ∃ z, z ∈ S n ∧ T n < z ∧ z ≤ E n ∧ (z : ZMod m) = c n := by
    by_contra hno
    have hnone := Ultrafilter.eventually_not.mpr hno
    have hcountE := profileAlongCutoffs U S P hP.toIsProfile E _ hE
    have hcountT := profileAlongCutoffs U S P hP.toIsProfile T _ hT
    have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
    have hmass := (tendsto_const_nhds (x := (m : ℝ))).mul (hcountE.sub hcountT)
    have hsites := (tendsto_const_nhds (x := (m : ℝ) - 1)).mul
      ((hE.sub hT).add ((tendsto_const_nhds (x := (m : ℝ))).mul h1n))
    have hle : (m : ℝ) * (P σ - P t) ≤ (m - 1) * (σ - t + m * 0) := by
      apply le_of_tendsto_of_tendsto hmass hsites
      filter_upwards [hTE, hl (eventually_gt_atTop 0), hnone] with n hTEn hn hnon
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      let F := (Finset.Ioc (T n) (E n)).filter (· ∈ S n)
      have hF {z : ℕ} (hz : z ∈ F) : T n < z ∧ z ≤ E n ∧ z ∈ S n := by
        simpa only [F, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hz
      -- The members avoid the class `c n`, so they fill the other `m - 1` classes.
      have hfib := Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.univ.erase (c n))
        (f := fun z : ℕ => (z : ZMod m)) fun z hz => by
          obtain ⟨h₁, h₂, h₃⟩ := hF hz
          exact Finset.mem_erase.mpr ⟨fun h => hnon ⟨z, h₃, h₁, h₂, h⟩, Finset.mem_univ _⟩
      have hclass (r : ZMod m) : (m : ℤ) * (F.filter fun z : ℕ => (z : ZMod m) = r).card ≤
          (E n : ℤ) - T n - 1 + m := by
        have h := mul_card_le_of_modEq (F := F.filter fun z : ℕ => (z : ZMod m) = r)
          (A := (T n : ℤ) + 1) (B := E n) (e := m)
          (fun z hz => by
            obtain ⟨h₁, h₂, -⟩ := hF (Finset.mem_filter.mp hz).1
            exact ⟨by omega, by exact_mod_cast h₂⟩)
          (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' m).mp
            ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm))
        rw [max_eq_right (by omega)] at h
        linarith
      have hsum : (m : ℤ) * F.card ≤ (m - 1) * ((E n : ℤ) - T n - 1 + m) := by
        rw [hfib, Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun r _ => hclass r).trans_eq ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))]
        push_cast
        ring
      have hsumR := (Int.cast_le (R := ℝ)).mpr hsum
      push_cast at hsumR
      have hprefix := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hTEn)
      push_cast at hprefix
      change (semigroupPrefixCard (S n) (E n) : ℝ) = semigroupPrefixCard (S n) (T n) + F.card
        at hprefix
      change (m : ℝ) * ((semigroupPrefixCard (S n) (E n) : ℝ) / n -
        (semigroupPrefixCard (S n) (T n) : ℝ) / n) ≤
        (m - 1) * ((E n : ℝ) / n - (T n : ℝ) / n + m * (1 / n))
      rw [← sub_div, mul_one_div, ← sub_div, ← add_div, mul_div_assoc', mul_div_assoc',
        div_le_div_iff_of_pos_right hnr, hprefix]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      nlinarith
    rw [lt_div_iff₀ hm] at hL
    nlinarith
  -- Choose the members and pass to a limit of their scales.
  have hchoice : ∀ n, ∃ z : ℕ, (∃ y, y ∈ S n ∧ T n < y ∧ y ≤ E n ∧ (y : ZMod m) = c n) →
      z ∈ S n ∧ T n < z ∧ z ≤ E n ∧ (z : ZMod m) = c n := by
    intro n
    by_cases h : ∃ y, y ∈ S n ∧ T n < y ∧ y ≤ E n ∧ (y : ZMod m) = c n
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hchoice
  have hzmem : ∀ᶠ n in U, z n ∈ S n ∧ T n < z n ∧ z n ≤ E n ∧ (z n : ZMod m) = c n :=
    hex.mono fun n hn => hz n hn
  have hzle : ∀ᶠ n in U, (T n : ℝ) / n ≤ (z n : ℝ) / n ∧ (z n : ℝ) / n ≤ (E n : ℝ) / n :=
    hzmem.mono fun n h => ⟨div_le_div_of_nonneg_right (by exact_mod_cast h.2.1.le)
      (Nat.cast_nonneg n), div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.1)
      (Nat.cast_nonneg n)⟩
  obtain ⟨ζ, -, -, hζ⟩ := boundedTendsto U (fun n => (z n : ℝ) / n) 0 (σ + 1) (by
    filter_upwards [hzle, hE.eventually (eventually_lt_nhds (show σ < σ + 1 by linarith))]
      with n h hEn
    exact ⟨by positivity, h.2.trans hEn.le⟩)
  exact ⟨z, ζ, hzmem.mono fun _ h => ⟨h.1, h.2.2.2⟩, hζ,
    le_of_tendsto_of_tendsto hT hζ (hzle.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hζ hE (hzle.mono fun _ h => h.2)⟩

/-- **A shifted block.** If `S_n` contains every integer of class `c` between `A n` and
`Z n`, with scales `α > 0` and `ζ`, and `g_n ∈ S_n` has scale `γ` with `n ≡ c + g_n`, then
the shifted block does not straddle the target: `1 ≤ α + γ` or `ζ + γ ≤ 1`. -/
theorem one_le_or_le_one_of_shifted_block (hP : StandingProfile U S P a) {d : ℕ} {c : ZMod d}
    {g : ℕ → ℕ} {γ : ℝ} (hg : ∀ᶠ n in U, g n ∈ S n)
    (hgγ : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 γ))
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = c + g n) {A Z : ℕ → ℝ} {α ζ : ℝ} (hα : 0 < α)
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    1 ≤ α + γ ∨ ζ + γ ≤ 1 := by
  by_contra! h
  have hhit := strictStraddle U S d (fun n => A n + g n) (fun n => Z n + g n) (α + γ) (ζ + γ)
    hP.le_atTop ((hA.add hgγ).congr fun n => (add_div _ _ _).symm)
    ((hZ.add hgγ).congr fun n => (add_div _ _ _).symm) h.1 h.2 (by
    filter_upwards [hfill, hres, hg, hA.eventually (lt_mem_nhds hα)] with n hn hc hgn hAn
      z hAz hzZ hz
    have hA0 : 0 < A n :=
      ((div_pos_iff.mp hAn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2).1
    have hgz : g n ≤ z := by
      have : (g n : ℝ) ≤ z := by linarith
      exact_mod_cast this
    obtain ⟨z', rfl⟩ := Nat.exists_eq_add_of_le' hgz
    have hz' : (z' : ZMod d) = c := by
      have h' : ((z' + g n : ℕ) : ZMod d) = c + g n := hz.trans hc
      push_cast at h'
      exact add_right_cancel h'
    push_cast at hAz hzZ
    exact (S n).add_mem (hn z' hz' (by linarith) (by linarith)) hgn)
  obtain ⟨n, hn, hn'⟩ := (hhit.and hP.omits).exists
  exact hn' hn

/-- **Mass recovery for the clipped donor.** At `σ = 59/140`, `B = 1/10` on eventual multiples
of 420 with excess and `a ≥ 23/196`, let the join shell have vacancy `0 ≤ L < W/4 - c₀` and let
the clip at `v = r + 2L` keep the mass `P(v) = P(q - 2L)` above `2 c₀ - W/4`. If the clipped top
has scale `a + w ≤ v` and `P(a + w) = P(v)`, then `P(v) > c₀ = 1/84`. Otherwise no member has
scale in `[2a + 3L, K]` by the pure triple through `(1 + Y)/3`, so none in `(a + 3L/2, K - a)`,
and the pure triple through `σ` with period `x_n + β'_n` bounds `P(σ)` by `1/10`. -/
theorem clippedMass_recovery (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a) {L v w : ℝ} (hL0 : 0 ≤ L)
    (hLW : L < (1 - 7 * a) / 12 - 1 / 84) (hvdef : v = 1 - 2 * (59 / 140) + 2 * L)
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
  · have := profile_sub_le hP.toIsProfile
      (show 37 / 140 - a ≤ 59 / 140 - (a + (a + w)) by linarith)
    linarith

/-- **Clipping for product four.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420 with
excess and `23/196 ≤ a ≤ 6/49`, the donor has no type `(d, j)` with `d j = 4`. -/
theorem not_donorType_product_four (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a)
    (ha₂ : a ≤ 6 / 49) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {d j : ℕ}
    (hdj : d * j = 4) : ¬ DonorType U S d j := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hpack, -, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  have hdj' : (d : ℝ) * j = 4 := by exact_mod_cast hdj
  rw [hdj'] at hpack
  -- The donor maximum `b_n`, a member of scale `β`.
  have hb : ∀ᶠ n in U, (donor (S n) n).sup id ∈ S n :=
    (donor_extrema (donorCard_tendsto hP ha₀ (by linarith)) hp₀).mono fun _ h =>
      (Finset.mem_filter.mp h.2.1).2
  -- The join shell `(t n, u n]`.
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  obtain ⟨-, hgap⟩ := shellGap U S P a _ _ _ _ hP hT hE hts
  set L := (59 / 140 - t) - P (59 / 140) + P t with hLdef
  -- Step 1: shell members of each residue modulo 2 and 3.
  obtain ⟨z₂, ζ₂, hz₂, hz₂ζ, hζ₂t, hζ₂u⟩ := exists_shell_residue (m := 2) hP hT hE hts
    (fun _ => 0) (by push_cast; linarith)
  obtain ⟨z₃, ζ₃, hz₃, hz₃ζ, hζ₃t, hζ₃u⟩ := exists_shell_residue (m := 3) hP hT hE hts
    (fun n => (n : ZMod 3) - 4 * (leastPositive (S n) : ZMod 3)) (by push_cast; linarith)
  -- Step 2: the clip at `v = r + 2L`, below the gap `(v, q - 2L)`.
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
  have hrec : 1 / 84 < P v := clippedMass_recovery hP h420 hB ha₁ hL0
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
  · -- `(1,1)`: the word `8 D'_n` gives `A'_8 ≥ 1`, then `6 D'_n + b_n` straddles.
    norm_num at hlow hup
    have h8 := hword 8 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    have h6 := hword 6 (by norm_num) hb hβ (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h8 h6
    rcases h8 with h8 | h8 <;> rcases h6 with h6 | h6 <;> linarith
  · -- `(1,2)`: the words `8 D'_n` and `6 D'_n + b_n`.
    norm_num at hlow hup
    have h8 := hword 8 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    have h6 := hword 6 (by norm_num) hb hβ (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h8 h6
    rcases h8 with h8 | h8 <;> rcases h6 with h6 | h6 <;> linarith
  · -- `(1,3)`: the word `7 D'_n`.
    norm_num at hlow hup
    have h7 := hword 7 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h7
    rcases h7 with h7 | h7 <;> linarith
  · -- `(2,1)`: the even word `8 D'_n`, then `4 D'_n` shifted by an even shell member.
    norm_num at hlow hup
    have h8 := hword 8 (by norm_num) h0 h0lim (hn2.mono fun n hn => by
      rw [hn, show ((8 : ℕ) : ZMod 2) = 0 by decide]; simp) (by push_cast; linarith)
    have h4 := hword 4 (by norm_num) (hz₂.mono fun _ h => h.1) hz₂ζ
      ((hn2.and hz₂).mono fun n hn => by
        rw [hn.1, hn.2.2, show ((4 : ℕ) : ZMod 2) = 0 by decide]; simp)
      (by push_cast; linarith)
    norm_num at h8 h4
    rcases h8 with h8 | h8 <;> rcases h4 with h4 | h4 <;> linarith
  · -- `(3,1)`: the word `4 D'_n` shifted by a shell member of class `n - 4 x_n`.
    norm_num at hlow hup
    have h4 := hword 4 (by norm_num) (hz₃.mono fun _ h => h.1) hz₃ζ
      ((hρ.and hz₃).mono fun n hn => by rw [hn.2.2, ← hn.1]; push_cast; ring)
      (by push_cast; linarith)
    norm_num at h4
    rcases h4 with h4 | h4 <;> linarith

end Erdos361
