module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T7.DonorSums
import Erdos361.UpperBound.Rows.T7.FourfoldFill
import Erdos361.UpperBound.Rows.T7.TwoFibers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A3 for least scales between 29/215 and one seventh

On multiples of 420 with `29/215 ≤ a ≤ 1/7`, suppose `P(s) > B`, where `s = 23/60` and
`B = 1/12`, and put `τ = (1 + a)/3`.

- The top triple at `τ` carries at most `a/3` (`T7.topTriple_le_of_cover`): otherwise two-fiber
  filling and Kneser's theorem put every member through `s` in the support, and the physical
  fourfold filling represents the target (lines 7–11).
- So the donor through `s - a` has mass `p > 1/30`. Its top scale `b` is below
  `g = 9/20 - 3a/2`, since a period of scale in `[g, 3B]` has an unsaturated triple at `s` and
  leaves `P(s) ≤ B` (lines 13–15).
- Its Lev types are `(2, 1)`, `(3, 1)`, `(1, 1)`, `(1, 2)` and `(1, 3)`. The first three have
  fifth or sixth blocks straddling the target (lines 19–23).
- For `(1, 2)` and `(1, 3)`, the twofold and threefold sums overflow the capacities of their
  union and overlap (`T7.donorSums_le`, lines 25–33). For `(1, 3)` with `5 b > 13/10 - a/2`, the
  reflections of the sums of the receiver through `s - b` and the top shell above `τ` charge
  the overlap (lines 35–45). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A3

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A linear form in `x n`, `y n`, `n` and a constant is eventually negative when its normalized
limit is. -/
theorem eventually_linear_neg (hl : (U : Filter ℕ) ≤ atTop) {x y : ℕ → ℝ} {X Y : ℝ}
    (hx : Tendsto (fun n => x n / n) U (𝓝 X)) (hy : Tendsto (fun n => y n / n) U (𝓝 Y))
    {α β γ δ : ℝ} (h : α * X + β * Y + γ < 0) :
    ∀ᶠ n in U, α * x n + β * y n + γ * n + δ < 0 := by
  have hlim : Tendsto (fun n => (α * x n + β * y n + γ * n + δ) / n) U
      (𝓝 (α * X + β * Y + γ * 1 + 0)) := by
    refine ((((hx.const_mul α).add (hy.const_mul β)).add
      ((tendsto_natCast_div_self hl).const_mul γ)).add
      ((tendsto_const_div_atTop_nhds_zero_nat δ).mono_left hl)).congr fun n => ?_
    ring
  filter_upwards [hlim.eventually (gt_mem_nhds (show α * X + β * Y + γ * 1 + 0 < 0 by linarith)),
    hl (eventually_gt_atTop 0)] with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := (div_lt_iff₀ hn').mp h
  linarith

/-- **Anchor A3 between 29/215 and one seventh.** On multiples of 420 with
`29/215 ≤ a ≤ 1/7`, `P(23/60) ≤ 1/12`. -/
theorem twentyThreeSixtieths_le_of_overlap (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha₀ : 29 / 215 ≤ a) (ha₁ : a ≤ 1 / 7) :
    P (23 / 60) ≤ 1 / 12 := by
  classical
  by_contra! hgt
  have ha : 0 < a := by linarith
  have hl := hP.le_atTop
  have hP' := hP.toIsProfile
  have hx := leastPositive_actualPeriod hP ha
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP' hP.scale
  -- The top window at `τ = (1 + a)/3` carries at most `a/3`.
  have hZ := T7.topTriple_le_of_cover hP h420 hx (t := (1 + a) / 3) (c := 23 / 60)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [windowMass] at hZ
  have hτ := profile_monotone hP' (show (1 + a) / 3 - a ≤ 23 / 60 - a by linarith)
  have hsite := profile_sub_le hP' (show (1 + a) / 3 ≤ 23 / 60 by linarith)
  -- So the donor through `s - a` has mass above `1/30`.
  have hp₀ : 1 / 30 < P (23 / 60 - a) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, -, hwlo, hwhi, hbLim, -, hev, hfill⟩ :=
    T3.prefixLevBlock_mem hP (c := 23 / 60 - a) (by linarith) (by linarith)
  set p := P (23 / 60 - a) with hpdef
  have hyb : IsActualPeriod U S y b :=
    ⟨hev.mono fun n hn => (mem_prefixMembers.mp hn.1).2, hbLim, by linarith⟩
  -- No period has scale in `[g, 3B]`, so the top scale is below `g = 9/20 - 3a/2`.
  have hbg : b < 9 / 20 - 3 * a / 2 := by
    by_contra! h
    have hZb := T7.topTriple_le hP h420 hyb (t := 23 / 60) (by linarith) (by linarith)
      (by linarith) (by linarith)
    rw [windowMass] at hZb
    rcases le_total (23 / 60 - b) a with h' | h'
    · rw [hzero _ h'] at hZb
      linarith
    · have := profile_sub_le hP' h'
      rw [hzero a le_rfl] at this
      linarith
  -- A filled Lev interval in the class of the target cannot straddle it.
  have hstr (k : ℕ) (hk : 2 * j ≤ k) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :
      1 ≤ (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * p ∨
        (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * p ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn, hres', hnS⟩ := ((hfill k hk 1 1 h.1 h.2).and (hres.and hP.omits)).exists
    exact hnS (hn n hres' (by rw [one_mul]) (by rw [one_mul]))
  -- The twofold and threefold sums of a unit donor, with or without the charge of the
  -- reflected receiver and top shell.
  have hsums (hd1 : d = 1) (h4ab : 1 < 4 * a + 2 * b) (μ : ℝ)
      (hμ : μ = 0 ∨ (13 / 10 - a / 2 < 5 * b ∧ 3 * p ≤ b - a ∧
        μ = P (23 / 60 - b) + (P (23 / 60) - P ((1 + a) / 3)))) :
      2 * (2 * p + 2 * min (b - a) (2 * p) + min (b - a) (3 * p)) + 2 * μ ≤
        4 * b - 1 + a + (max (3 * b) (1 - 2 * a) - min (2 * a) (1 - 3 * b)) := by
    subst hd1
    obtain ⟨X, hXdef⟩ : ∃ X : ℕ → Finset ℕ,
        ∀ n, X n = prefixMembers (S n) ⌊(23 / 60 - a) * n⌋₊ := ⟨_, fun _ => rfl⟩
    obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, ∀ n, x n = leastPositive (S n) := ⟨_, fun _ => rfl⟩
    have hXlim : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 p) := by
      refine (hP.tendsto (23 / 60 - a)).congr fun n => ?_
      rw [hXdef]
      rfl
    have hxlim : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := by
      simpa only [hxdef] using hP.scale
    have hX3 := eventually_linear_neg hl hXlim hbLim (α := -1) (β := 0) (γ := 0) (δ := 3)
      (by linarith)
    have hN1 := eventually_linear_neg hl hxlim hbLim (α := 0) (β := 3) (γ := -1) (δ := 0)
      (by linarith)
    have hN2 := eventually_linear_neg hl hxlim hbLim (α := -4) (β := -2) (γ := 1) (δ := 0)
      (by linarith)
    have hN3 := eventually_linear_neg hl hxlim hbLim (α := -1) (β := -4) (γ := 1) (δ := 0)
      (by linarith)
    have hcommon : ∀ᶠ n in U, n ∉ S n ∧ (∀ z ∈ X n, z ∈ S n) ∧ x n ∈ X n ∧ y n ∈ X n ∧
        X n ⊆ Finset.Icc (x n) (y n) ∧ differenceStep (X n) (x n) = 1 ∧ 3 ≤ (X n).card ∧
        3 * y n ≤ n ∧ n ≤ 4 * x n + 2 * y n ∧ n ≤ x n + 4 * y n := by
      filter_upwards [hP.omits, hev, hX3, hN1, hN2, hN3] with n hnS ⟨hyX, _, hstep, hxX, hXsub⟩
        h₃ h₁ h₂ h₄
      rw [← hXdef] at hyX
      rw [← hXdef, ← hxdef] at hstep hxX hXsub
      refine ⟨hnS, fun z hz => (mem_prefixMembers.mp ((hXdef n) ▸ hz)).2, hxX, hyX, hXsub, hstep,
        ?_, ?_, ?_, ?_⟩
      · have : (3 : ℝ) < (X n).card := by linarith
        exact_mod_cast this.le
      · have : ((3 * y n : ℕ) : ℝ) ≤ n := by push_cast; linarith
        exact_mod_cast this
      · have : (n : ℝ) ≤ ((4 * x n + 2 * y n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : (n : ℝ) ≤ ((x n + 4 * y n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    rcases hμ with rfl | ⟨hb5, h3p, rfl⟩
    · -- No charge.
      have := T7.donorSums_le (M := fun _ => ∅) (k := fun n => n) (μn := fun _ => 0) hl (by
          filter_upwards [hcommon] with n ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
          exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, by simp, by omega, by omega, by simp⟩)
        hXlim hxlim hbLim (tendsto_const_nhds.congr fun n => (zero_div (n : ℝ)).symm)
      linarith
    -- The receiver through `s n - y n` and the top shell above `τ n`.
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ, ∀ n, F n = ⌊(23 / 60 : ℝ) * n⌋₊ := ⟨_, fun _ => rfl⟩
    obtain ⟨G, hGdef⟩ : ∃ G : ℕ → ℕ, ∀ n, G n = ⌊(1 + a) / 3 * n⌋₊ := ⟨_, fun _ => rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R : ℕ → Finset ℕ, ∀ n, R n = prefixMembers (S n) (F n - y n) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨T, hTdef⟩ : ∃ T : ℕ → Finset ℕ,
        ∀ n, T n = prefixMembers (S n) (F n) \ prefixMembers (S n) (G n) := ⟨_, fun _ => rfl⟩
    have hfloor (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
      ((tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop).mono_left hl
    have hFlim : Tendsto (fun n => (F n : ℝ) / n) U (𝓝 (23 / 60)) := by
      simpa only [hFdef] using hfloor (23 / 60) (by norm_num)
    have hyF : ∀ᶠ n in U, y n ≤ F n := by
      filter_upwards [hev] with n hn
      rw [hFdef]
      exact (mem_prefixMembers.mp hn.1).1.2.trans (Nat.floor_le_floor
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))
    have hGF (n : ℕ) : G n ≤ F n := by
      rw [hFdef, hGdef]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have hmono {E E' : ℕ} (h : E ≤ E') (n : ℕ) : prefixMembers (S n) E ⊆ prefixMembers (S n) E' :=
      fun z hz => mem_prefixMembers.mpr ⟨⟨(mem_prefixMembers.mp hz).1.1,
        (mem_prefixMembers.mp hz).1.2.trans h⟩, (mem_prefixMembers.mp hz).2⟩
    have hRlim : Tendsto (fun n => ((R n).card : ℝ) / n) U (𝓝 (P (23 / 60 - b))) := by
      have h := profileAlongCutoffs U S P hP' (fun n => F n - y n) (23 / 60 - b) (by
        refine (hFlim.sub hbLim).congr' ?_
        filter_upwards [hyF] with n hn
        rw [Nat.cast_sub hn, sub_div])
      refine h.congr fun n => ?_
      rw [hRdef, card_prefixMembers]
    have hTlim : Tendsto (fun n => ((T n).card : ℝ) / n) U
        (𝓝 (P (23 / 60) - P ((1 + a) / 3))) := by
      refine ((hP.tendsto (23 / 60)).sub (hP.tendsto ((1 + a) / 3))).congr fun n => ?_
      rw [hTdef, Finset.card_sdiff_of_subset (hmono (hGF n) n),
        Nat.cast_sub (Finset.card_le_card (hmono (hGF n) n)), sub_div, card_prefixMembers,
        card_prefixMembers, hFdef, hGdef]
      rfl
    -- Both have positive mass.
    have hZb := T7.topTriple_le hP h420 hyb (t := 23 / 60) (by linarith) (by linarith)
      (by linarith) (by linarith)
    rw [windowMass] at hZb
    have hRpos : 0 < P (23 / 60 - b) := by linarith
    have hTpos : 0 < P (23 / 60) - P ((1 + a) / 3) := by linarith
    -- The eventual placement of the reflected sums.
    have hC1 := eventually_linear_neg hl hxlim hbLim (α := 0) (β := -1) (γ := -1 + 2 * (23 / 60))
      (δ := 1) (by linarith)
    have hC2 := eventually_linear_neg hl hxlim hbLim (α := -1) (β := -2) (γ := 1 - (1 + a) / 3)
      (δ := 0) (by linarith)
    have hC3 := eventually_linear_neg hl hxlim hbLim (α := -4) (β := -1) (γ := 2 * (23 / 60))
      (δ := 1) (by linarith)
    have hC4 := eventually_linear_neg hl hxlim hbLim (α := -1) (β := -2) (γ := 4 * (23 / 60) - 1)
      (δ := 2) (by linarith)
    have hRne := hRlim.eventually (lt_mem_nhds hRpos)
    have hTne := hTlim.eventually (lt_mem_nhds hTpos)
    have := T7.donorSums_le (M := fun n => (R n + T n).image (fun w => n - w))
      (k := fun n => n + y n - 2 * F n - 1)
      (μn := fun n => ((R n).card : ℝ) + (T n).card - 1) hl (by
        filter_upwards [hcommon, hyF, hC1, hC2, hC3, hC4, hRne, hTne,
          hl (eventually_gt_atTop 0)] with n ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ hyFn
          hc₁ hc₂ hc₃ hc₄ hRn hTn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hFn : (F n : ℝ) ≤ 23 / 60 * n := by
          rw [hFdef]; exact Nat.floor_le (by positivity)
        have hGn : (1 + a) / 3 * n < G n + 1 := by rw [hGdef]; exact Nat.lt_floor_add_one _
        have hx0 : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
        have k₁ : 2 * F n + 1 < n + y n := by
          have : ((2 * F n + 1 : ℕ) : ℝ) < ((n + y n : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have k₂ : n < x n + G n + 1 + 2 * y n := by
          have : (n : ℝ) < ((x n + G n + 1 + 2 * y n : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have k₃ : 2 * F n + 1 < 4 * x n + y n := by
          have : ((2 * F n + 1 : ℕ) : ℝ) < ((4 * x n + y n : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have k₄ : 4 * F n + 2 < n + x n + 2 * y n := by
          have : ((4 * F n + 2 : ℕ) : ℝ) < ((n + x n + 2 * y n : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        -- The sums of the receiver and the top shell lie between `x + G + 1` and `2F - y`.
        have hsum (w : ℕ) (hw : w ∈ R n + T n) :
            w ∈ S n ∧ x n + G n + 1 ≤ w ∧ w ≤ 2 * F n - y n := by
          obtain ⟨r, hr, t, ht, rfl⟩ := Finset.mem_add.mp hw
          rw [hRdef] at hr
          rw [hTdef, Finset.mem_sdiff] at ht
          obtain ⟨⟨hr1, hrF⟩, hrS⟩ := mem_prefixMembers.mp hr
          obtain ⟨⟨⟨ht1, htF⟩, htS⟩, htG⟩ := And.intro (mem_prefixMembers.mp ht.1) ht.2
          have htG' : G n < t := by
            by_contra! h
            exact htG (mem_prefixMembers.mpr ⟨⟨ht1, h⟩, htS⟩)
          have hxr : x n ≤ r := by rw [hxdef]; exact Nat.sInf_le ⟨hr1, hrS⟩
          exact ⟨(S n).add_mem hrS htS, by omega, by omega⟩
        refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, fun z hz => ?_, by omega, by omega, ?_⟩
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hwS, hwlo, hwhi⟩ := hsum w hw
          refine ⟨fun hzS => h₁ ?_, by omega, by omega⟩
          have := (S n).add_mem hzS hwS
          rwa [Nat.sub_add_cancel (by omega)] at this
        · -- The reflection is injective, and the sum has at least `|R| + |T| - 1` points.
          have hinj : Set.InjOn (fun w => n - w) ((R n + T n : Finset ℕ) : Set ℕ) :=
            fun w hw w' hw' h => by
              have := (hsum w hw).2.2
              have := (hsum w' hw').2.2
              simp only at h
              omega
          rw [Finset.card_image_of_injOn hinj]
          have hRne' : (R n).Nonempty := Finset.card_pos.mp (by
            have : (0 : ℝ) < (R n).card := (div_pos_iff_of_pos_right hn').mp hRn
            exact_mod_cast this)
          have hTne' : (T n).Nonempty := Finset.card_pos.mp (by
            have : (0 : ℝ) < (T n).card := (div_pos_iff_of_pos_right hn').mp hTn
            exact_mod_cast this)
          have hCD := cauchy_davenport_add_of_linearOrder_isCancelAdd hRne' hTne'
          have : (R n).card + (T n).card ≤ (R n + T n).card + 1 := by omega
          have : ((R n).card : ℝ) + (T n).card ≤ (R n + T n).card + 1 := by exact_mod_cast this
          linarith)
      hXlim hxlim hbLim (by
        have := ((hRlim.add hTlim).sub ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left
          hl))
        rw [sub_zero] at this
        refine this.congr fun n => ?_
        ring)
    linarith
  -- The step and Lev parameter have `d j < 4`.
  have hdj : d * j < 4 := by
    have : ((d * j : ℕ) : ℝ) < 4 := by
      push_cast
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ p by linarith)]
    exact_mod_cast this
  have hd3 : d ≤ 3 := le_trans (Nat.le_mul_of_pos_right d hj) (by omega)
  have hj3 : j ≤ 3 := le_trans (Nat.le_mul_of_pos_left j hd) (by omega)
  have hn0 (q : ℕ) (hq : q ∣ 6) : ∀ᶠ n : ℕ in U, (n : ZMod q) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n q).mpr
      (Nat.dvd_trans hq (Nat.dvd_trans (by norm_num) hn))
  interval_cases d <;> interval_cases j <;> try omega
  · -- `(d, j) = (1, 1)`: the fifth and sixth blocks force `10 p ≤ 8 a - 1`.
    have h5 := hstr 5 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h6 := hstr 6 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hwlo hwhi h5 h6
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> linarith
  · -- `(d, j) = (1, 2)`: the sixth block forces `2 b + 4 a > 1`, and the sums overflow.
    have h6 := hstr 6 (by norm_num) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hwlo hwhi h6
    have h4ab : 1 < 4 * a + 2 * b := by rcases h6 with h6 | h6 <;> linarith
    have h := hsums rfl h4ab 0 (Or.inl rfl)
    rw [min_eq_right (by linarith : 2 * p ≤ b - a), min_eq_left (by linarith : b - a ≤ 3 * p)]
      at h
    rcases le_total (3 * b) (1 - 2 * a) with h' | h'
    · rw [max_eq_right h', min_eq_left (by linarith : 2 * a ≤ 1 - 3 * b)] at h
      linarith
    · rw [max_eq_left h', min_eq_right (by linarith : 1 - 3 * b ≤ 2 * a)] at h
      linarith
  · -- `(d, j) = (1, 3)`: the sums overflow, with the charge when `5 b > 13/10 - a/2`.
    norm_num at hwlo hwhi
    have h4ab : 1 < 4 * a + 2 * b := by linarith
    have hmin₂ : min (b - a) (2 * p) = 2 * p := min_eq_right (by linarith)
    have hmin₃ : min (b - a) (3 * p) = 3 * p := min_eq_right (by linarith)
    rcases le_or_gt (5 * b) (13 / 10 - a / 2) with hb5 | hb5
    · have h := hsums rfl h4ab 0 (Or.inl rfl)
      rw [hmin₂, hmin₃] at h
      rcases le_total (3 * b) (1 - 2 * a) with h' | h'
      · rw [max_eq_right h', min_eq_left (by linarith : 2 * a ≤ 1 - 3 * b)] at h
        linarith
      · rw [max_eq_left h', min_eq_right (by linarith : 1 - 3 * b ≤ 2 * a)] at h
        linarith
    · have h := hsums rfl h4ab _ (Or.inr ⟨hb5, by linarith, rfl⟩)
      rw [hmin₂, hmin₃] at h
      have hZb := T7.topTriple_le hP h420 hyb (t := 23 / 60) (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [windowMass] at hZb
      rcases le_total (3 * b) (1 - 2 * a) with h' | h'
      · rw [max_eq_right h', min_eq_left (by linarith : 2 * a ≤ 1 - 3 * b)] at h
        linarith
      · rw [max_eq_left h', min_eq_right (by linarith : 1 - 3 * b ≤ 2 * a)] at h
        linarith
  · -- `(d, j) = (2, 1)`: the sixth block reaches the even target.
    have h6 := hstr 6 (by norm_num) ((hn0 2 (by norm_num)).mono fun n hn => by
      rw [hn, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul])
    norm_num at hwlo hwhi h6
    rcases h6 with h6 | h6 <;> linarith
  · -- `(d, j) = (3, 1)`: the sixth block reaches the target, divisible by three.
    have h6 := hstr 6 (by norm_num) ((hn0 3 (by norm_num)).mono fun n hn => by
      rw [hn, show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul])
    norm_num at hwlo hwhi h6
    rcases h6 with h6 | h6 <;> linarith

end Erdos361.A3
