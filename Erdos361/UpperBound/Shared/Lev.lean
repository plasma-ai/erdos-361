module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Reciprocal.LevGrowth
import Erdos361.UpperBound.LevInterval
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lev's theorem, the limiting block and Freiman's `3k - 4` theorem

`Erdos361.Reciprocal.lev_growth` gives Lev's growth inequality and `Erdos361.lev_thm2` gives his
inclusive interval. Freiman's inequality `|2A| ≥ min(3k - 3, k + L)` is the first step of Lev's
growth inequality. A finite set of naturals is a translate of a dilate, by its difference step,
of a set normalized for Lev's theorem, which gives the finite core of the limiting block. Along
an ultrafilter the step, the Lev parameter and the residue of the least element are eventually
constant, and the endpoints of the filled intervals have limits. Sumsets of integers grow by at
least the sizes of their summands less one. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Shared

open OpenMathAgents (sumFinset)

/-- **Lev's growth inequality.** -/
theorem levGrowth : LevGrowth := fun _ _ j hzero htop hbounded hgcd hcard =>
  Reciprocal.lev_growth hzero htop hbounded hgcd hcard j

/-- **Lev's inclusive interval.** -/
theorem levInterval : LevInterval := fun _ _ _ _ hzero htop hbounded hgcd hcard hh hlower hupper =>
  Reciprocal.mem_repeatedSumset.mpr
    (lev_thm2 hzero htop hbounded hgcd hcard rfl hh hlower hupper)

/-- **Freiman's `3k - 4` theorem.** -/
theorem freiman3k4 : Freiman3k4 := by
  intro A L hzero htop hbounded hgcd hcard
  have hgrowth := Reciprocal.lev_growth hzero htop hbounded hgcd hcard 1
  rw [Reciprocal.repeatedSumset, Reciprocal.repeatedSumset, one_nsmul, two_nsmul] at hgrowth
  omega

/-- **Growth.** -/
theorem sumsetGrowth : SumsetGrowth := by
  intro h A hh hA
  induction h with
  | zero => omega
  | succ k ih =>
    rw [Nat.add_sub_cancel]
    change ∑ i, (A i).card ≤ (sumFinset (fun i => A i.castSucc) + A (Fin.last k)).card + k
    rw [Fin.sum_univ_castSucc]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [sumFinset]
    have hprev := ih (fun i => A i.castSucc) hk0 (fun i => hA _)
    have hgrow := cauchy_davenport_add_of_linearOrder_isCancelAdd
      (OpenMathAgents.sumFinset_nonempty _ fun i => hA i.castSucc) (hA (Fin.last k))
    have hpos := Finset.card_pos.mpr (hA (Fin.last k))
    omega

/-! ## The limiting block -/

/-- The normalized block `(X - lo) / d` of a finite set with least element `lo`, greatest element
`hi > lo` and difference step `d`: it contains `0` and `L = (hi - lo) / d`, lies in `[0, L]`, has
greatest common divisor `1` and the size of `X`, and `X = lo + d B`. -/
theorem exists_normalizedBlock {X : Finset ℕ} {lo hi : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hlt : lo < hi) :
    ∃ B : Finset ℕ, 0 < differenceStep X lo ∧
      differenceStep X lo * ((hi - lo) / differenceStep X lo) = hi - lo ∧
      0 ∈ B ∧ (hi - lo) / differenceStep X lo ∈ B ∧
      B ⊆ Finset.Icc 0 ((hi - lo) / differenceStep X lo) ∧ B.gcd id = 1 ∧ B.card = X.card ∧
      X = B.image (fun b => lo + differenceStep X lo * b) := by
  set d := differenceStep X lo with hd
  have hdvd (x : ℕ) (hx : x ∈ X) : d ∣ x - lo := Finset.gcd_dvd hx
  have hge (x : ℕ) (hx : x ∈ X) : lo ≤ x := (Finset.mem_Icc.mp (hX hx)).1
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · have := Finset.gcd_eq_zero_iff.mp h0 hi hhi
      omega
    · exact h0
  have hrecon (x : ℕ) (hx : x ∈ X) : lo + d * ((x - lo) / d) = x := by
    rw [Nat.mul_div_cancel' (hdvd x hx)]
    have := hge x hx
    omega
  refine ⟨X.image (fun x => (x - lo) / d), hd0, Nat.mul_div_cancel' (hdvd hi hhi),
    Finset.mem_image.mpr ⟨lo, hlo, by simp⟩, Finset.mem_image.mpr ⟨hi, hhi, rfl⟩,
    fun b hb => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have := (Finset.mem_Icc.mp (hX hx)).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
  · rw [Finset.gcd_image]
    exact Finset.gcd_div_eq_one (f := fun x => x - lo) hhi (by omega)
  · refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have h₁ := hrecon x hx
    have h₂ := hrecon y hy
    rw [hxy] at h₁
    omega
  · ext x
    constructor
    · intro hx
      exact Finset.mem_image.mpr ⟨(x - lo) / d, Finset.mem_image_of_mem _ hx, hrecon x hx⟩
    · intro hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      rw [hrecon y hy]
      exact hy

/-- `h` copies of `lo + d B` contain `h lo + d t` for every `h`-fold sum `t` of `B`. -/
theorem mul_add_mem_nsmul_image {B : Finset ℕ} {lo d h t : ℕ} (ht : t ∈ h • B) :
    h * lo + d * t ∈ h • B.image (fun b => lo + d * b) := by
  induction h generalizing t with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at ht
    subst ht
    simp
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at ht
    obtain ⟨t₁, ht₁, b, hb, rfl⟩ := ht
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨h * lo + d * t₁, ih ht₁, lo + d * b,
      Finset.mem_image_of_mem _ hb, by ring⟩

/-- **Finite form of the limiting Lev and Freiman bounds.** A finite set `X` of at least three
naturals, with least element `lo`, greatest element `hi` and difference step `d`, lies in the
progression `lo + d [0, L]` with `L = (hi - lo) / d`. Its Lev parameter `κ` satisfies
`κ (|X| - 2) < L ≤ (κ + 1) (|X| - 2)`. For `h ≥ 2κ` the sumset `h X` contains every integer of
the class of `h lo` modulo `d` between `h lo + d γ` and `h hi - d γ`, and
`|2X| ≥ min(3|X| - 3, |X| + L)`. -/
theorem levBlock {X : Finset ℕ} {lo hi d L : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hN : 3 ≤ X.card) (hd : differenceStep X lo = d)
    (hL : (hi - lo) / d = L) :
    0 < d ∧ d * L = hi - lo ∧ X.card ≤ L + 1 ∧ 1 ≤ levParameter L X.card ∧
      levParameter L X.card * (X.card - 2) + 1 ≤ L ∧
      L ≤ (levParameter L X.card + 1) * (X.card - 2) ∧
      (∀ h : ℕ, 2 * levParameter L X.card ≤ h → ∀ z : ℕ, (z : ZMod d) = h * lo →
        h * lo + d * levEndpoint L X.card ≤ z → z + d * levEndpoint L X.card ≤ h * hi →
        z ∈ h • X) ∧
      min (3 * X.card - 3) (X.card + L) ≤ (X + X).card := by
  have hlt : lo < hi := by
    have := Finset.card_le_card hX
    rw [Nat.card_Icc] at this
    omega
  obtain ⟨B, hd0, hdL, h0B, hLB, hBsub, hgcd, hcard, hXB⟩ :=
    exists_normalizedBlock hlo hhi hX hlt
  rw [hd] at hd0 hdL hLB hBsub hXB
  rw [hL] at hdL hLB hBsub
  have hNL : X.card ≤ L + 1 := by
    rw [← hcard]
    simpa using Finset.card_le_card hBsub
  have hN2 : 0 < X.card - 2 := by omega
  have hκ1 : 1 ≤ levParameter L X.card := by
    unfold levParameter
    exact (Nat.le_div_iff_mul_le hN2).mpr (by omega)
  have hκlo : levParameter L X.card * (X.card - 2) + 1 ≤ L := by
    unfold levParameter
    have := Nat.div_mul_le_self (L - 1) (X.card - 2)
    omega
  have hκhi : L ≤ (levParameter L X.card + 1) * (X.card - 2) := by
    unfold levParameter
    have := Nat.lt_mul_div_succ (L - 1) hN2
    rw [Nat.mul_comm] at this
    omega
  refine ⟨hd0, hdL, hNL, hκ1, hκlo, hκhi, fun h hh z hz hzlo hzhi => ?_, ?_⟩
  · have hmod := (ZMod.natCast_eq_natCast_iff' z (h * lo) d).mp (by rw [hz, Nat.cast_mul])
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    have hhi' : hi = lo + d * L := by omega
    have e₁ : h * hi = h * lo + d * (h * L) := by rw [hhi']; ring
    have hγt : levEndpoint L X.card ≤ t :=
      Nat.le_of_mul_le_mul_left (by omega : d * levEndpoint L X.card ≤ d * t) hd0
    have htγ : t + levEndpoint L X.card ≤ h * L := by
      refine Nat.le_of_mul_le_mul_left ?_ hd0
      rw [Nat.mul_add]
      omega
    have hmem := levInterval B L h t h0B hLB hBsub hgcd (by rw [hcard]; exact hN)
      (by rw [hcard]; exact hh) (by rw [hcard]; exact hγt) (by rw [hcard]; exact htγ)
    have := mul_add_mem_nsmul_image (lo := lo) (d := d) hmem
    rw [hXB]
    rwa [show h * lo + d * t = z by omega] at this
  · have hfr := freiman3k4 B L h0B hLB hBsub hgcd (by rw [hcard]; exact hN)
    rw [hcard] at hfr
    refine hfr.trans (Finset.card_le_card_of_injOn (fun t => 2 * lo + d * t)
      (fun t ht => ?_) (fun s _ t _ hst => ?_))
    · have := mul_add_mem_nsmul_image (lo := lo) (d := d) (h := 2)
        (by rw [two_nsmul]; exact ht : t ∈ 2 • B)
      rw [two_nsmul, ← hXB] at this
      exact this
    · simp only at hst
      exact Nat.eq_of_mul_eq_mul_left hd0 (by omega)

/-- Lev's endpoint as a real number, when the Lev parameter is `j`. -/
theorem levEndpoint_cast {L N j : ℕ} (hN : 3 ≤ N) (hNL : N ≤ L + 1)
    (hj : levParameter L N = j) (hjlo : j * (N - 2) + 1 ≤ L) :
    (levEndpoint L N : ℝ) = j * (2 * L - 2 - (j + 1) * ((N : ℝ) - 2)) := by
  have hle : (j + 1) * (N - 2) ≤ 2 * L - 2 := by
    rw [Nat.succ_mul]
    omega
  rw [levEndpoint, hj]
  push_cast [Nat.cast_sub hle, Nat.cast_sub (by omega : 2 ≤ 2 * L),
    Nat.cast_sub (by omega : 2 ≤ N)]
  ring

/-- Along a filter of large targets, a block of size `(P + o(1)) n` with `P > 0` and length
`(w + o(1)) n` eventually has at least three elements, more than `P n / 2` of them, and length
below `(w + 1) n`. -/
theorem eventually_block_large {l : Filter ℕ} {X : ℕ → Finset ℕ} {lo hi : ℕ → ℕ} {P w : ℝ}
    (hl : l ≤ atTop) (hcard : Tendsto (fun n => ((X n).card : ℝ) / n) l (𝓝 P)) (hP : 0 < P)
    (hw : Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) l (𝓝 w)) :
    ∀ᶠ n in l, 0 < n ∧ 3 ≤ (X n).card ∧ P / 2 * n < (X n).card ∧
      ((hi n - lo n : ℕ) : ℝ) < (w + 1) * n := by
  filter_upwards [hl (eventually_gt_atTop 0),
    hl (tendsto_natCast_atTop_atTop.eventually_gt_atTop (6 / P)),
    hcard.eventually (lt_mem_nhds (by linarith : P / 2 < P)),
    hw.eventually (gt_mem_nhds (by linarith : w < w + 1))] with n hn hn6 hN hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hN
  rw [div_lt_iff₀ hn'] at hD
  rw [div_lt_iff₀ hP] at hn6
  refine ⟨hn, ?_, hN, hD⟩
  have : (3 : ℝ) < (X n).card := by nlinarith
  exact_mod_cast this.le

/-- A natural `x` with `x (N - 2) ≤ D`, where `3 ≤ N`, `P n / 2 < N` and `D < (w + 1) n`, is at
most `⌈6 (w + 1) / P⌉`. -/
theorem le_ceil_of_mul_le {x N D n : ℕ} {P w : ℝ} (hn : 0 < n) (hP : 0 < P) (hN3 : 3 ≤ N)
    (hN : P / 2 * n < N) (hD : (D : ℝ) < (w + 1) * n) (h : x * (N - 2) ≤ D) :
    x ≤ ⌈6 * (w + 1) / P⌉₊ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (x : ℝ) * ((N : ℝ) - 2) ≤ D := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub (by omega : 2 ≤ N)] at this
    exact this
  have hreal : (x : ℝ) ≤ 6 * (w + 1) / P := by
    rw [le_div_iff₀ hP]
    have h₁ : P * n / 6 < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    have h₂ : (x : ℝ) * (P * n / 6) ≤ x * ((N : ℝ) - 2) :=
      mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg x)
    have h₃ : (x : ℝ) * P / 6 * n < (w + 1) * n := by
      have : (x : ℝ) * P / 6 * n = x * (P * n / 6) := by ring
      linarith
    have := lt_of_mul_lt_mul_right h₃ hn'.le
    linarith
  exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))

/-- **The limiting block.** -/
theorem levLimitingBlock : LevLimitingBlock := by
  intro U X lo hi P f w hU hX hcard hP hlo hw
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hblock := eventually_block_large hU hcard hP hw
  -- The difference step is bounded, so eventually constant.
  obtain ⟨d, -, hdc⟩ := boundedEventuallyConst U (fun n => differenceStep (X n) (lo n))
      ⌈6 * (w + 1) / P⌉₊ (by
    filter_upwards [hX, hblock] with n hXn hbn
    obtain ⟨hlon, hhin, hXn⟩ := hXn
    obtain ⟨hn, h3, hN, hD⟩ := hbn
    obtain ⟨-, hdL, hNL, -⟩ := levBlock hlon hhin hXn h3 rfl rfl
    refine le_ceil_of_mul_le hn hP h3 hN hD ?_
    rw [← hdL]
    exact Nat.mul_le_mul_left _ (by omega))
  have hfacts : ∀ᶠ n in (U : Filter ℕ), differenceStep (X n) (lo n) = d ∧ lo n ∈ X n ∧
      hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) ∧ 0 < n ∧ 3 ≤ (X n).card ∧
      P / 2 * n < (X n).card ∧ ((hi n - lo n : ℕ) : ℝ) < (w + 1) * n := by
    filter_upwards [hdc, hX, hblock] with n h₁ h₂ h₃
    exact ⟨h₁, h₂.1, h₂.2.1, h₂.2.2, h₃⟩
  have hd1 : 1 ≤ d := by
    obtain ⟨n, hdn, hlon, hhin, hXn, -, h3, -⟩ := hfacts.exists
    exact (levBlock hlon hhin hXn h3 hdn rfl).1
  -- So is the Lev parameter, and the residue of the least element.
  obtain ⟨j, -, hjc⟩ := boundedEventuallyConst U
      (fun n => levParameter ((hi n - lo n) / d) (X n).card) ⌈6 * (w + 1) / P⌉₊ (by
    filter_upwards [hfacts] with n hn
    obtain ⟨hdn, hlon, hhin, hXn, hn, h3, hN, hD⟩ := hn
    obtain ⟨-, -, -, -, hκlo, -⟩ := levBlock hlon hhin hXn h3 hdn rfl
    refine le_ceil_of_mul_le hn hP h3 hN hD ?_
    have : (hi n - lo n) / d ≤ hi n - lo n := Nat.div_le_self _ _
    omega)
  obtain ⟨r, -, hrc⟩ := boundedEventuallyConst U (fun n => lo n % d) d
    (Eventually.of_forall fun n => (Nat.mod_lt _ hd1).le)
  -- The real facts at the targets where the step and the parameter are constant.
  have hreal : ∀ᶠ n : ℕ in (U : Filter ℕ), (0 : ℝ) < n ∧
      ((hi n - lo n : ℕ) : ℝ) = d * ((hi n - lo n) / d : ℕ) ∧
      (hi n : ℝ) = lo n + d * ((hi n - lo n) / d : ℕ) ∧
      ((X n).card : ℝ) ≤ ((hi n - lo n) / d : ℕ) + 1 ∧
      (j : ℝ) * (((X n).card : ℝ) - 2) + 1 ≤ ((hi n - lo n) / d : ℕ) ∧
      (((hi n - lo n) / d : ℕ) : ℝ) ≤ (j + 1) * (((X n).card : ℝ) - 2) ∧
      (levEndpoint ((hi n - lo n) / d) (X n).card : ℝ) =
        j * (2 * ((hi n - lo n) / d : ℕ) - 2 - (j + 1) * (((X n).card : ℝ) - 2)) := by
    filter_upwards [hfacts, hjc] with n hn hjn
    obtain ⟨hdn, hlon, hhin, hXn, hn, h3, -, -⟩ := hn
    obtain ⟨-, hdL, hNL, -, hκlo, hκhi, -⟩ := levBlock hlon hhin hXn h3 hdn rfl
    rw [hjn] at hκlo hκhi
    have hle : lo n ≤ hi n := (Finset.mem_Icc.mp (hXn hlon)).2
    refine ⟨by exact_mod_cast hn, by exact_mod_cast hdL.symm, ?_, by exact_mod_cast hNL, ?_, ?_,
      levEndpoint_cast h3 hNL hjn hκlo⟩
    · have : hi n = lo n + d * ((hi n - lo n) / d) := by omega
      exact_mod_cast this
    · have := (Nat.cast_le (α := ℝ)).mpr hκlo
      push_cast [Nat.cast_sub (by omega : 2 ≤ (X n).card)] at this
      exact this
    · have := (Nat.cast_le (α := ℝ)).mpr hκhi
      push_cast [Nat.cast_sub (by omega : 2 ≤ (X n).card)] at this
      exact this
  have hdP : (d : ℝ) * j * P ≤ w := by
    have hlim := (hcard.sub (h1n.const_mul 2)).const_mul ((d : ℝ) * j)
    rw [mul_zero, sub_zero] at hlim
    refine le_of_tendsto_of_tendsto hlim hw ?_
    filter_upwards [hreal] with n hn
    obtain ⟨hn, hD, -, -, hjlo, -, -⟩ := hn
    rw [hD, show (d : ℝ) * j * (((X n).card : ℝ) / n - 2 * (1 / n)) =
      d * (j * (((X n).card : ℝ) - 2)) / n by field_simp]
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  refine ⟨d, j, (r : ZMod d), hd1, ?_, ?_, ?_, ?_, hdP, ?_, ?_, ?_⟩
  · obtain ⟨n, hn, hjn⟩ := (hfacts.and hjc).exists
    obtain ⟨hdn, hlon, hhin, hXn, -, h3, -⟩ := hn
    obtain ⟨-, -, -, hκ1, -⟩ := levBlock hlon hhin hXn h3 hdn rfl
    rwa [hjn] at hκ1
  · rw [le_div_iff₀ hP]
    have hlim := (hcard.sub h1n).const_mul (d : ℝ)
    rw [sub_zero] at hlim
    refine le_of_tendsto_of_tendsto hlim hw ?_
    filter_upwards [hreal] with n hn
    obtain ⟨hn, hD, -, hNL, -, -, -⟩ := hn
    rw [hD, show (d : ℝ) * (((X n).card : ℝ) / n - 1 / n) =
      d * (((X n).card : ℝ) - 1) / n by field_simp]
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  · rw [le_div_iff₀ hP]
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : (j : ℝ) * P ≤ d * j * P := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hP.le
      nlinarith
    linarith
  · filter_upwards [hdc, hjc, hrc] with n hdn hjn hrn
    refine ⟨hdn, hjn, ?_⟩
    rw [← ZMod.natCast_mod (lo n) d]
    rw [hrn]
  · refine le_of_tendsto_of_tendsto hw (hcard.const_mul ((d : ℝ) * (j + 1))) ?_
    filter_upwards [hreal] with n hn
    obtain ⟨hn, hD, -, -, -, hLhi, -⟩ := hn
    rw [hD, show (d : ℝ) * (j + 1) * (((X n).card : ℝ) / n) =
      d * ((j + 1) * ((X n).card : ℝ)) / n by field_simp]
    refine div_le_div_of_nonneg_right ?_ hn.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    have : (0 : ℝ) ≤ (j + 1) * 2 := by positivity
    linarith
  · intro h hh
    filter_upwards [hfacts, hjc, hrc] with n hn hjn hrn z hz hzlo hzhi
    obtain ⟨hdn, hlon, hhin, hXn, -, h3, -⟩ := hn
    obtain ⟨-, -, -, -, -, -, hfill, -⟩ := levBlock hlon hhin hXn h3 hdn rfl
    refine hfill h (by rwa [hjn]) z ?_ hzlo hzhi
    rw [hz, ← ZMod.natCast_mod (lo n) d, hrn]
  · intro h
    have hend := (((hw.const_mul 2).sub (h1n.const_mul (2 * (d : ℝ)))).sub
      ((hcard.sub (h1n.const_mul 2)).const_mul (((j : ℝ) + 1) * d))).const_mul (j : ℝ)
    refine ⟨?_, ?_⟩
    · have hval : (h : ℝ) * f + 2 * j * w - j * (j + 1) * d * P =
          h * f + j * (2 * w - 2 * d * 0 - (j + 1) * d * (P - 2 * 0)) := by ring
      rw [hval]
      refine ((hlo.const_mul (h : ℝ)).add hend).congr' ?_
      filter_upwards [hreal] with n hn
      obtain ⟨hn, hD, -, -, -, -, hγ⟩ := hn
      push_cast
      rw [hγ, hD]
      field_simp
    · have hval : (h : ℝ) * f + (h - 2 * j) * w + j * (j + 1) * d * P =
          h * (f + w) - j * (2 * w - 2 * d * 0 - (j + 1) * d * (P - 2 * 0)) := by ring
      rw [hval]
      refine (((hlo.add hw).const_mul (h : ℝ)).sub hend).congr' ?_
      filter_upwards [hreal] with n hn
      obtain ⟨hn, hD, hhiR, -, -, -, hγ⟩ := hn
      push_cast
      rw [hγ, hD, hhiR]
      field_simp

/-- **Limiting Freiman.** -/
theorem limitingFreiman : LimitingFreiman := by
  intro U X d P w c lo hi hX hd1 hU hcard hP hw hc
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hlim := ((hcard.const_mul 3).sub (h1n.const_mul 3)).min (hcard.add (hw.div_const d))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim hc ?_
  filter_upwards [hX, eventually_block_large hU hcard hP hw] with n hXn hbn
  obtain ⟨hlon, hhin, hXn, hdn⟩ := hXn
  obtain ⟨hn, h3, -⟩ := hbn
  obtain ⟨-, hdL, -, -, -, -, -, hfr⟩ := levBlock hlon hhin hXn h3 hdn rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  rcases min_le_iff.mp hfr with h₁ | h₁
  · refine min_le_of_left_le ?_
    have : (3 * (X n).card - 3 : ℝ) ≤ (X n + X n).card := by
      have := (Nat.cast_le (α := ℝ)).mpr h₁
      push_cast [Nat.cast_sub (by omega : 3 ≤ 3 * (X n).card)] at this
      exact this
    rw [show 3 * (((X n).card : ℝ) / n) - 3 * (1 / n) = (3 * (X n).card - 3) / n by ring]
    exact div_le_div_of_nonneg_right this hn'.le
  · refine min_le_of_right_le ?_
    have hD : ((hi n - lo n : ℕ) : ℝ) = d * ((hi n - lo n) / d : ℕ) := by
      exact_mod_cast hdL.symm
    have : ((X n).card + ((hi n - lo n) / d : ℕ) : ℝ) ≤ (X n + X n).card := by
      exact_mod_cast h₁
    rw [hD, show ((X n).card : ℝ) / n + d * ((hi n - lo n) / d : ℕ) / n / d =
      ((X n).card + ((hi n - lo n) / d : ℕ)) / n by field_simp]
    exact div_le_div_of_nonneg_right this hn'.le

end Erdos361.Shared
