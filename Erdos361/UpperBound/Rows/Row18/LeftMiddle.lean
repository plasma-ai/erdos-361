module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 18 on `[2/5, 5/12]` at middle minima

On multiples of 210 with
`s ∈ [2/5, 5/12]` and a least positive member of scale `s/4 ≤ a ≤ s/3`, suppose `P(s) > s/4`.
The three windows of length `a` through `s` carry `z₀ = P(s) - P(s - a)`,
`z₁ = P(s - a) - P(s - 2a)` and `z₂ = P(s - 2a)`, since `s - 3a ≤ a`. The half-pair bound of
row 18 (`T3.quarterPairCap_le`) applies to every pair with `2(u + v) ≤ 1 + a`: its tail gate
`u + v - 3a/2 ≤ s` follows, as `a ≥ s/4 ≥ 1/2 - s`. With `D = (3s - 1)/2` and
`a₁ = (4s - 1)/6` there are four ranges.

1. `a ≥ D`. Three windows through `t = min(s, (1 + 5a)/4)` pair as `(t - 2a, t)` and
   `(t - a, t - a)`, so `P(t) ≤ 3a/4` and `P(s) ≤ 3a/4 + s - t ≤ s/4`.
2. `a ≤ a₁`. The saturated triples `(s, s, s - 2a)` and `(s, s - a, s - a)` at class 210 have
   index at least `8` and are pure above their heights. The first caps
   `U' = 2z₀ + z₂ ≤ a + (4s - 1 - 6a)/8` unless `z₂ ≤ (s - 3a)/8`; either way the second has
   excess `z₀ + 2z₁ - a` large enough to make `P(s - a)` too small.
3. `a₁ < a ≤ (1 - s)/5`. Two top windows (`twoTop_le`) give `2z₀ + z₂ ≤ a`, and purity of the
   second triple gives `z₀ + 2z₁ ≤ a`. Then `4P(s) ≤ 3a + 3P(s - 2a)`, so the prefix at
   `s - 2a` is dense, and its Lev interval contains the target (`three_mul_profile_le`).
4. `a > (1 - s)/5`. The pair `(t - a, t)` at `t = (1 + 3a)/4` gives `P(t) ≤ a/2`, and the shell
   `(t, s]` is bounded by reflection about `(1 - 2a)/2`. -/

@[expose] public section

open Filter Topology

open scoped Pointwise

namespace Erdos361.Row18

open Shared
open OpenMathAgents (sumFinset)

/-- Members up to a cutoff `τ ≤ 1` below the height `H` of a purity bound carry label zero. -/
private theorem label_zero_of_pure {U : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {θ : ℕ → ℝ} {H τ : ℝ} (hl : U ≤ atTop) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτH : τ < H)
    (hpure : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ n → (z : ZMod e) ≠ 0 → H * n - θ n < z) :
    ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊τ * n⌋₊ → (z : ZMod e) = 0 := by
  filter_upwards [hpure, hθ.eventually (gt_mem_nhds (sub_pos.mpr hτH)),
    hl (eventually_gt_atTop 0)] with n hn hθn hn0
  intro z hz hzτ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hzτ' : (z : ℝ) ≤ τ * n :=
    (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hτ0 hn'.le))
  have hzn : (z : ℝ) ≤ n := hzτ'.trans (mul_le_of_le_one_left hn'.le hτ1)
  by_contra h0
  have hlt := hn z hz (by exact_mod_cast hzn) h0
  rw [div_lt_iff₀ hn', sub_mul] at hθn
  linarith

/-- **Prefixes of one label.** If eventually every member up to `τ n` has label zero modulo `e`,
then `e P(τ) ≤ max(0, τ - a)`: the members lie in `[x, τ n]` and are spaced by `e`. -/
theorem mul_profile_le_of_label_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (hτ : 0 ≤ τ)
    (hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊τ * n⌋₊ → (z : ZMod e) = 0) :
    e * P τ ≤ max 0 (τ - a) := by
  classical
  have hl := hP.le_atTop
  have hE : Tendsto (fun n : ℕ => (⌊τ * n⌋₊ : ℝ) / n) U (𝓝 τ) :=
    ((tendsto_nat_floor_mul_div_atTop hτ).comp tendsto_natCast_atTop_atTop).mono_left hl
  have he : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hl
  have hrhs : Tendsto (fun n : ℕ =>
      max 0 ((⌊τ * n⌋₊ : ℝ) / n - (leastPositive (S n) : ℝ) / n + e / n)) U
      (𝓝 (max 0 (τ - a))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (0 : ℝ))).max ((hE.sub hP.scale).add he)
  refine le_of_tendsto_of_tendsto ((hP.tendsto τ).const_mul (e : ℝ)) hrhs ?_
  filter_upwards [hlab, hl (eventually_gt_atTop 0)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcard := Shared.mul_card_le_of_modEq (F := prefixMembers (S n) ⌊τ * n⌋₊)
    (A := leastPositive (S n)) (B := ⌊τ * n⌋₊) (e := e)
    (fun z hz => ⟨by exact_mod_cast leastPositive_le_of_mem_prefixMembers hz,
      by exact_mod_cast (mem_prefixMembers.mp hz).1.2⟩)
    (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp (by
      rw [hn z (mem_prefixMembers.mp hz).2 (mem_prefixMembers.mp hz).1.2,
        hn z' (mem_prefixMembers.mp hz').2 (mem_prefixMembers.mp hz').1.2]))
  have hcard' : (e : ℝ) * semigroupPrefixCard (S n) ⌊τ * n⌋₊ ≤
      max 0 ((⌊τ * n⌋₊ : ℝ) - leastPositive (S n) + e) := by
    rw [← card_prefixMembers]
    exact_mod_cast hcard
  calc (e : ℝ) * prefixDensity (S n) n τ = e * semigroupPrefixCard (S n) ⌊τ * n⌋₊ / n := by
        rw [prefixDensity, mul_div_assoc]
    _ ≤ max 0 ((⌊τ * n⌋₊ : ℝ) - leastPositive (S n) + e) / n :=
        div_le_div_of_nonneg_right hcard' hn'.le
    _ = max 0 ((⌊τ * n⌋₊ : ℝ) / n - (leastPositive (S n) : ℝ) / n + e / n) := by
        rw [← max_div_div_right hn'.le, zero_div, add_div, sub_div]

/-- **Purity from a saturated triple at class 210.** Let cutoffs `t₂ ≤ t₁ ≤ t₀` with `t₂ ≥ 0`,
`2t₀ ≤ 1 + a` and `t₀ + t₁ + t₂ ≤ 1 + a` carry windows of length `a` of total `a + δ` with
`δ > 0`. Then `8 P(τ) ≤ τ - a` at every `a ≤ τ ≤ 1` below `1 - (t₀ + t₁ + t₂) + 2a + 8δ`: the
triple saturates with index `e ≥ 8`, and the members below its purity height have label zero. -/
theorem triple_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t₀ t₁ t₂ δ : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a) (h21 : t₂ ≤ t₁)
    (h10 : t₁ ≤ t₀) (h2 : 0 ≤ t₂) (h0 : 2 * t₀ ≤ 1 + a) (hsum : t₀ + t₁ + t₂ ≤ 1 + a)
    (hδ : 0 < δ)
    (hZ : windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ = a + δ) :
    ∀ τ : ℝ, a ≤ τ → τ ≤ 1 → τ < 1 - (t₀ + t₁ + t₂) + 2 * a + 8 * δ → 8 * P τ ≤ τ - a := by
  intro τ haτ hτ1 hτH
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set t : Fin 3 → ℝ := ![t₀, t₁, t₂] with ht
  have ht0 (i : Fin 3) : 0 ≤ t i ∧ 2 * t i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [ht] <;> linarith
  have htsum : ∑ i, t i = t₀ + t₁ + t₂ := by simp [ht, Fin.sum_univ_three]
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 t
    hP.toIsProfile hy hone (by linarith) (fun i => (ht0 i).1) (by rw [htsum]; linarith)
  obtain ⟨e, -, -, θ, he0, -, hθ, -, ⟨-, hed, he4⟩, -, -, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a δ t T hP h210 hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by simpa [ht, Fin.sum_univ_three] using hZ) hδ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) ht0)
  rw [htsum] at hpure
  have hH : τ < 1 - (t₀ + t₁ + t₂) + 2 * a + e * δ := by
    have := mul_le_mul_of_nonneg_right he8 hδ.le
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have h := mul_profile_le_of_label_zero hP hτ0 (label_zero_of_pure hl hθ hτ0 hτ1 hH hpure)
  rw [max_eq_right (by linarith)] at h
  have := mul_le_mul_of_nonneg_right he8 (profile_nonneg hP.toIsProfile τ)
  linarith

/-- **Two top windows.** On even targets, cutoffs `0 ≤ t' ≤ t` with `t' ≤ 1`,
`2t + t' ≤ 1 + Y` and `t' ≤ 1 - (2t + t') + 2Y` have `2 Z_Y(t) + Z_Y(t') ≤ Y` for every actual
period of scale `Y`. An excess saturates the triple `(t, t, t')`, whose slot `t'` lies below the
purity height and so has support `{0}`. The two slots at `t` then share a support `A` with
`2|A| = e` whose sumset misses the even target, against the half-word bound. -/
theorem twoTop_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {y : ℕ → ℕ}
    {Y t t' : ℝ} (hP : StandingProfile U S P a) (h2 : ∀ᶠ n in U, 2 ∣ n)
    (hy : IsActualPeriod U S y Y) (ht' : 0 ≤ t') (htt : t' ≤ t) (ht1 : t' ≤ 1)
    (hsum : 2 * t + t' ≤ 1 + Y) (hpure : t' ≤ 1 - (2 * t + t') + 2 * Y) :
    2 * windowMass P Y t + windowMass P Y t' ≤ Y := by
  classical
  by_contra! hgt
  have hl := hP.le_atTop
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![t, t, t'] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i := by
    fin_cases i <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 2 * t + t' := by simp [htv, Fin.sum_univ_three, two_mul]
  obtain ⟨T, hTle, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P y Y (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith) htv0 (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, -, ⟨hA0, hAcard, hsumA, hnestA⟩, -, -, hpureS⟩ :=
    T3.saturatedTriple 2 U S P a y Y (2 * windowMass P Y t + windowMass P Y t' - Y) tv T hP h2 hy
      hTlim hbudget (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three]
        ring) (by linarith)
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  rw [htvsum] at hpureS
  -- The slot `t'` has label zero.
  have hlab := label_zero_of_pure hl hθ ht' ht1 (by nlinarith) hpureS
  have hA2 : A 2 = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hA0 2, fun x hx => ?_⟩
    obtain ⟨n, hn, hln⟩ := (hev.and hlab).exists
    obtain ⟨hdvd, -, himg, -⟩ := hn
    rw [← himg 2] at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    unfold rowResidues at hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    rw [ZMod.cast_natCast hdvd]
    refine hln z hzS ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT)).trans (Nat.le_floor ?_))
    simpa [htv] using hTle 2 n
  have hA1 : A 1 = A 0 := (hnestA 1 0 le_rfl).antisymm (hnestA 0 1 le_rfl)
  have hcard : 2 * (A 0).card = e := by
    rw [Fin.sum_univ_three, hA1, hA2, Finset.card_singleton] at hAcard
    omega
  -- The two slots at `t` miss the target.
  have hbC : b ∉ A 0 + A 0 := by
    intro hb
    obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := Finset.mem_add.mp hb
    have : b ∈ sumFinset A := (OpenMathAgents.mem_sumFinset_iff A b).mpr
      ⟨![c₁, c₂, 0], fun i => by
        fin_cases i
        exacts [hc₁, hA1 ▸ hc₂, hA0 2], by simp [Fin.sum_univ_three, hc]⟩
    exact (hsumA b).mp this rfl
  obtain ⟨n, hn, hdn⟩ := (hev.and h2).exists
  have := (halfWordZMod e n (A 0) (by rw [hn.2.1]; exact hbC)).2 ⟨(A 0).card, by omega⟩
    (even_iff_two_dvd.mpr hdn)
  omega

/-- **A dense prefix reaches the target.** On even targets, a standing profile of scale `a > 0`
and a cutoff `c ≥ 0` with `5a + 2c < 1`, `22a + 2c < 3` and `a < 7 P(c)` has
`3 P(c) ≤ c - a`. Otherwise the prefix `S ∩ [1, c n]` has width below `3 P(c)`, so its Lev type
is `(1,1)`, `(1,2)` or `(2,1)`. The Lev intervals of its `k`-fold sums with `k ≥ 7` on the
target's lattice grow by more than the step `a` or `2a`, so one of them starts below the target
and ends above it. -/
theorem three_mul_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (h2 : ∀ᶠ n in U, 2 ∣ n) (ha : 0 < a) (hc : 0 ≤ c)
    (h1 : 5 * a + 2 * c < 1) (h3 : 22 * a + 2 * c < 3) (h7 : a < 7 * P c) :
    3 * P c ≤ c - a := by
  classical
  by_contra! hw
  have hm : 0 < P c := by linarith
  obtain ⟨d, j, ρ, b, hd, hj, hab, hbc, hwLo, hhit⟩ := T3.prefixLev hP hc hm
  have hjd : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hjd
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hjd
  -- The last multiple `k₀ + σ M` on the lattice whose Lev interval starts below the target.
  have hfind (k₀ σ : ℕ) (hσ : 0 < σ) (hk₀ : 2 * j ≤ k₀)
      (hρ : ∀ M : ℕ, ∀ᶠ n : ℕ in U, (n : ZMod d) = ((k₀ + σ * M : ℕ) : ZMod d) * ρ)
      (hlo : (k₀ : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1)
      (hgap : σ * a < (k₀ - 4 * j) * (b - a) + 2 * j * (j + 1) * d * P c) : False := by
    have hσa : (0 : ℝ) < σ * a := mul_pos (by exact_mod_cast hσ) ha
    set r := (1 - ((k₀ : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c)) / (σ * a) with hr
    have hr0 : 0 < r := div_pos (by linarith) hσa
    have hrσ : r * (σ * a) = 1 - ((k₀ : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c) :=
      div_mul_cancel₀ _ hσa.ne'
    have hceil : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr0).ne'
    set M := ⌈r⌉₊ - 1 with hM
    have hM1 : (M : ℝ) + 1 = ⌈r⌉₊ := by
      rw [hM, Nat.cast_sub hceil, Nat.cast_one, sub_add_cancel]
    have hMlt : (M : ℝ) < r := by linarith [Nat.ceil_lt_add_one hr0.le]
    have hMge : r ≤ (M : ℝ) + 1 := by
      rw [hM1]
      exact Nat.le_ceil r
    have hw0 : 0 ≤ b - a := by linarith
    have hσM : (0 : ℝ) ≤ σ * M := by positivity
    have hgapk := mul_le_mul_of_nonneg_right
      (show (k₀ : ℝ) - 4 * j ≤ k₀ + σ * M - 4 * j by linarith) hw0
    have hlt := mul_lt_mul_of_pos_left hMlt hσa
    have hge := mul_le_mul_of_nonneg_left hMge hσa.le
    have hlo' : ((k₀ + σ * M : ℕ) : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1 := by
      push_cast
      nlinarith
    have hhi' : 1 < ((k₀ + σ * M : ℕ) : ℝ) * a + (((k₀ + σ * M : ℕ) : ℝ) - 2 * j) * (b - a) +
        j * (j + 1) * d * P c := by
      push_cast
      nlinarith
    rcases hhit (k₀ + σ * M) (by omega) (hρ M) with h | h <;> linarith
  interval_cases d <;> interval_cases j
  · -- Type `(1,1)`: multiples from `7` on, with step `a`.
    norm_num at hwLo
    exact hfind 7 1 one_pos (by norm_num)
      (fun _ => Eventually.of_forall fun _ => Subsingleton.elim _ _) (by norm_num; linarith)
      (by norm_num; linarith)
  · -- Type `(1,2)`: multiples from `7` on, with step `a`.
    norm_num at hwLo
    exact hfind 7 1 one_pos (by norm_num)
      (fun _ => Eventually.of_forall fun _ => Subsingleton.elim _ _) (by norm_num; linarith)
      (by norm_num; linarith)
  · -- Type `(2,1)`: even multiples from `8` on, with step `2a`.
    norm_num at hwLo
    refine hfind 8 2 two_pos (by norm_num) (fun M => ?_) (by norm_num; linarith)
      (by norm_num; linarith)
    filter_upwards [h2] with n hn
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr hn,
      (ZMod.natCast_eq_zero_iff (8 + 2 * M) 2).mpr (by omega), zero_mul]
  · omega

/-- **Row 18 at middle minima.** On multiples of 210 with `s ∈ [2/5, 5/12]`, a standing
profile of scale `s/4 ≤ a ≤ s/3` has `P(s) ≤ s/4`. -/
theorem profile_le_middle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 5 / 12) (has : s / 4 ≤ a) (has' : a ≤ s / 3) : P s ≤ s / 4 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  have h2 : ∀ᶠ n in U, 2 ∣ n := h210.mono fun n hn => (by norm_num : 2 ∣ 210).trans hn
  -- The half-pair bound, whose tail gate follows from the budget.
  have hpair (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + a) :
      P u - P (u - a) + (P v - P (v - a)) ≤ a / 2 :=
    T3.quarterPairCap_le hP h210 hlo hhi hR hy hu huv hbud (by linarith)
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  have hmono := profile_monotone hP.toIsProfile
  have e₂ : s - a - a = s - 2 * a := by ring
  have e₃ : s - 2 * a - a = s - 3 * a := by ring
  have hz3 := hzero (s - 3 * a) (by linarith)
  -- `P(s - a) ≤ a/2` and `P(s) - P(s - a) ≤ a/2`.
  have hQ₁ : P (s - a) ≤ a / 2 := by
    have h := hpair (s - 2 * a) (s - a) (by linarith) (by linarith) (by linarith)
    rw [e₃, e₂, hz3] at h
    linarith
  have hz₀ : P s - P (s - a) ≤ a / 2 := T3.windowMass_le_half hP ha (by linarith)
  have hQ₂ : 0 ≤ P (s - 2 * a) := profile_nonneg hP.toIsProfile _
  have hQ₂₁ : P (s - 2 * a) ≤ P (s - a) := hmono (by linarith)
  -- The triple `(s, s - a, s - a)` with `U' = z₀ + 2 z₁`.
  have htripleU (δ : ℝ) (hδ : 0 < δ) (hU : P s + P (s - a) - 2 * P (s - 2 * a) = a + δ) :
      ∀ τ : ℝ, a ≤ τ → τ ≤ 1 → τ < 1 - 3 * s + 4 * a + 8 * δ → 8 * P τ ≤ τ - a := by
    intro τ h₁ h₂ h₃
    refine triple_pure hP h210 ha (t₀ := s) (t₁ := s - a) (t₂ := s - a) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) hδ ?_ τ h₁ h₂ (by linarith)
    simp only [windowMass]
    rw [e₂]
    linarith
  rcases le_or_gt ((3 * s - 1) / 2) a with hD | hD
  · -- Three windows through `t = min(s, (1 + 5a)/4)`.
    set t := min s ((1 + 5 * a) / 4) with ht
    have hts : t ≤ s := min_le_left _ _
    have htb : t ≤ (1 + 5 * a) / 4 := min_le_right _ _
    have ht2 : 2 * a ≤ t := le_min (by linarith) (by linarith)
    have h₁ := hpair (t - 2 * a) t (by linarith) (by linarith) (by linarith)
    have h₂ := hpair (t - a) (t - a) (by linarith) le_rfl (by linarith)
    rw [show t - 2 * a - a = t - 3 * a by ring, hzero (t - 3 * a) (by linarith)] at h₁
    rw [show t - a - a = t - 2 * a by ring] at h₂
    have hsub := profile_sub_le hP.toIsProfile hts
    rcases min_cases s ((1 + 5 * a) / 4) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  rcases le_or_gt a ((4 * s - 1) / 6) with ha₁ | ha₁
  · -- The two saturated triples at class 210.
    have hfinal (g : ℝ) (hg0 : 0 ≤ g) (hgU : a + g < P s + P (s - a) - 2 * P (s - 2 * a))
        (hg : 27 * s - 33 * a - 7 ≤ 56 * g) : False := by
      have hpure := htripleU (P s + P (s - a) - 2 * P (s - 2 * a) - a) (by linarith) (by ring)
      set τ := min (s - a) (1 - 3 * s + 4 * a + 8 * g) with hτ
      have hτ₁ : τ ≤ s - a := min_le_left _ _
      have hτ₂ : τ ≤ 1 - 3 * s + 4 * a + 8 * g := min_le_right _ _
      have h8 := hpure τ (le_min (by linarith) (by linarith)) (by linarith) (by linarith)
      have hsub := profile_sub_le hP.toIsProfile hτ₁
      rcases min_cases (s - a) (1 - 3 * s + 4 * a + 8 * g) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    rcases le_or_gt (P (s - 2 * a)) ((s - 3 * a) / 8) with hp | hp
    · exact hfinal ((s - 3 * a) / 4) (by linarith) (by linarith) (by linarith)
    · -- The triple `(s, s, s - 2a)` caps `2 z₀ + z₂` at `a + (4s - 1 - 6a)/8`.
      have hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a + (4 * s - 1 - 6 * a) / 8 := by
        by_contra! hV
        have h8 := triple_pure hP h210 ha (t₀ := s) (t₁ := s) (t₂ := s - 2 * a)
          (δ := 2 * (P s - P (s - a)) + P (s - 2 * a) - a) (by linarith) le_rfl (by linarith)
          (by linarith) (by linarith) (by linarith)
          (by simp only [windowMass]; rw [e₃, hz3]; ring) (s - 2 * a) (by linarith)
          (by linarith) (by linarith)
        linarith
      exact hfinal (s / 4 + 1 / 4 - 3 * a) (by linarith) (by linarith) (by linarith)
  rcases le_or_gt a ((1 - s) / 5) with ha₅ | ha₅
  · -- Two top windows and the triple `(s, s - a, s - a)`, then Lev at `s - 2a`.
    have hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a := by
      have h := twoTop_le hP h2 hy (t := s) (t' := s - 2 * a) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      simp only [windowMass] at h
      rw [e₃, hz3] at h
      linarith
    have hU : P s + P (s - a) - 2 * P (s - 2 * a) ≤ a := by
      by_contra! hU
      have hpure := htripleU (P s + P (s - a) - 2 * P (s - 2 * a) - a) (by linarith) (by ring)
      have h₂ := hpure (s - 2 * a) (by linarith) (by linarith) (by linarith)
      have h₁ := hpure (s - a) (by linarith) (by linarith) (by linarith)
      linarith
    have hlev := three_mul_profile_le hP h2 ha (c := s - 2 * a) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith
  · -- The pair `(t - a, t)` at `t = (1 + 3a)/4` and reflection of the shell `(t, s]`.
    have h₁ := hpair ((1 + 3 * a) / 4 - a) ((1 + 3 * a) / 4) (by linarith) (by linarith)
      (by linarith)
    rw [show (1 + 3 * a) / 4 - a - a = (1 + 3 * a) / 4 - 2 * a by ring,
      hzero ((1 + 3 * a) / 4 - 2 * a) (by linarith)] at h₁
    have hshell := T3.shell_le_of_reflect (s := s) (δ :=s - (1 + 3 * a) / 4) 2 hP (by linarith)
      (by linarith)
    rw [sub_sub_cancel] at hshell
    have hmax := hshell.trans (max_le
      (show s - (1 - ((2 : ℕ) : ℝ) * a) / 2 ≤ s / 4 - a / 2 by push_cast; linarith)
      (show (1 - ((2 : ℕ) : ℝ) * a) / 2 - s + (s - (1 + 3 * a) / 4) ≤ s / 4 - a / 2 by
        push_cast; linarith))
    linarith

end Erdos361.Row18
