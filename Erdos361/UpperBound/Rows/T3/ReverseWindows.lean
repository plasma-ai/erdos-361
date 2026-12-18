module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reversed windows

At a positive minimum scale `a` the least positive member is an actual period of scale `a`, so
the prefix through a cutoff `c ≤ (K + 1) a` is covered by the `K` windows of length `a` through
`c, c - a, …, c - (K - 1) a`: their masses telescope to `P(c) - P(c - K a)`, and the profile
vanishes below the scale. Reversing the list pairs the window through `c - i a` with the one
through `c - (K - 1 - i) a`, of common total cutoff `2c - (K - 1) a`, a middle window being
paired with itself. If every pair carries at most half a period, the prefix has mass at most
`K a / 4`. A top shell `(s - δ, s]` left above the windows costs
at most its width, and at most `max(s - c, c - s + δ)` with `c = (1 - j a)/2` by reflection in the
omitted target `n - j x_n`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T3

open Shared

/-- The `K` windows of length `a` through `c, c - a, …` telescope to `P(c) - P(c - K a)`. -/
theorem sum_windowMass_range (P : ℝ → ℝ) (a c : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, windowMass P a (c - i * a) = P c - P (c - K * a) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, windowMass]
    push_cast
    ring_nf

/-- **Reversed windows.** At a positive scale `a` with `c ≤ (K + 1) a`, if every reversed pair
of windows through `c - i a` and `c - (K - 1 - i) a` has total mass at most `a / 2`, the prefix
through `c` has mass at most `K a / 4`. -/
theorem profile_le_of_reversePairs {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} {K : ℕ} (hP : StandingProfile l S P a) (hc : c ≤ (K + 1) * a)
    (hpair : ∀ i < K, windowMass P a (c - i * a) +
      windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) ≤ a / 2) :
    P c ≤ K * a / 4 := by
  have hzero : P (c - K * a) = 0 :=
    profileZeroBelowScale l S P a hP.toIsProfile hP.scale _ (by linarith)
  have hsum := sum_windowMass_range P a c K
  rw [hzero, sub_zero] at hsum
  have hrev : ∑ i ∈ Finset.range K, windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) =
      ∑ i ∈ Finset.range K, windowMass P a (c - i * a) :=
    Finset.sum_range_reflect (fun i : ℕ => windowMass P a (c - i * a)) K
  have hle := Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  linarith

/-- **Reversed windows with a trimmed top.** If the windows through `s - δ` satisfy the reversed
pair bound and `s - δ ≤ (K + 1) a`, the prefix through `s` has mass at most `K a / 4 + δ`, the top
shell `(s - δ, s]` costing at most its width. -/
theorem profile_le_of_reversePairs_trim {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s δ : ℝ} {K : ℕ} (hP : StandingProfile l S P a) (hδ : 0 ≤ δ)
    (hc : s - δ ≤ (K + 1) * a)
    (hpair : ∀ i < K, windowMass P a (s - δ - i * a) +
      windowMass P a (s - δ - ((K - 1 - i : ℕ) : ℝ) * a) ≤ a / 2) :
    P s ≤ K * a / 4 + δ := by
  have h₁ := profile_le_of_reversePairs hP hc hpair
  have h₂ := profile_sub_le hP.toIsProfile (by linarith : s - δ ≤ s)
  linarith

/-- The reversed pair through `c - i a` and `c - (K - 1 - i) a` has total cutoff
`2c - (K - 1) a`. -/
theorem reversePair_sum {a c : ℝ} {K i : ℕ} (hi : i < K) :
    (c - i * a) + (c - ((K - 1 - i : ℕ) : ℝ) * a) = 2 * c - ((K : ℝ) - 1) * a := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Reflection in `n - j x_n`.** At scale `a`, the target `n - j x_n` is omitted, since
`j x_n` is a member. So an interval `[α, β]` symmetric about `(1 - j a)/2`, with `α > 0`, carries
at most half its width: a member and its reflection cannot both lie in it. -/
theorem profile_sub_le_of_reflect {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a α β : ℝ} {j : ℕ} (hP : StandingProfile l S P a) (hα : 0 < α) (hαβ : α ≤ β)
    (hsym : α + β = 1 - j * a) : P β - P α ≤ (β - α) / 2 := by
  classical
  rcases hαβ.eq_or_lt with rfl | hlt
  · simp
  have hl := hP.le_atTop
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)
  have hβ0 : 0 ≤ β := by linarith
  -- The reflection target `N n = n - j x_n`.
  let N (n : ℕ) : ℕ := n - j * leastPositive (S n)
  have hjx : Tendsto (fun n => ((j * leastPositive (S n) : ℕ) : ℝ) / n) l (𝓝 (j * a)) := by
    refine (hP.scale.const_mul (j : ℝ)).congr fun n => ?_
    push_cast
    ring
  have hjxlt : ∀ᶠ n in l, ((j * leastPositive (S n) : ℕ) : ℝ) / n < 1 :=
    hjx.eventually (gt_mem_nhds (by linarith))
  have hNcast : ∀ᶠ n in l, (N n : ℝ) = n - ((j * leastPositive (S n) : ℕ) : ℝ) ∧
      j * leastPositive (S n) ≤ n := by
    filter_upwards [hjxlt, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : ((j * leastPositive (S n) : ℕ) : ℝ) ≤ n := ((div_lt_one hn').mp hn).le
    have hle' : j * leastPositive (S n) ≤ n := by exact_mod_cast hle
    exact ⟨by rw [Nat.cast_sub hle'], hle'⟩
  have hN : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 (1 - j * a)) := by
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
    refine (hone.sub hjx).congr' ?_
    filter_upwards [hNcast] with n hn
    rw [hn.1, sub_div]
  -- The members in `(α n, β n]` and their count.
  let A (n : ℕ) : Finset ℕ := (Finset.Ioc ⌊α * n⌋₊ ⌊β * n⌋₊).filter (· ∈ S n)
  have hAcard (n : ℕ) :
      ((A n).card : ℝ) / n = prefixDensity (S n) n β - prefixDensity (S n) n α := by
    have hfl : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg n))
    rw [prefixDensity, prefixDensity, ← sub_div, semigroupPrefixCard_eq_add (S n) hfl]
    push_cast
    ring
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) l (𝓝 (P β - P α)) := by
    simp only [hAcard]
    exact (hP.tendsto β).sub (hP.tendsto α)
  have hu : Tendsto (fun n : ℕ => ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) / n) l (𝓝 α) :=
    tendsto_div_of_abs_sub_le (K := 3) hl (Eventually.of_forall fun n => by
      have := abs_floor_sub_le hα.le n
      push_cast
      rw [abs_le] at this ⊢
      constructor <;> linarith)
  have hv : Tendsto (fun n : ℕ => (⌊β * n⌋₊ : ℝ) / n) l (𝓝 β) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hβ0))
  have hreflect := mass_le_of_reflect hl (S := S) (A := A) (N := N)
    (u := fun n => ⌊α * n⌋₊ + 1) (v := fun n => ⌊β * n⌋₊) (e := 1) one_pos hA hN hu hv (by
      have hgap : ∀ᶠ n : ℕ in l, ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) / n < β :=
        hu.eventually (gt_mem_nhds hlt)
      have hvN : ∀ᶠ n : ℕ in l, 0 < (N n : ℝ) / n - (⌊β * n⌋₊ : ℝ) / n :=
        (hN.sub hv).eventually (lt_mem_nhds (by linarith))
      filter_upwards [hP.omits, hNcast, hgap, hvN, hl (eventually_gt_atTop 0)]
        with n hnS hNn hgapn hvNn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      refine ⟨fun hNS => hnS ?_, ?_, ?_, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
      · have hjS : j * leastPositive (S n) ∈ S n := by
          have hx : leastPositive (S n) ∈ S n ∨ leastPositive (S n) = 0 := by
            by_cases hne : {x | 0 < x ∧ x ∈ S n}.Nonempty
            · exact Or.inl (Nat.sInf_mem hne).2
            · right
              rw [Set.not_nonempty_iff_eq_empty] at hne
              rw [leastPositive, hne, Nat.sInf_empty]
          rcases hx with hx | hx
          · simpa using (S n).nsmul_mem hx j
          · rw [hx, mul_zero]
            exact (S n).zero_mem
        have := (S n).add_mem hNS hjS
        rwa [Nat.sub_add_cancel hNn.2] at this
      · have h₁ : ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) < β * n := (div_lt_iff₀ hn').mp hgapn
        exact Nat.le_floor h₁.le
      · have h₁ : (⌊β * n⌋₊ : ℝ) / n < N n / n := by linarith
        exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp h₁).le
      · obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hzI
        exact ⟨hzS, hz₁, hz₂, Subsingleton.elim _ _⟩)
  rw [show 1 - j * a - β = α by linarith, show 1 - j * a - α = β by linarith, min_self,
    max_self] at hreflect
  push_cast at hreflect
  linarith

/-- **The top shell by reflection**. The shell `(s - δ, s]` has mass
at most `max(s - c, c - s + δ)` with `c = (1 - j a)/2`: its part symmetric about `c` carries at
most half its width, and the rest at most its width. -/
theorem shell_le_of_reflect {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s δ : ℝ} (j : ℕ) (hP : StandingProfile l S P a) (hδ : 0 ≤ δ) (hsδ : 0 < s - δ) :
    P s - P (s - δ) ≤ max (s - (1 - j * a) / 2) ((1 - j * a) / 2 - s + δ) := by
  have hm := le_max_left (s - (1 - j * a) / 2) ((1 - j * a) / 2 - s + δ)
  have hM := le_max_right (s - (1 - j * a) / 2) ((1 - j * a) / 2 - s + δ)
  have hwidth := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  by_cases h1 : (1 - j * a) / 2 ≤ s - δ
  · linarith
  by_cases h2 : s ≤ (1 - j * a) / 2
  · linarith
  push Not at h1 h2
  by_cases h3 : s - δ ≤ 1 - j * a - s
  · have hr := profile_sub_le_of_reflect (α := 1 - j * a - s) (β := s) hP (by linarith)
      (by linarith) (by ring)
    have hw := profile_sub_le hP.toIsProfile h3
    linarith
  · have hr := profile_sub_le_of_reflect (α := s - δ) (β := 1 - j * a - (s - δ)) hP hsδ
      (by linarith) (by ring)
    have hw := profile_sub_le hP.toIsProfile (show 1 - j * a - (s - δ) ≤ s by linarith)
    linarith

/-- **Reflection in `n - y_n`** for members `y n` of scale `Y`: the target `n - y n` is omitted,
so an interval `[α, β]` symmetric about `(1 - Y)/2`, with `α > 0`, carries at most half its
width. -/
theorem profile_sub_le_of_reflect_mem {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a α β Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile l S P a)
    (hy : ∀ᶠ n in l, y n ∈ S n) (hY : Tendsto (fun n => (y n : ℝ) / n) l (𝓝 Y)) (hα : 0 < α)
    (hαβ : α ≤ β) (hsym : α + β = 1 - Y) : P β - P α ≤ (β - α) / 2 := by
  classical
  rcases hαβ.eq_or_lt with rfl | hlt
  · simp
  have hl := hP.le_atTop
  have hβ0 : 0 ≤ β := by linarith
  -- The reflection target `N n = n - y n`.
  let N (n : ℕ) : ℕ := n - y n
  have hylt : ∀ᶠ n in l, (y n : ℝ) / n < 1 := hY.eventually (gt_mem_nhds (by linarith))
  have hNcast : ∀ᶠ n in l, (N n : ℝ) = n - (y n : ℝ) ∧ y n ≤ n := by
    filter_upwards [hylt, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : (y n : ℝ) ≤ n := ((div_lt_one hn').mp hn).le
    have hle' : y n ≤ n := by exact_mod_cast hle
    exact ⟨by rw [Nat.cast_sub hle'], hle'⟩
  have hN : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 (1 - Y)) := by
    have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
      tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
    refine (hone.sub hY).congr' ?_
    filter_upwards [hNcast] with n hn
    rw [hn.1, sub_div]
  -- The members in `(α n, β n]` and their count.
  let A (n : ℕ) : Finset ℕ := (Finset.Ioc ⌊α * n⌋₊ ⌊β * n⌋₊).filter (· ∈ S n)
  have hAcard (n : ℕ) :
      ((A n).card : ℝ) / n = prefixDensity (S n) n β - prefixDensity (S n) n α := by
    have hfl : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg n))
    rw [prefixDensity, prefixDensity, ← sub_div, semigroupPrefixCard_eq_add (S n) hfl]
    push_cast
    ring
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) l (𝓝 (P β - P α)) := by
    simp only [hAcard]
    exact (hP.tendsto β).sub (hP.tendsto α)
  have hu : Tendsto (fun n : ℕ => ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) / n) l (𝓝 α) :=
    tendsto_div_of_abs_sub_le (K := 3) hl (Eventually.of_forall fun n => by
      have := abs_floor_sub_le hα.le n
      push_cast
      rw [abs_le] at this ⊢
      constructor <;> linarith)
  have hv : Tendsto (fun n : ℕ => (⌊β * n⌋₊ : ℝ) / n) l (𝓝 β) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hβ0))
  have hreflect := mass_le_of_reflect hl (S := S) (A := A) (N := N)
    (u := fun n => ⌊α * n⌋₊ + 1) (v := fun n => ⌊β * n⌋₊) (e := 1) one_pos hA hN hu hv (by
      have hgap : ∀ᶠ n : ℕ in l, ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) / n < β :=
        hu.eventually (gt_mem_nhds hlt)
      have hvN : ∀ᶠ n : ℕ in l, 0 < (N n : ℝ) / n - (⌊β * n⌋₊ : ℝ) / n :=
        (hN.sub hv).eventually (lt_mem_nhds (by linarith))
      filter_upwards [hP.omits, hNcast, hgap, hvN, hy, hl (eventually_gt_atTop 0)]
        with n hnS hNn hgapn hvNn hyn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      refine ⟨fun hNS => hnS ?_, ?_, ?_, 0, Subsingleton.elim _ _, fun z hz => ?_⟩
      · have := (S n).add_mem hNS hyn
        rwa [Nat.sub_add_cancel hNn.2] at this
      · have h₁ : ((⌊α * n⌋₊ + 1 : ℕ) : ℝ) < β * n := (div_lt_iff₀ hn').mp hgapn
        exact Nat.le_floor h₁.le
      · have h₁ : (⌊β * n⌋₊ : ℝ) / n < N n / n := by linarith
        exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp h₁).le
      · obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hzI
        exact ⟨hzS, hz₁, hz₂, Subsingleton.elim _ _⟩)
  rw [show 1 - Y - β = α by linarith, show 1 - Y - α = β by linarith, min_self,
    max_self] at hreflect
  push_cast at hreflect
  linarith

/-- **The top shell reflected in `n - y_n`.** For members `y n` of scale `Y`, the shell
`(s - δ, s]` has mass at most `max(s - c, c - s + δ)` with `c = (1 - Y)/2`. -/
theorem shell_le_of_reflect_mem {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s δ Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile l S P a)
    (hy : ∀ᶠ n in l, y n ∈ S n) (hY : Tendsto (fun n => (y n : ℝ) / n) l (𝓝 Y)) (hδ : 0 ≤ δ)
    (hsδ : 0 < s - δ) : P s - P (s - δ) ≤ max (s - (1 - Y) / 2) ((1 - Y) / 2 - s + δ) := by
  have hm := le_max_left (s - (1 - Y) / 2) ((1 - Y) / 2 - s + δ)
  have hM := le_max_right (s - (1 - Y) / 2) ((1 - Y) / 2 - s + δ)
  have hwidth := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  by_cases h1 : (1 - Y) / 2 ≤ s - δ
  · linarith
  by_cases h2 : s ≤ (1 - Y) / 2
  · linarith
  push Not at h1 h2
  by_cases h3 : s - δ ≤ 1 - Y - s
  · have hr := profile_sub_le_of_reflect_mem (α := 1 - Y - s) (β := s) hP hy hY (by linarith)
      (by linarith) (by ring)
    have hw := profile_sub_le hP.toIsProfile h3
    linarith
  · have hr := profile_sub_le_of_reflect_mem (α := s - δ) (β := 1 - Y - (s - δ)) hP hy hY hsδ
      (by linarith) (by ring)
    have hw := profile_sub_le hP.toIsProfile (show 1 - Y - (s - δ) ≤ s by linarith)
    linarith

end Erdos361.T3
