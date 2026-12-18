module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A7.Main
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row14.Reversed
import Erdos361.UpperBound.Rows.Row18.LeftMiddle
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Rows.T3.Truncate
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Row 14 on `[2/5, 29/70]`

On multiples of 30
with `s ∈ [2/5, 29/70]`, write `B = (3s - 1/2)/7` and `D = 4s - 1 - 4B`. Every standing profile
of positive scale `a` has `P(s) ≤ B`:

1. `a ≤ 1/16`: the small-scale bound (`Row14.profile_le_ticket`).
2. `1/16 ≤ a ≤ B` and `D/2 ≤ a ≤ s/3`: reversed windows (`Row14.profile_le_reversed`) with
   `K = 6, 5, 4` on `[1/16, 2B/3]`, `[2B/3, 4B/5]`, `[4B/5, B]` and `K = 3` on `[D/2, s/3]`,
   trimmed by `δ = (s - 1/4 - (2K - 1) a/4)₊`.
3. `B ≤ a ≤ D/2`: the mixed triples `V = 2z₀ + z₂` and `U = z₀ + 2z₁` of the three windows
   through `s`, with purity of index at least 7 on class 30 (`Row14.profile_le_mixed`).
4. `a ≥ s/3`: anchor A7, since `s/4 ≤ B` for `s ≥ 2/5`.

Truncation (`T3.scaledPrefixBound_of_pos`) extends the bound to scale zero. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared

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

/-- **Purity from a saturated triple at class 30.** Let cutoffs `t₂ ≤ t₁ ≤ t₀` with `t₂ ≥ 0`,
`2t₀ ≤ 1 + a` and `t₀ + t₁ + t₂ ≤ 1 + a` carry windows of length `a` of total `a + δ` with
`δ > 0`. Then `7 P(τ) ≤ τ - a` at every `a ≤ τ ≤ 1` below `1 - (t₀ + t₁ + t₂) + 2a + 7δ`: the
triple saturates with index `e ≥ 7`, and the members below its purity height have label zero. -/
theorem triple_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t₀ t₁ t₂ δ : ℝ}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (ha : 0 < a) (h21 : t₂ ≤ t₁)
    (h10 : t₁ ≤ t₀) (h2 : 0 ≤ t₂) (h0 : 2 * t₀ ≤ 1 + a) (hsum : t₀ + t₁ + t₂ ≤ 1 + a)
    (hδ : 0 < δ)
    (hZ : windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ = a + δ) :
    ∀ τ : ℝ, a ≤ τ → τ ≤ 1 → τ < 1 - (t₀ + t₁ + t₂) + 2 * a + 7 * δ → 7 * P τ ≤ τ - a := by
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
    T3.saturatedTriple 30 U S P a _ a δ t T hP h30 hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by simpa [ht, Fin.sum_univ_three] using hZ) hδ
  have he7 : (7 : ℝ) ≤ e := by
    exact_mod_cast T3.seven_le_of_not_dvd_30 he0 hed (he4 (by norm_num) ht0)
  rw [htsum] at hpure
  have hH : τ < 1 - (t₀ + t₁ + t₂) + 2 * a + e * δ := by
    have := mul_le_mul_of_nonneg_right he7 hδ.le
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have h := Row18.mul_profile_le_of_label_zero hP hτ0
    (label_zero_of_pure hl hθ hτ0 hτ1 hH hpure)
  rw [max_eq_right (by linarith)] at h
  have := mul_le_mul_of_nonneg_right he7 (profile_nonneg hP.toIsProfile τ)
  linarith

/-- **Row 14 on a mixed triangle, with explicit gates**. On multiples
of 30 with `s ∈ [2/5, 11/24]` and `a ≥ B = (3s - 1/2)/7`, take `d ≥ (4s - 1 - 6a)₊/7` and
`q ≥ (2a - 2B + d)₊`, and put `p = (s - 3a)/7`. If `z₂ > p`, purity of `V` caps `V ≤ a + d`, so
`z₂ < q` and `U > a + g₂` with `g₂ = 2B - 3a/2 - d/2 - 3q/2`; otherwise `U > a + g₁` with
`g₁ = 2B - 3a/2 - 2p`. Purity of `U` up to `1 - 3s + 4a + 7g` then bounds `P(s - a)`, and
`P(s) ≤ B` follows when, for `g = g₁` and `g = g₂`, `g ≥ 0`, the purity height is at least `a`
and `a/2 + (s - 2a)/7 + 6(4s - 1 - 5a - 7g)/7 ≤ B`, together with `a/2 + (s - 2a)/7 ≤ B`. -/
theorem profile_le_mixedWith {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (d q : ℝ) (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (haB : (3 * s - 1 / 2) / 7 ≤ a) (hd0 : 0 ≤ d)
    (hd1 : (4 * s - 1 - 6 * a) / 7 ≤ d) (hq0 : 0 ≤ q)
    (hq1 : 2 * a - 2 * ((3 * s - 1 / 2) / 7) + d ≤ q)
    (hn : a / 2 + (s - 2 * a) / 7 ≤ (3 * s - 1 / 2) / 7)
    (hg₁ : 0 ≤ 2 * ((3 * s - 1 / 2) / 7) - 3 * a / 2 - 2 * ((s - 3 * a) / 7))
    (hh₁ : a ≤ 1 - 3 * s + 4 * a + 7 * (2 * ((3 * s - 1 / 2) / 7) - 3 * a / 2 -
      2 * ((s - 3 * a) / 7)))
    (hm₁ : a / 2 + (s - 2 * a) / 7 + 6 / 7 * (4 * s - 1 - 5 * a -
      7 * (2 * ((3 * s - 1 / 2) / 7) - 3 * a / 2 - 2 * ((s - 3 * a) / 7))) ≤ (3 * s - 1 / 2) / 7)
    (hg₂ : 0 ≤ 2 * ((3 * s - 1 / 2) / 7) - 3 * a / 2 - d / 2 - 3 * q / 2)
    (hh₂ : a ≤ 1 - 3 * s + 4 * a + 7 * (2 * ((3 * s - 1 / 2) / 7) - 3 * a / 2 - d / 2 - 3 * q / 2))
    (hm₂ : a / 2 + (s - 2 * a) / 7 + 6 / 7 * (4 * s - 1 - 5 * a -
      7 * (2 * ((3 * s - 1 / 2) / 7) - 3 * a / 2 - d / 2 - 3 * q / 2)) ≤ (3 * s - 1 / 2) / 7) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  by_contra! hm
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  have hmono := profile_monotone hP.toIsProfile
  -- The three windows through `s`.
  have hz3 : P (s - 3 * a) = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  have e1 : windowMass P a (s - a) = P (s - a) - P (s - 2 * a) := by
    rw [windowMass, show s - a - a = s - 2 * a by ring]
  have e2 : windowMass P a (s - 2 * a) = P (s - 2 * a) := by
    rw [windowMass, show s - 2 * a - a = s - 3 * a by ring, hz3, sub_zero]
  have e0 : windowMass P a s = P s - P (s - a) := rfl
  have hm1 : P (s - 2 * a) ≤ P (s - a) := hmono (by linarith)
  have hm0 : P (s - a) ≤ P s := hmono (by linarith)
  -- The pair `(s - 2a, s - a)` and the top window.
  have hpair := T3.pairCap_le hP h30 hlo hhi hm hx (u := s - 2 * a) (v := s - a)
    (by linarith) (by linarith) (by linarith) (by linarith) fun _ => by linarith
  rw [e1, e2] at hpair
  have hz0 := T3.windowMass_le_half hP ha (t := s) (by linarith)
  rw [e0] at hz0
  -- Purity of `U = z₀ + 2z₁` up to `1 - 3s + 4a + 7g` bounds the prefix.
  have hfin : ∀ g : ℝ, 0 ≤ g → g < (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a →
      a ≤ 1 - 3 * s + 4 * a + 7 * g →
      a / 2 + (s - 2 * a) / 7 + 6 / 7 * (4 * s - 1 - 5 * a - 7 * g) ≤ (3 * s - 1 / 2) / 7 →
      False := by
    intro g hg hgU hgh hnum
    have hpU := triple_pure hP h30 ha (t₀ := s) (t₁ := s - a) (t₂ := s - a)
      (δ := (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a) le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [e0, e1]; ring)
    have hτ := hpU (min (s - a) (1 - 3 * s + 4 * a + 7 * g))
      (le_min (by linarith) hgh) ((min_le_left _ _).trans (by linarith))
      (by linarith [min_le_right (s - a) (1 - 3 * s + 4 * a + 7 * g)])
    have hsub := profile_sub_le hP.toIsProfile (min_le_left (s - a) (1 - 3 * s + 4 * a + 7 * g))
    rcases min_cases (s - a) (1 - 3 * s + 4 * a + 7 * g) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] at hτ hsub <;> linarith
  rcases le_or_gt (P (s - 2 * a)) ((s - 3 * a) / 7) with hz2 | hz2
  · -- Ordinary complementarity: `U > 2B - a/2 - 2p`.
    exact hfin _ hg₁ (by linarith) hh₁ hm₁
  -- Purity of `V = 2z₀ + z₂` caps it at `a + d`.
  have hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a + d := by
    by_contra! hV
    have hpV := triple_pure hP h30 ha (t₀ := s) (t₁ := s) (t₂ := s - 2 * a)
      (δ := 2 * (P s - P (s - a)) + P (s - 2 * a) - a) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) (by rw [e0, e2]; ring)
    have := hpV (s - 2 * a) (by linarith) (by linarith) (by linarith)
    linarith
  exact hfin _ hg₂ (by linarith) hh₂ hm₂

/-- **Row 14 on the mixed triangle**. On multiples of 30 with
`s ∈ [2/5, 29/70]` and `B ≤ a ≤ D/2`, where `B = (3s - 1/2)/7` and `D = 4s - 1 - 4B`, a standing
profile has `P(s) ≤ B`: the gates of `profile_le_mixedWith` hold with `d = (4s - 1 - 6a)₊/7` and
`q = (2a - 2B + d)₊`. -/
theorem profile_le_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 29 / 70) (haB : (3 * s - 1 / 2) / 7 ≤ a)
    (haD : 2 * a ≤ 4 * s - 1 - 4 * ((3 * s - 1 / 2) / 7)) : P s ≤ (3 * s - 1 / 2) / 7 := by
  obtain ⟨d, hd0, hd1, hdc⟩ : ∃ d : ℝ, 0 ≤ d ∧ (4 * s - 1 - 6 * a) / 7 ≤ d ∧
      (d = 0 ∨ d = (4 * s - 1 - 6 * a) / 7) :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  obtain ⟨q, hq0, hq1, hqc⟩ : ∃ q : ℝ, 0 ≤ q ∧ 2 * a - 2 * ((3 * s - 1 / 2) / 7) + d ≤ q ∧
      (q = 0 ∨ q = 2 * a - 2 * ((3 * s - 1 / 2) / 7) + d) :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  rcases hdc with hd | hd <;> rcases hqc with hq | hq <;>
    exact profile_le_mixedWith d q hP h30 hlo (by linarith) haB hd0 hd1 hq0 hq1 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Row 14 on `[2/5, 29/70]` along profiles.** On multiples of 30 with `s ∈ [2/5, 29/70]`, a
standing profile of positive scale has `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_left {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 29 / 70) (ha : 0 < a) : P s ≤ (3 * s - 1 / 2) / 7 := by
  have h30 := hS.mono fun _ hn => hn.1
  have hhi' : s ≤ 11 / 24 := by linarith
  rcases le_total a (1 / 16) with h₁ | h₁
  · exact profile_le_ticket hP h30 hlo hhi' ha h₁
  -- Reversed windows `K = 6, 5, 4`, trimmed by `δ = (s - 1/4 - (2K - 1) a/4)₊`.
  rcases le_total a (2 * ((3 * s - 1 / 2) / 7) / 3) with h₂ | h₂
  · rcases le_total (s - 1 / 4 - 11 * a / 4) 0 with hδ | hδ
    · exact profile_le_reversed 6 hP h30 hlo hhi' ha le_rfl (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact profile_le_reversed 6 (δ := s - 1 / 4 - 11 * a / 4) hP h30 hlo hhi' ha hδ
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
  rcases le_total a (4 * ((3 * s - 1 / 2) / 7) / 5) with h₃ | h₃
  · rcases le_total (s - 1 / 4 - 9 * a / 4) 0 with hδ | hδ
    · exact profile_le_reversed 5 hP h30 hlo hhi' ha le_rfl (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact profile_le_reversed 5 (δ := s - 1 / 4 - 9 * a / 4) hP h30 hlo hhi' ha hδ
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
  rcases le_total a ((3 * s - 1 / 2) / 7) with h₄ | h₄
  · rcases le_total (s - 1 / 4 - 7 * a / 4) 0 with hδ | hδ
    · exact profile_le_reversed 4 hP h30 hlo hhi' ha le_rfl (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact profile_le_reversed 4 (δ := s - 1 / 4 - 7 * a / 4) hP h30 hlo hhi' ha hδ
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
  -- The mixed triangle.
  rcases le_total (2 * a) (4 * s - 1 - 4 * ((3 * s - 1 / 2) / 7)) with h₅ | h₅
  · exact profile_le_mixed hP h30 hlo hhi h₄ h₅
  -- Reversed windows `K = 3` up to `s/3`, then anchor A7.
  rcases le_total a (s / 3) with h₆ | h₆
  · rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with hδ | hδ
    · exact profile_le_reversed 3 hP h30 hlo hhi' ha le_rfl (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · exact profile_le_reversed 3 (δ := s - 1 / 4 - 5 * a / 4) hP h30 hlo hhi' ha hδ
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
  · have := A7.profile_le hP (hS.mono fun _ hn => ⟨(by decide : 6 ∣ 30).trans hn.1, hn.2⟩) hlo
      (by linarith) h₆
    linarith

/-- **Row 14 on `[2/5, 29/70]`.** On multiples of 30, the bound `(3s - 1/2)/7` holds for every
least positive member of scale at most `s`. -/
theorem scaledPrefixBound_left {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 29 / 70) :
    ScaledPrefixBound 30 s ((3 * s - 1 / 2) / 7) 0 s :=
  T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha _ hbad =>
    hbad.not_ge (profile_le_left hP hS hlo hhi ha)

end Erdos361.Row14
