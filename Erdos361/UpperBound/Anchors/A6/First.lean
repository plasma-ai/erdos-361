module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A6 on `5/46 ≤ a ≤ 5/42`

On multiples of 420 with `s = 10/23`, suppose `P(s) > 3/28`. Write `z₀, z₁` for the windows of
length `a` ending at `s` and `s - a`, and `p = P(s - 2a)`, so that `P(s) = z₀ + z₁ + p`.

The two mixed triples `(s, s, s - 2a)` and `(s, s - a, s - a)` carry `V = 2z₀ + p` and
`U = z₀ + 2z₁`, and `4P(s) = V + 2U + 3p`. Let `Δ` be the larger of `V - a` and `U - a`. If
`Δ > 0`, then `p + Δ > r = 1/7 - a`, and the triple attaining `Δ` saturates with order
`e ≥ 8` and a short support of rank `q` with `3q ≤ e + 1`.

- At `e = 8` all supports are one set of rank three with odd nonzero labels (the two-slot bound
  or the half-word bound), and `P(s) ≤ (s - a)/8 + 2(s - 1/4)/8 < 3/28`.
- At `e ≥ 9` purity packs the donor: `e p ≤ W + (q - 1)(W - H - eΔ)₊` with `W = s - 3a`,
  `H = 1 - 3s + 3a` and `eΔ ≤ a`. This gives `p + Δ` at most `(W + a)/9`,
  `(W + 2(W - H))/9` or `(W + 3(W - H))/11`, each at most `r`.

So `V, U ≤ a` and `p > r` (`mixedTriples`). The donor's Lev type `(d, j)` then has
`d j p ≤ W < 4p`, so `d j ≤ 3`, and its sevenfold (`(1, 1)`, `(1, 2)`) or sixfold (`(1, 3)`,
`(2, 1)`, `(3, 1)`) interval holds the target (`first_le`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A6

open Shared

/-- A label modulo eight that is neither `0`, `4` nor a half of `4` reaches `4` in four
copies. -/
private theorem four_mul_eq_four_of_ne (γ : ZMod 8) (h0 : γ ≠ 0) (h4 : γ ≠ 4)
    (h2 : γ + γ ≠ 4) : 4 * γ = 4 := by
  revert h0 h4 h2
  decide +revert

/-- A multiple of four not divisible by eight is `4` modulo eight. -/
private theorem natCast_eq_four_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (h8 : (n : ZMod 8) ≠ 0) :
    (n : ZMod 8) = 4 := by
  obtain ⟨m, rfl⟩ := h4
  push_cast at h8 ⊢
  generalize (m : ZMod 8) = x at h8 ⊢
  revert x
  decide

/-- **The two mixed triples at ten twenty-thirds.** On multiples of 420 with `5/46 ≤ a ≤ 5/42`,
if `P(10/23) > 3/28`, the triples `(s, s, s - 2a)` and `(s, s - a, s - a)` carry at most `a`:
`2z₀ + p ≤ a` and `z₀ + 2z₁ ≤ a`, where `z₀ = P(s) - P(s - a)`, `z₁ = P(s - a) - P(s - 2a)` and
`p = P(s - 2a)`. -/
theorem mixedTriples {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 5 / 46 ≤ a)
    (ha' : a ≤ 5 / 42) (hm : 3 / 28 < P (10 / 23)) :
    2 * (P (10 / 23) - P (10 / 23 - a)) + P (10 / 23 - 2 * a) ≤ a ∧
      (P (10 / 23) - P (10 / 23 - a)) + 2 * (P (10 / 23 - a) - P (10 / 23 - 2 * a)) ≤ a := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 10 / 23 := ⟨_, rfl⟩
  rw [← hs] at hm ⊢
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha0
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  have hPa : P a = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  have hp0 : 0 ≤ P (s - 2 * a) := by
    have := profile_monotone hP.toIsProfile (show a ≤ s - 2 * a by linarith)
    rwa [hPa] at this
  -- Suppose a triple carries `a + Δ` with `Δ > 0`; then `p + Δ > 1/7 - a`.
  by_contra hneg
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = max (2 * (P s - P (s - a)) + P (s - 2 * a) - a)
      ((P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a) := ⟨_, rfl⟩
  have hV := le_max_left (2 * (P s - P (s - a)) + P (s - 2 * a) - a)
    ((P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a)
  have hU := le_max_right (2 * (P s - P (s - a)) + P (s - 2 * a) - a)
    ((P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a)
  rw [← hΔdef] at hV hU
  have hΔ : 0 < Δ := by
    by_contra! h
    exact hneg ⟨by linarith, by linarith⟩
  have hlower : 1 / 7 - a < P (s - 2 * a) + Δ := by linarith
  -- The triple attaining the excess.
  obtain ⟨t, hword, hsum⟩ : ∃ t : Fin 3 → ℝ, (t = ![s, s - a, s - a] ∨
      t = ![s, s, s - 2 * a]) ∧ ∑ i, windowMass P a (t i) = a + Δ := by
    rcases max_cases (2 * (P s - P (s - a)) + P (s - 2 * a) - a)
      ((P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [← hΔdef] at h
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [Fin.sum_univ_three]
      show windowMass P a s + windowMass P a s + windowMass P a (s - 2 * a) = a + Δ
      simp only [windowMass, h3]
      linarith
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [Fin.sum_univ_three]
      show windowMass P a s + windowMass P a (s - a) + windowMass P a (s - a) = a + Δ
      simp only [windowMass, show s - a - a = s - 2 * a by ring]
      linarith
  have ht0 : t 0 = s := by rcases hword with rfl | rfl <;> rfl
  have ht21 : t 2 ≤ t 1 := by
    rcases hword with rfl | rfl
    · exact le_rfl
    · show s - 2 * a ≤ s
      linarith
  have ht10 : t 1 ≤ t 0 := by
    rcases hword with rfl | rfl
    · show s - a ≤ s
      linarith
    · exact le_rfl
  have ht2 : s - 2 * a ≤ t 2 := by
    rcases hword with rfl | rfl
    · show s - 2 * a ≤ s - a
      linarith
    · exact le_rfl
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    rw [Fin.sum_univ_three]
    rcases hword with rfl | rfl <;> simp <;> ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, hR⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp <;> linarith) (by rw [hsumt]; linarith)
  obtain ⟨e, b, A, θ, he, heΔ, hθ, hev, ⟨hb0, he8⟩, ⟨h0, hcardA, hsumA, hnest⟩, ⟨hholes, -⟩, -,
    hpure⟩ := saturatedTriple U S P a y a Δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hΔ
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [le_div_iff₀ hΔ] at heΔ
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun n hn => hn.2.1
  have h21 : A 2 ⊆ A 1 := hnest 2 1 ht21
  have h10 : A 1 ⊆ A 0 := hnest 1 0 ht10
  have hA : A 1 = A 2 ∨ A 1 = A 0 := by
    rcases hword with rfl | rfl
    · exact Or.inl (Finset.Subset.antisymm (hnest 1 2 (by simp)) h21)
    · exact Or.inr (Finset.Subset.antisymm h10 (hnest 0 1 (by simp)))
  have hc21 := Finset.card_le_card h21
  have hc10 := Finset.card_le_card h10
  rw [Fin.sum_univ_three] at hcardA
  have hb : b ∉ A 0 + A 1 + A 2 := fun h => (hsumA b).mp h rfl
  rcases Nat.lt_or_ge e 9 with he9 | he9
  · -- Order eight: all supports are one set of rank three, with odd nonzero labels.
    obtain rfl : e = 8 := by omega
    have hb4 : b = 4 := by
      obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
      rw [← hn]
      exact natCast_eq_four_of_four_dvd ((by norm_num : 4 ∣ 420).trans h420n) (hn ▸ hb0)
    have hall : A 0 = A 1 ∧ A 1 = A 2 ∧ (A 0).card = 3 := by
      rcases hA with hA | hA
      · -- `U`: the two-slot bound gives `|A 0| ≤ 4`.
        have hc := two_mul_card_lt_of_holes hP ha0 he (T := T 0) (s := s) (by linarith)
          (by linarith) hΔ (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 0⟩)
          (by rw [← ht0]; exact hR 0) hholes (Eventually.of_forall fun n => by
            rw [Fin.sum_univ_three]
            have h₁ : (0 : ℝ) ≤ ∑ α ∈ A 1, (windowHoles (S n) (y n) 8 (T 1 n) α : ℝ) := by
              positivity
            have h₂ : (0 : ℝ) ≤ ∑ α ∈ A 2, (windowHoles (S n) (y n) 8 (T 2 n) α : ℝ) := by
              positivity
            linarith)
        rw [hA] at hcardA hc10
        have h3 : (A 0).card = 3 := by omega
        refine ⟨(Finset.eq_of_subset_of_card_le h10 (by rw [hA]; omega)).symm, hA, h3⟩
      · -- `V`: the half-word bound gives `|A 0| ≤ 3`.
        have hb00 : b ∉ A 0 + A 0 := fun h => hb (Finset.mem_add.mpr ⟨b, by rwa [hA], 0, h0 2,
          add_zero b⟩)
        obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
        have hhalf := (halfWordZMod 8 n (A 0) (hn ▸ hb00)).2 (by decide)
          ((even_iff_two_dvd).mpr ((by norm_num : 2 ∣ 420).trans h420n))
        rw [hA] at hcardA hc21
        have h3 : (A 0).card = 3 := by omega
        exact ⟨hA.symm, (Finset.eq_of_subset_of_card_le h21 (by rw [hA]; omega)).symm, h3⟩
    obtain ⟨h01, h12, h3⟩ := hall
    -- Every nonzero label reaches the target in four copies.
    have hfour : ∀ γ ∈ A 0, γ ≠ 0 → ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 * γ := by
      intro γ hγ hγ0
      have hmem (β : ZMod 8) (hβ : β ∈ A 0) : γ + β ≠ 4 := fun h => hb (by
        rw [hb4, ← h, ← h12, ← h01]
        exact Finset.mem_add.mpr ⟨γ + β, Finset.add_mem_add hγ hβ, 0, h01 ▸ h12 ▸ h0 2,
          add_zero _⟩)
      have h4 := four_mul_eq_four_of_ne γ hγ0 (by simpa using hmem 0 (h0 0)) (hmem γ hγ)
      exact hbn.mono fun n hn => by rw [hn, hb4, h4]
    have hlabel : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T 0 n → (z : ZMod 8) ∈ A 0 := by
      filter_upwards [hev] with n hn z hz _ hzT
      have : ZMod.cast (z : ZMod (y n)) ∈ A 0 := by
        rw [← hn.2.2.1 0]
        exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
      rwa [ZMod.cast_natCast hn.1] at this
    have hle := profile_le_of_orderEight_labels hP (s := s) (by linarith) (T := T 0)
      (by rw [← ht0]; exact hTlim 0) (h0 0) hlabel hfour (le_max_of_le_left (by linarith))
    rw [h3, max_eq_left (show 1 / 4 - a ≤ s - 1 / 4 by linarith)] at hle
    push_cast at hle
    linarith
  -- Orders at least nine: the donor packs into the short support.
  have he9' : (9 : ℝ) ≤ e := by exact_mod_cast he9
  have heΔ0 : 0 < (e : ℝ) * Δ := mul_pos he' hΔ
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 - (3 * s - 2 * a) + 2 * a + e * Δ := ⟨_, rfl⟩
  rw [← hηdef] at hpure
  have hpack : (e : ℝ) * P (s - 2 * a) ≤
      max 0 (s - 2 * a - a) + (((A 2).card : ℝ) - 1) * max 0 (s - 2 * a - η) := by
    rcases hword with h | h
    · have ht2v : t 2 = s - a := by rw [h]; rfl
      exact mul_profile_le_of_support hP he (h0 2) (T := T 2) (t := s - 2 * a) (hTlim 2)
        (by linarith) (by rw [ht2v]; linarith) (by linarith) hθ
        (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 2⟩) hpure
    · have ht2v : t 2 = s - 2 * a := by rw [h]; rfl
      have hT2 := hTlim 2
      rw [ht2v] at hT2
      refine mul_profile_le_of_labels hP he (h0 2) hT2 hθ ?_ ?_
      · filter_upwards [hev] with n hn z hz _ hzT
        have : ZMod.cast (z : ZMod (y n)) ∈ A 2 := by
          rw [← hn.2.2.1 2]
          exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
        rwa [ZMod.cast_natCast hn.1] at this
      · filter_upwards [hpure] with n hn z hz _ hzT hz0
        refine hn z hz ?_ hz0
        have h₁ : (T 2 n : ℝ) ≤ n := (hTle 2 n).trans (by
          rw [ht2v]
          exact mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith))
        exact_mod_cast (Nat.cast_le.mpr hzT).trans h₁
  rw [max_eq_right (show (0 : ℝ) ≤ s - 2 * a - a by linarith)] at hpack
  have hpΔ := mul_le_mul_of_nonneg_right he9' (show (0 : ℝ) ≤ P (s - 2 * a) + Δ by linarith)
  rcases max_cases 0 (s - 2 * a - η) with ⟨hmx, -⟩ | ⟨hmx, hX⟩
  · -- No nonzero label below the donor top: `p + Δ ≤ (W + a)/9`.
    rw [hmx, mul_zero, add_zero] at hpack
    linarith
  rw [hmx] at hpack
  rcases Nat.lt_or_ge e 11 with he11 | he11
  · -- Orders nine and ten: rank at most three gives `p + Δ ≤ (W + 2(W - H))/9`.
    have hq : (A 2).card ≤ 3 := by omega
    have hq' : ((A 2).card : ℝ) - 1 ≤ 2 := by
      have : ((A 2).card : ℝ) ≤ 3 := by exact_mod_cast hq
      linarith
    have h₁ := mul_le_mul_of_nonneg_right hq' hX.le
    linarith
  · -- Order at least eleven: rank `q ≤ (e + 1)/3` gives `p + Δ ≤ (W + 3(W - H))/11`.
    have he11' : (11 : ℝ) ≤ e := by exact_mod_cast he11
    subst hηdef
    have hq3 : 3 * ((A 2).card : ℝ) ≤ e + 1 := by
      exact_mod_cast (by omega : 3 * (A 2).card ≤ e + 1)
    have h₁ := mul_le_mul_of_nonneg_right (show ((A 2).card : ℝ) - 1 ≤ (e - 2) / 3 by linarith)
      hX.le
    have h₂ := mul_le_mul_of_nonneg_right he11' heΔ0.le
    have h₃ := mul_le_mul_of_nonneg_right he11'
      (show (0 : ℝ) ≤ (s - 3 * a) + 2 * (1 - 3 * s + 3 * a) by linarith)
    have h₄ := mul_lt_mul_of_pos_left hlower he'
    have h₅ := mul_pos he'
      (show (0 : ℝ) < 1 / 7 - a - ((s - 3 * a) + 3 * (4 * s - 6 * a - 1)) / 11 by linarith)
    linarith

/-- **A6 on `5/46 ≤ a ≤ 5/42`.** On multiples of 420 with `5/46 ≤ a ≤ 5/42`, `P(10/23) ≤ 3/28`. -/
theorem first_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 5 / 46 ≤ a)
    (ha' : a ≤ 5 / 42) : P (10 / 23) ≤ 3 / 28 := by
  classical
  by_contra! hm
  obtain ⟨hV, hU⟩ := mixedTriples hP h420 ha ha' hm
  have hp : 1 / 7 - a < P (10 / 23 - 2 * a) := by linarith
  -- The Lev block of the short donor.
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hbc, -, hlo, hhi, -, -, -, hfill⟩ :=
    T3.prefixLevBlock_mem hP (c := 10 / 23 - 2 * a) (by linarith) (by linarith)
  have hstraddle (k : ℕ) (hk : 2 * j ≤ k) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :
      1 ≤ (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (10 / 23 - 2 * a) ∨
        (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (10 / 23 - 2 * a) ≤ 1 := by
    have h := T3.word_le (m := fun _ => 0) (M := 0) hP (hfill k hk)
      (hres.mono fun n hn => ⟨(S n).zero_mem, by rw [hn]; simp⟩) (by simp) one_pos
    rwa [sub_zero] at h
  -- The type has `d j ≤ 3`, since `d j p ≤ b - a ≤ 10/23 - 3a < 4p`.
  have hdj : d * j ≤ 3 := by
    have h₁ : ((d * j : ℕ) : ℝ) * P (10 / 23 - 2 * a) < 4 * P (10 / 23 - 2 * a) := by
      push_cast
      linarith
    have h₂ : ((d * j : ℕ) : ℝ) < 4 := lt_of_mul_lt_mul_right h₁ (by linarith)
    have : d * j < 4 := by exact_mod_cast h₂
    omega
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hres₆ (q : ℕ) (hq : q ∣ 420) (ρ' : ZMod q) (h6 : ((6 : ℕ) : ZMod q) = 0) :
      ∀ᶠ n : ℕ in U, (n : ZMod q) = (6 : ℕ) * ρ' := h420.mono fun n hn => by
    rw [(ZMod.natCast_eq_zero_iff n q).mpr (hq.trans hn), h6, zero_mul]
  interval_cases d <;> interval_cases j <;> try omega
  · -- `(1, 1)`: the sevenfold interval holds the target.
    rcases hstraddle 7 (by norm_num) (Eventually.of_forall fun n => Subsingleton.elim _ _) with
      h | h <;> push_cast at h hlo hhi <;> linarith
  · -- `(1, 2)`: the sevenfold interval holds the target.
    rcases hstraddle 7 (by norm_num) (Eventually.of_forall fun n => Subsingleton.elim _ _) with
      h | h <;> push_cast at h hlo hhi <;> linarith
  · -- `(1, 3)`: the sixfold interval holds the target.
    rcases hstraddle 6 (by norm_num) (Eventually.of_forall fun n => Subsingleton.elim _ _) with
      h | h <;> push_cast at h hlo hhi <;> linarith
  · -- `(2, 1)`: the sixfold interval holds the target.
    rcases hstraddle 6 (by norm_num) (hres₆ 2 (by norm_num) ρ (by decide)) with
      h | h <;> push_cast at h hlo hhi <;> linarith
  · -- `(3, 1)`: the sixfold interval holds the target.
    rcases hstraddle 6 (by norm_num) (hres₆ 3 (by norm_num) ρ (by decide)) with
      h | h <;> push_cast at h hlo hhi <;> linarith

end Erdos361.A6
