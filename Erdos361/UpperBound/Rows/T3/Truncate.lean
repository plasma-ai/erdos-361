module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Truncation to a positive minimum scale

Deleting the members of `S` below `c` keeps a submonoid, `{0} ∪ (S ∩ [c, ∞))`, that still omits
the target and loses fewer than `c` members of any prefix. With `c = ⌈ε n⌉` its least positive
member has scale at least `ε`. So a row bound proved for every standing profile of positive
scale holds for all scales: a profile of scale `0` with excess `η` truncates at `ε = η / 2` to a
profile of positive scale that keeps excess `η / 2`, or to one with no member below the cutoff,
whose prefix then has mass at most `ε`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T3

open Shared

/-- The truncation `{0} ∪ (S ∩ [c, ∞))` of a submonoid at `c`. -/
def truncation (S : AddSubmonoid ℕ) (c : ℕ) : AddSubmonoid ℕ where
  carrier := {z | z = 0 ∨ (z ∈ S ∧ c ≤ z)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x z (rfl | ⟨hx, hcx⟩) (rfl | ⟨hz, hcz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by simpa using hz, by simpa using hcz⟩
    · exact Or.inr ⟨by simpa using hx, by simpa using hcx⟩
    · exact Or.inr ⟨S.add_mem hx hz, hcx.trans (Nat.le_add_right x z)⟩

/-- Membership in the truncation. -/
theorem mem_truncation {S : AddSubmonoid ℕ} {c z : ℕ} :
    z ∈ truncation S c ↔ z = 0 ∨ (z ∈ S ∧ c ≤ z) :=
  Iff.rfl

/-- The truncation of a submonoid omitting a positive target omits it. -/
theorem not_mem_truncation {S : AddSubmonoid ℕ} {n : ℕ} (c : ℕ) (hn : 0 < n) (hnS : n ∉ S) :
    n ∉ truncation S c := by
  rintro (h | ⟨h, -⟩)
  · exact hn.ne' h
  · exact hnS h

/-- The truncation at `c` loses at most `c` members of a prefix. -/
theorem semigroupPrefixCard_le_truncation (S : AddSubmonoid ℕ) (c E : ℕ) :
    semigroupPrefixCard S E ≤ semigroupPrefixCard (truncation S c) E + c := by
  classical
  unfold semigroupPrefixCard
  have hsplit : (Finset.Icc 1 E).filter (· ∈ S) ⊆
      (Finset.Icc 1 E).filter (· ∈ truncation S c) ∪ Finset.Ico 1 c := by
    intro z hz
    obtain ⟨hzE, hzS⟩ := Finset.mem_filter.mp hz
    rcases lt_or_ge z c with hzc | hzc
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hzE).1, hzc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzE, Or.inr ⟨hzS, hzc⟩⟩)
  refine (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico]
  omega

/-- A positive member of the truncation at `c` is at least `c`. -/
theorem le_leastPositive_truncation {S : AddSubmonoid ℕ} {c : ℕ}
    (h : 0 < leastPositive (truncation S c)) : c ≤ leastPositive (truncation S c) := by
  have hne : {x | 0 < x ∧ x ∈ truncation S c}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [leastPositive, hemp, Nat.sInf_empty] at h
    exact lt_irrefl 0 h
  obtain ⟨hpos, hmem⟩ := Nat.sInf_mem hne
  rcases hmem with h0 | ⟨-, hc⟩
  · exact absurd h0 hpos.ne'
  · exact hc

/-- **Truncation.** A prefix bound `v ≥ 0` at the cutoff `s` that
holds for every standing profile on the class with scale in `(0, s]` is a row bound. -/
theorem scaledPrefixBound_of_pos {d : ℕ} {s v : ℝ} (hv : 0 ≤ v)
    (H : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, d ∣ n ∧ 0 < leastPositive (S n)) →
      0 < a → a ≤ s → v < P s → False) :
    ScaledPrefixBound d s v 0 s := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS ha0 _ has hvP => ?_
  rcases ha0.lt_or_eq with hpos | rfl
  · exact H U S P a hP hS hpos has hvP
  -- Truncate at `ε n` with `ε` half the excess.
  obtain ⟨ε, hεdef⟩ : ∃ ε, (P s - v) / 2 = ε := ⟨_, rfl⟩
  have hε : 0 < ε := by linarith
  have hl := hP.le_atTop
  let c (n : ℕ) : ℕ := ⌈ε * n⌉₊
  let S' (n : ℕ) : AddSubmonoid ℕ := truncation (S n) (c n)
  obtain ⟨P', hP'⟩ := exists_isProfile U hl S'
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  -- The prefix at `s` loses at most `ε n + 1` members.
  have hloss : ∀ᶠ n : ℕ in (U : Filter ℕ),
      prefixDensity (S n) n s ≤ prefixDensity (S' n) n s + (ε + 1 / n) := by
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) ≤
        semigroupPrefixCard (S' n) ⌊s * n⌋₊ + c n := by
      exact_mod_cast semigroupPrefixCard_le_truncation (S n) (c n) ⌊s * n⌋₊
    have hc : (c n : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [prefixDensity, prefixDensity, show ε + 1 / (n : ℝ) = (ε * n + 1) / n by field_simp,
      ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hPP' : P s ≤ P' s + ε := by
    have := le_of_tendsto_of_tendsto (hP.tendsto s)
      ((hP'.tendsto s).add (tendsto_const_nhds.add h1n)) hloss
    linarith
  by_cases hcase : ∀ᶠ n in (U : Filter ℕ), 0 < semigroupPrefixCard (S' n) ⌊s * n⌋₊
  · -- The truncated family has a minimum of scale in `[ε, s]`.
    have hbounds : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S' n) ∧
        ε ≤ (leastPositive (S' n) : ℝ) / n ∧ (leastPositive (S' n) : ℝ) / n ≤ s := by
      filter_upwards [hcase, hl (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      obtain ⟨hlp, hlpE⟩ := leastPositive_le_of_semigroupPrefixCard_pos hn
      have hs : 0 ≤ s * n := by
        by_contra hneg
        rw [Nat.floor_of_nonpos (by linarith), semigroupPrefixCard_zero] at hn
        exact lt_irrefl 0 hn
      have hlo : (c n : ℝ) ≤ leastPositive (S' n) := by
        exact_mod_cast le_leastPositive_truncation hlp
      refine ⟨hlp, (le_div_iff₀ hn').mpr ((Nat.le_ceil _).trans hlo), (div_le_iff₀ hn').mpr ?_⟩
      have : (leastPositive (S' n) : ℝ) ≤ ⌊s * n⌋₊ := by exact_mod_cast hlpE
      exact this.trans (Nat.floor_le hs)
    obtain ⟨a', ha'ε, ha's, ha'⟩ := boundedTendsto U (fun n => (leastPositive (S' n) : ℝ) / n)
      ε s (hbounds.mono fun _ h => h.2)
    have hstand : StandingProfile U S' P' a' := by
      refine ⟨hP', ?_, ha'⟩
      filter_upwards [hP.omits, hl (eventually_gt_atTop 0)] with n hnS hn
      exact not_mem_truncation (c n) hn hnS
    exact H U S' P' a' hstand (by
      filter_upwards [hS, hbounds] with n hn hb
      exact ⟨hn.1, hb.1⟩) (by linarith) ha's (by linarith)
  · -- Otherwise the truncated prefix is eventually empty, so the prefix has mass at most `ε`.
    have hempty : ∀ᶠ n in (U : Filter ℕ), semigroupPrefixCard (S' n) ⌊s * n⌋₊ = 0 := by
      filter_upwards [Ultrafilter.eventually_not.mpr hcase] with n hn
      omega
    have hP'0 : P' s = 0 := by
      refine tendsto_nhds_unique (hP'.tendsto s) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hempty] with n hn
      rw [prefixDensity, hn, Nat.cast_zero, zero_div]
    linarith

end Erdos361.T3
