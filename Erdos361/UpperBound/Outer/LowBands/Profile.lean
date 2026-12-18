module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Profiles on the low bands

A failure of the upper bound at a cutoff `s` gives a standing profile along an ultrafilter.
The candidate depends on the target only through its gcd with the period of the candidate, so
along the ultrafilter this gcd is a constant `g`, and the profile exceeds the candidate at `g`.
Every band argument then bounds the profile of such a family.

An excess over the band base at `s` moves to the join of the band: below the join the profile
is monotone, and above it the profile loses at most the change of the cutoff, which is the
slope of the base. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- The candidate is nonnegative, since the index zero scores zero. -/
theorem lowCutoffCandidate_nonneg (s : ℝ) (n : ℕ) : 0 ≤ lowCutoffCandidate s n := by
  classical
  calc (0 : ℝ) = constructionScore s n 0 := by simp [constructionScore]
    _ ≤ lowCutoffCandidate s n := Finset.le_sup' (constructionScore s n)
      (Finset.mem_range.mpr (Nat.zero_lt_succ (constructionCutoff s)))

/-- **Fixed-gcd extraction.** If the upper bound fails at `s > 0`, some ultrafilter carries a
standing profile with scale in `[0, s]`, whose targets have a fixed gcd `g` with the period of
the candidate, and whose mass at `s` exceeds the candidate at `g`. -/
theorem exists_standingProfile_of_not_semigroupUpperAt {s : ℝ} (hs : 0 < s)
    (h : ¬ SemigroupUpperAt s) :
    ∃ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (g : ℕ),
      StandingProfile U S P a ∧ 0 ≤ a ∧ a ≤ s ∧ lowCutoffCandidate s g < P s ∧
      ∀ᶠ n in U, n.gcd (constructionPeriod s) = g ∧ 0 < leastPositive (S n) ∧
        (leastPositive (S n) : ℝ) ≤ s * n := by
  classical
  unfold SemigroupUpperAt at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  -- The targets with a submonoid exceeding the candidate by `ε`.
  let bad (n : ℕ) : Prop := ∃ S : AddSubmonoid ℕ, n ∉ S ∧
    (n : ℝ) * (lowCutoffCandidate s n + ε) < semigroupPrefixCard S ⌊s * n⌋₊
  have hfreq : ∃ᶠ n in atTop, bad n :=
    frequently_atTop.mpr fun N => by
      obtain ⟨n, hn, S, hS, hlarge⟩ := hbad N
      exact ⟨n, hn, S, hS, hlarge⟩
  have : NeBot (atTop ⊓ 𝓟 {n | bad n}) := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 {n | bad n})
  have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | bad n} := Ultrafilter.of_le _
  have hUtop : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
  have hbadU : ∀ᶠ n in (U : Filter ℕ), bad n := hUle (mem_inf_of_right (mem_principal_self _))
  have hchoose (n : ℕ) : ∃ S : AddSubmonoid ℕ, bad n → n ∉ S ∧
      (n : ℝ) * (lowCutoffCandidate s n + ε) < semigroupPrefixCard S ⌊s * n⌋₊ := by
    by_cases hn : bad n
    · obtain ⟨S, hS⟩ := hn
      exact ⟨S, fun _ => hS⟩
    · exact ⟨⊥, fun h => absurd h hn⟩
  choose S hS using hchoose
  obtain ⟨P, hP⟩ := exists_isProfile U hUtop S
  let Q := constructionPeriod s
  obtain ⟨g, -, hg⟩ := boundedEventuallyConst U (fun n => n.gcd Q) Q
    (Eventually.of_forall fun n => Nat.gcd_le_right n (constructionPeriod_pos s))
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hUtop (eventually_gt_atTop 0)
  -- Along `U` the chosen submonoids omit their targets and exceed the candidate at `g`.
  have hexcess : ∀ᶠ n in (U : Filter ℕ), n ∉ S n ∧
      (n : ℝ) * (lowCutoffCandidate s g + ε) < semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
    filter_upwards [hbadU, hg] with n hn hgn
    obtain ⟨hnS, hlarge⟩ := hS n hn
    refine ⟨hnS, ?_⟩
    rwa [← hgn, lowCutoffCandidate_gcd]
  have hleast : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n) ∧
      (leastPositive (S n) : ℝ) ≤ s * n := by
    filter_upwards [hexcess] with n hn
    have hcard : 0 < semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
      have h₀ : (0 : ℝ) ≤ n * (lowCutoffCandidate s g + ε) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith [lowCutoffCandidate_nonneg s g])
      exact_mod_cast h₀.trans_lt hn.2
    obtain ⟨hlp, hle⟩ := leastPositive_le_of_semigroupPrefixCard_pos hcard
    exact ⟨hlp, (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨a, ha0, has, ha⟩ := boundedTendsto U (fun n => (leastPositive (S n) : ℝ) / n) 0 s (by
    filter_upwards [hleast, hpos] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ⟨by positivity, (div_le_iff₀ hn').mpr hn.2⟩)
  have hPs : lowCutoffCandidate s g + ε ≤ P s := by
    refine ge_of_tendsto (hP.tendsto s) ?_
    filter_upwards [hexcess, hpos] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [prefixDensity, le_div_iff₀ hn', mul_comm]
    exact hn.2.le
  refine ⟨U, S, P, a, g, ⟨hP, hexcess.mono fun n hn => hn.1, ha⟩, ha0, has, by linarith, ?_⟩
  filter_upwards [hg, hleast] with n hgn hn
  exact ⟨hgn, hn⟩

/-- **Profile criterion for a cutoff.** The upper bound holds at `s > 0` once every standing
profile with scale in `[0, s]`, whose targets have a fixed gcd `g` with the period of the
candidate, has mass at most the candidate at `g`. -/
theorem semigroupUpperAt_of_profiles {s : ℝ} (hs : 0 < s)
    (H : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (g : ℕ),
      StandingProfile U S P a →
      (∀ᶠ n in U, n.gcd (constructionPeriod s) = g ∧ 0 < leastPositive (S n) ∧
        (leastPositive (S n) : ℝ) ≤ s * n) →
      0 ≤ a → a ≤ s → P s ≤ lowCutoffCandidate s g) :
    SemigroupUpperAt s := by
  by_contra h
  obtain ⟨U, S, P, a, g, hP, ha0, has, hlt, hU⟩ := exists_standingProfile_of_not_semigroupUpperAt hs h
  exact absurd (H U S P a g hP hU ha0 has) (not_le.mpr hlt)

/-- A divisor of the period divides the targets eventually exactly when it divides their
fixed gcd with the period. -/
theorem eventually_dvd_iff_of_gcd {l : Filter ℕ} {Q g d : ℕ} (hdQ : d ∣ Q)
    (hg : ∀ᶠ n in l, n.gcd Q = g) : ∀ᶠ n in l, (d ∣ n ↔ d ∣ g) := by
  filter_upwards [hg] with n hn
  rw [← hn]
  exact ⟨fun h => Nat.dvd_gcd h hdQ, fun h => h.trans (Nat.gcd_dvd_left n Q)⟩

/-- **Join transport.** An excess of the profile over the band base at a cutoff of the band
is an excess over the baseline at the join. Below the join the profile is monotone, and above
it the profile drops by at most the change of the cutoff, which the base gains. -/
theorem bandBaseline_lt_profile_join {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) (k : ℕ) {s : ℝ} (h : bandBase k s < P s) :
    bandBaseline k < P (bandJoin k) := by
  rw [bandBase_eq_bandBaseline_add] at h
  rcases le_total s (bandJoin k) with hs | hs
  · have hmono := profile_monotone hP hs
    linarith [le_max_left 0 (s - bandJoin k)]
  · have hsub := profile_sub_le hP hs
    linarith [le_max_right 0 (s - bandJoin k)]

end Erdos361
