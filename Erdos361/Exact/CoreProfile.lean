module

public import Erdos361.Exact.CoreLimit
public import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing from competing sets to a limiting profile

Keep the actual subset chosen in each set. This permits counting how many
members it has outside a proposed model after identifying the profile.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A lower bound on the density of avoiding sets transfers to a standing
profile at the limiting cutoff. The subsets retained have vanishing loss. -/
theorem exists_core_profile {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    {f : ℕ → ℝ} {c v : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Finset.Icc 1 (M n) ∧ Avoids (A n) n)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c))
    (hv : 0 < v) (hf : Tendsto f U (𝓝 v))
    (hsize : ∀ᶠ n in (U : Filter ℕ), f n ≤ ((A n).card : ℝ) / n) :
    ∃ (S : ℕ → AddSubmonoid ℕ) (B : ℕ → Finset ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a ∧ 0 ≤ a ∧ v ≤ P c ∧
      (∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n)) ∧
      (∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n) ∧
      Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0) := by
  classical
  obtain ⟨S, B, hcore, hloss⟩ := monoid_core_limit hU hgood
  obtain ⟨P, hP⟩ := Shared.exists_isProfile U hU S
  have hpref := Shared.profileAlongCutoffs U S P hP M c hM
  have hmass : v ≤ P c := by
    have hlim := hf.sub hloss
    rw [sub_zero] at hlim
    refine le_of_tendsto_of_tendsto hlim hpref ?_
    filter_upwards [hcore, hgood, hsize] with n hb hg hs
    have hcard : (B n).card ≤ semigroupPrefixCard (S n) (M n) :=
      Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hg.2.1 (hb.2.1 hx), hb.2.2 x hx⟩)
    change f n - _ ≤ _
    rw [sub_div]
    linarith [div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard) (Nat.cast_nonneg n)]
  have hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n) ∧ leastPositive (S n) ≤ n := by
    filter_upwards [hpref.eventually (lt_mem_nhds (hv.trans_le hmass)), hgood] with n hp hg
    have hp' : 0 < semigroupPrefixCard (S n) (M n) := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hp
      simp at hp
    obtain ⟨h1, h2⟩ := Shared.leastPositive_le_of_semigroupPrefixCard_pos hp'
    exact ⟨h1, h2.trans hg.1⟩
  obtain ⟨a, ha, _, hlim⟩ := Shared.boundedTendsto U
    (fun n => (leastPositive (S n) : ℝ) / n) 0 1 (by
      filter_upwards [hx, hU (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      exact ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hn.2)⟩)
  exact ⟨S, B, P, a, ⟨hP, hcore.mono fun _ h => h.1, hlim⟩, ha, hmass,
    hx.mono fun _ h => h.1, hcore.mono fun _ h => h.2, hloss⟩

end Erdos361.Reciprocal
