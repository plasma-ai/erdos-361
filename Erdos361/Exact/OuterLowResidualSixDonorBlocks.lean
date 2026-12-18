module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Short prefixes near half the sixth and seventh joins

The available width bounds the product of the difference step and
the Lev parameter by two. An even arity rules out product two. The
unit-step blocks then exclude a family of intervals for the profile.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At an even target, a block of even arity that straddles the target
for product two leaves only the unit-step, parameter-one case. -/
theorem outer_low_donor_blocks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n : ℕ in U, 2 ∣ n)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 < P c) (h₃ : c - a < 3 * P c)
    (k : ℕ) (hk : 4 ≤ k) (he : 2 ∣ k)
    (hpair : ∀ w, 2 * P c ≤ w → w ≤ c - a →
      k * a + 4 * w - 6 * P c < 1 ∧ 1 < k * a + (k - 4 : ℝ) * w + 6 * P c) :
    ∃ w, P c ≤ w ∧ w ≤ c - a ∧ ∀ h m : ℕ, 2 ≤ h → 0 < m →
      P ((1 - h * a - 2 * w + 2 * P c) / m) ≤
      P ((1 - h * a - (h - 2 : ℝ) * w - 2 * P c) / m) := by
  obtain ⟨d, j, ρ, _, b, hd₁, hj₁, _, hb, _, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP hc hp
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith only [hpack, h₃, hb, mul_le_mul_of_nonneg_right h' hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj₁).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd₁).trans hdj
  have hu : d = 1 ∧ j = 1 := by
    by_contra h
    have htwo : d * j = 2 := by interval_cases d <;> interval_cases j <;> omega
    have hdiv : d ∣ 2 := by interval_cases d <;> decide
    have htwo' : (d : ℝ) * j = 2 := by exact_mod_cast htwo
    rw [htwo'] at hpack
    obtain ⟨hL, hR⟩ := hpair (b - a) hpack (by linarith)
    have hends : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1 ∧
        1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c := by
      interval_cases d <;> interval_cases j <;> norm_num at htwo <;> norm_num <;>
        constructor <;> linarith only [hL, hR, hpack, hp]
    obtain ⟨n, hn, hn₂, ho⟩ :=
      ((hfill k (by omega) 1 1 hends.1 hends.2).and (hd.and hP.omits)).exists
    apply ho
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hn₂),
      (ZMod.natCast_eq_zero_iff k d).mpr (hdiv.trans he), zero_mul]
  obtain ⟨rfl, rfl⟩ := hu
  norm_num at hpack
  refine ⟨b - a, hpack, by linarith, ?_⟩
  intro h m hh hm
  have hf := hfill h hh
  have hunit := fun L R hL hR => (hf L R hL hR).mono fun _ hn z => hn z (Subsingleton.elim _ _)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) ha
  apply Row4.profile_le_of_unitBlock hP hunit hm
  · rw [mul_div_cancel₀ _ hm']
    norm_num
  · rw [mul_div_cancel₀ _ hm']
    norm_num
    linarith
  · rw [mul_div_cancel₀ _ hm']
    linarith

end Erdos361.Reciprocal
