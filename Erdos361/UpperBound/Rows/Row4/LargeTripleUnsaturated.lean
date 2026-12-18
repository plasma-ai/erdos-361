module

public import Erdos361.UpperBound.Rows.Row4.LargeTripleSaturated
import Erdos361.UpperBound.Rows.Row4.LargeTripleParameterThree
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOne
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepThree
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepTwo
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The unsaturated large triple of Row 4

Excess forces the donor through `s - 2a` to have mass above `1/12 - 5a/8`.
Its packing bound closes the range from `12/95` up. The remaining donor has
difference step and Lev parameter with product at most three. Eightfold
intervals leave four domains, which the L1 through L4 box proofs close.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

/-- Packing and the eightfold Lev blocks reduce the unsaturated interval to the four donor cases. -/
private theorem largeTriple_unsaturated_false
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 9 ≤ a) (ha' : a ≤ 23 / 180) (hH : 1 / 12 < P (23 / 60))
    (hunsat : 2 * windowMass P a (23 / 60) + windowMass P a (23 / 60 - a) ≤ a) : False := by
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  obtain ⟨hsum, hquarter, -, -, -⟩ := largeTriple_windows hP h420 ha ha' hH
  let c : ℝ := 23 / 60 - 2 * a
  let p := P c
  have hp : 1 / 12 - 5 / 8 * a < p := by
    change 1 / 12 - 5 / 8 * a < P (23 / 60 - 2 * a)
    linarith only [hH, hsum, hquarter, hunsat]
  have hp₀ : 0 < p := by linarith
  have hca : a ≤ c := by dsimp only [c]; linarith only [ha']
  have hsite := profile_sub_le hP.toIsProfile hca
  rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hsite
  have hpack : a < 12 / 95 := by
    change p ≤ (23 / 60 - 2 * a) - a at hsite
    linarith only [hsite, hp]
  have hc₀ : 0 ≤ c := (show 0 ≤ a by linarith only [ha]).trans hca
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hw, hw', hb, hspan, hev, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc₀ hp₀
  have hw'' : b - a ≤ 23 / 60 - 3 * a := by
    dsimp only [c] at hbc
    linarith only [hbc]
  have hprod : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 4 ≤ d * j by omega)
    have hp' := mul_le_mul_of_nonneg_right h' hp₀.le
    change (d : ℝ) * j * p ≤ b - a at hw
    linarith only [hp', hw, hw'', hp, ha]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hprod
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hprod
  have hd4620 : d ∣ 4620 := by interval_cases d <;> decide
  have hexclude (hρ : (8 : ZMod d) * ρ = 0)
      (hlo : 8 * a + 2 * j * (b - a) - j * (j + 1) * d * p < 1)
      (hhi : 1 < 8 * a + (8 - 2 * j) * (b - a) + j * (j + 1) * d * p) : False := by
    have hf := hfill 8 (by omega) 1 1 hlo hhi
    have hmod : ∀ᶠ n : ℕ in U, (n : ZMod d) = (8 : ℕ) * ρ := h4620.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd4620.trans hn)]
      simpa only [Nat.cast_ofNat] using hρ.symm
    obtain ⟨n, ⟨hn, hnρ⟩, hnot⟩ := ((hf.and hmod).and hP.omits).exists
    exact hnot (hn n hnρ (by simp) (by simp))
  change (d : ℝ) * j * p ≤ b - a at hw
  change b - a ≤ (d : ℝ) * (j + 1) * p at hw'
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hw hw'
  · rcases le_or_gt (8 / 65 : ℝ) a with h | h
    · refine hH.not_ge (largeTriple_stepOne_le hP h4620 h hpack.le hH hp hbc
        (by simpa only [one_mul] using hw) (by change b - a ≤ 2 * p; linarith only [hw']) hb hspan ?_ ?_)
      · exact hev.mono fun _ hn => ⟨hn.1, hn.2.2⟩
      · intro k hk L R hL hR
        exact (hfill k (by omega) L R (by norm_num; linarith only [hL])
          (by norm_num; linarith only [hR])).mono fun _ hn z hzL hzR =>
            hn z (Subsingleton.elim _ _) hzL hzR
    · exact (hexclude (Subsingleton.elim _ _) (by norm_num; linarith)
        (by norm_num; linarith)).elim
  · have h : a ≤ 13 / 105 := by linarith
    rcases le_or_gt (7 / 60 : ℝ) a with h' | h'
    · refine hH.not_ge (largeTriple_stepTwo_le hP h4620 h' h hH hp hbc hw
        (by change b - a ≤ 3 * p; linarith only [hw']) hb hspan ?_ ?_)
      · exact hev.mono fun _ hn => ⟨hn.1, hn.2.2⟩
      · intro k hk L R hL hR
        exact (hfill k (by omega) L R (by norm_num; linarith only [hL])
          (by norm_num; linarith only [hR])).mono fun _ hn z hzL hzR =>
            hn z (Subsingleton.elim _ _) hzL hzR
    · exact (hexclude (Subsingleton.elim _ _) (by norm_num; linarith)
        (by norm_num; linarith)).elim
  · have h : a ≤ 16 / 135 := by linarith
    refine hH.not_ge (largeTriple_parameterThree_le hP h4620 ha h hH hp hbc hw
      (by change b - a ≤ 4 * p; linarith only [hw']) hb hspan ?_ ?_)
    · exact hev.mono fun _ hn => ⟨hn.1, hn.2.2⟩
    · intro k hk L R hL hR
      exact (hfill k (by omega) L R (by norm_num; linarith only [hL])
        (by norm_num; linarith only [hR])).mono fun _ hn z hzL hzR =>
            hn z (Subsingleton.elim _ _) hzL hzR
  · have h : a ≤ 13 / 105 := by linarith
    have hmod : (8 : ZMod 2) * ρ = 0 := by
      rw [show (8 : ZMod 2) = 0 by decide, zero_mul]
    exact (hexclude hmod (by norm_num; linarith) (by norm_num; linarith)).elim
  · have h : a ≤ 16 / 135 := by linarith
    by_cases hρ : ρ = 0
    · exact (hexclude (by simp [hρ]) (by norm_num; linarith) (by norm_num; linarith)).elim
    · refine hH.not_ge (largeTriple_stepThree_le hP h4620 ha h hH hp hw (by linarith only [hw']) hw'' hρ ?_)
      intro k hk L R hL hR
      exact hfill k (by omega) L R (by norm_num; linarith only [hL])
        (by norm_num; linarith only [hR])

/-- The saturated and unsaturated triples close the remaining large-scale interval. -/
theorem largeTriple :
    ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 9) (23 / 180) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hc _ ha ha' hH => ?_
  have h4620 := hc.mono fun _ hn => hn.1
  rcases le_or_gt (2 * windowMass P a (23 / 60) + windowMass P a (23 / 60 - a)) a with h | h
  · exact largeTriple_unsaturated_false hP h4620 ha ha' hH h
  · exact hH.not_ge (largeTriple_saturated_le hP h4620 ha ha' hH h)

end Erdos361.Row4
