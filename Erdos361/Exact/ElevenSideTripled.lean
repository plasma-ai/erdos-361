module

public import Erdos361.Exact.ElevenSideTripledTop
import Erdos361.Exact.ElevenSideWidths
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith

/-! # The tripled pair bound at equality above three tenths -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared A15

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At a saturated order the double of the core leaves at most
four elevenths of the classes available. -/
private theorem eleven_side_tripled_saturated (D : ElevenSideData U S P a s)
    {t u : ℝ} {e : ℕ} (Q : Row20.ActualShortTripledPair U S P a t u e)
    (he : 11 ≤ e) (he₃ : e % 3 = 2) (hcut : 2 * (t + u) + s < 1) : False := by
  have : NeZero e := ⟨by omega⟩
  obtain ⟨hC, hslots⟩ : (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 ∧
      Q.leftLabels.card + Q.rightLabels.card = (Q.leftLabels + Q.rightLabels).card + 1 := by
    rcases Q.ranks with h8 | ⟨rfl, hcore, hk⟩ | ⟨-, hcore, hk⟩
    · exact absurd h8 (by omega)
    · exact ⟨hcore, by omega⟩
    · exact ⟨hcore, hk⟩
  set C := Q.leftLabels + Q.rightLabels
  have hx := Row2.minimumPeriod D.hP (D.hS.mono fun _ h => h.2) D.ha
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.rightLabels := by
    filter_upwards [D.hS, Q.labels] with n hn hlabel
    exact ⟨hn.2, hlabel.1, hlabel.2.2⟩
  have h3 : (3 : ℝ) * C.card = e + 1 := by exact_mod_cast (show 3 * C.card = e + 1 by omega)
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = C.card + 1 := by
    exact_mod_cast hslots
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast he
  have hrank : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ 4 / 11 * (e : ℝ) := by
    linarith
  have hTwo : sumFinset (fun _ : Fin 2 => C) = C + C := by
    change (0 : Finset (ZMod e)) + C + C = C + C
    simp
  have h0 : (0 : ZMod e) ∈ C := Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  have hap : Aperiodic (sumFinset (fun _ : Fin 2 => C)) := by
    rw [hTwo]
    exact Aperiodic.of_add Q.aperiodic
  have hkneser := sum_card_le_of_aperiodic (k := 2) (by norm_num) (fun _ => C)
    (fun _ => ⟨0, h0⟩) hap
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hTwo] at hkneser
  refine eleven_side_tripled_tails (C := C + C) D hcut
    (Q.labels.mono fun _ h => h.2.1) (fun r hr => ?_) (by omega)
  have hr : r ∈ sumFinset (fun _ : Fin 2 => Q.leftLabels + Q.rightLabels) := by
    rw [hTwo]
    exact hr
  have h := (repeated_core_profile_tails Q.order_pos hx D.hP.le_atTop Q.smaller_limit
    Q.larger_limit Q.left_mass Q.right_mass hQ hrank Q.excess (k := 2) (by norm_num) hr).1
  simpa using h

/-- The tripled pair gate uses the strict comparison at three tenths
for saturated quotients and the stronger zero cap for the other widths. -/
theorem eleven_side_tripled (D : ElevenSideData U S P a s) (ha : a ≤ 39 / 1000) :
    ∀ t u, 0 ≤ t → t ≤ u → u ≤ s → 3 * (t + u) ≤ 1 + a →
      (t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) →
      windowMass P a t + windowMass P a u ≤ 4 / 11 * a := by
  intro t u ht htu hu hb hsum
  by_contra! hle
  obtain ⟨e, ⟨Q⟩⟩ := Row20.exists_actualShortTripledPair D.hP D.ha D.hS ht htu hb hle
  by_cases hEight : e = 8
  · subst e
    have h := Row26.profile_le_of_orderEight Q.orderEight D.hP D.hD (D.hS.mono fun _ h => h.2)
      (by linarith) D.hl D.hu hu
    rw [D.hm] at h
    unfold Row21.bound at h
    linarith only [h, D.hu]
  by_cases he : 11 ≤ e ∧ e % 3 = 2
  · exact eleven_side_tripled_saturated D Q he.1 he.2 (by linarith only [ha, D.hu, hb])
  exact D.hm.not_lt (Row21.eleven_side_widths Q D.hP D.hS D.ha D.hl D.hu hb hsum
    hEight (by omega) (eleven_side_short D ha))

end Erdos361.Reciprocal
