module

public import Erdos361.Exact.SevenRampData
public import Erdos361.Exact.SevenRampRegions
import Erdos361.UpperBound.Rows.Row14.Left
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two saturated triples on the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The first triple limits the bottom window when its mass exceeds
the order-seven bound. Either way the second triple has enough excess
to force a strict loss through the middle window. -/
theorem seven_ramp_triple (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    (h : RampTriple s a) : False := by
  obtain ⟨haB, has, hg₁, hg₂, hm₁, hm₂⟩ := h
  unfold rampMass at haB hg₁ hg₂ hm₁ hm₂
  have ha := D.ha
  have hl := D.hl
  have hu := D.hu
  have hm := D.hm
  have h30 := D.hS.mono fun _ hn => hn.1
  have hz3 : P (s - 3 * a) = 0 :=
    profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ (by linarith)
  have e₀ : windowMass P a s = P s - P (s - a) := rfl
  have e₁ : windowMass P a (s - a) = P (s - a) - P (s - 2 * a) := by
    rw [windowMass, show s - a - a = s - 2 * a by ring]
  have e₂ : windowMass P a (s - 2 * a) = P (s - 2 * a) := by
    rw [windowMass, show s - 2 * a - a = s - 3 * a by ring, hz3, sub_zero]
  have hpair := hc (s - a) (s - 2 * a) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [e₁, e₂] at hpair
  have hz₀ := T3.windowMass_le_half D.hP ha (t := s) (by linarith)
  rw [e₀] at hz₀
  have hfin (g : ℝ) (hg : 0 < g)
      (hU : g ≤ (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a)
      (hnum : a / 2 + (s - 2 * a) / 7 + 6 * max 0 (4 * s - 1 - 5 * a - 7 * g) / 7 <
        (3 * s - 1 / 2) / 7) : False := by
    -- Choose a cutoff strictly below the purity height. The strict
    -- numerical bound leaves room for the sites above this cutoff.
    have hlt : max a ((7 * s - 9 * a / 2 - 7 * P s) / 6) <
        min (s - a) (1 - 3 * s + 4 * a + 7 * g) := by
      refine max_lt (lt_min (by linarith) (by linarith)) (lt_min ?_ ?_)
      · linarith [le_max_left 0 (4 * s - 1 - 5 * a - 7 * g)]
      · linarith [le_max_right 0 (4 * s - 1 - 5 * a - 7 * g)]
    obtain ⟨t, ht, ht'⟩ := exists_between hlt
    obtain ⟨hat, hlow⟩ := max_lt_iff.mp ht
    obtain ⟨hts, hhigh⟩ := lt_min_iff.mp ht'
    have hp := Row14.triple_pure D.hP h30 ha (t₀ := s) (t₁ := s - a) (t₂ := s - a)
      (δ := (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a) le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith) (hg.trans_le hU)
      (by rw [e₀, e₁]; ring) t hat.le (by linarith) (by linarith)
    linarith [profile_sub_le D.hP.toIsProfile hts.le]
  rcases le_or_gt (P (s - 2 * a)) ((s - 3 * a) / 7) with hz₂ | hz₂
  · exact hfin _ hg₁ (by linarith) hm₁
  let d := max 0 (4 * s - 1 - 6 * a) / 7
  have hd₀ : 0 ≤ d := by unfold d; linarith [le_max_left 0 (4 * s - 1 - 6 * a)]
  have hd₁ : (4 * s - 1 - 6 * a) / 7 ≤ d := by
    unfold d
    linarith [le_max_right 0 (4 * s - 1 - 6 * a)]
  have hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a + d := by
    by_contra! hV
    have hp := Row14.triple_pure D.hP h30 ha (t₀ := s) (t₁ := s) (t₂ := s - 2 * a)
      (δ := 2 * (P s - P (s - a)) + P (s - 2 * a) - a) (by linarith) le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [e₀, e₂]; ring) (s - 2 * a) (by linarith) (by linarith) (by linarith)
    linarith
  exact hfin _ hg₂ (by unfold d at hV; linarith) hm₂

end Erdos361.Reciprocal
