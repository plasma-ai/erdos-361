module

public import Erdos361.UpperBound.Rows.Row26.TripledRatedWidths
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Trimmed tripled rows with a short smaller sample -/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared

private theorem shiftedPairGap_of_short_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s rate : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    {h i j : ℕ} (hh : 2 ≤ h) (hij : i ≤ j) (hs : 0 ≤ s) (hbudget : (h : ℝ) * s ≤ 1)
    (hgate : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ max 0 (s - (j : ℝ) * a) → (h : ℝ) * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ rate * a) :
    windowMass P a (s - (i : ℝ) * a) + windowMass P a (s - (j : ℝ) * a) ≤
      rate * a + max 0 (s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / (h : ℝ)) /
        (if i = j then (1 : ℝ) else 2) := by
  let u := s - (i : ℝ) * a
  let v := s - (j : ℝ) * a
  let b := (1 + a) / (h : ℝ)
  change windowMass P a u + windowMass P a v ≤
    rate * a + max 0 (u + v - b) / (if i = j then (1 : ℝ) else 2)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hus : u ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)
  have hvs : v ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) ha.le)
  have hsb : s ≤ b := (le_div_iff₀ hh0).mpr (by linarith)
  have gate {x y : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hy : 0 ≤ y) (hys : y ≤ max 0 v) (hb : x + y ≤ b) :=
    hgate x y hx hxs hy hys (by have := (le_div_iff₀ hh0).mp hb; simpa [mul_comm] using this)
  have hgrowth {x y : ℝ} (hxy : x ≤ y) : windowMass P a y - windowMass P a x ≤ P y - P x := by
    have hmono := profile_monotone hP.toIsProfile (sub_le_sub_right hxy a)
    unfold windowMass
    linarith
  by_cases hfit : u + v ≤ b
  · have hzero (x : ℝ) (hx : x ≤ 0) : windowMass P a x = windowMass P a 0 := by
      unfold windowMass
      rw [profile_of_nonpos hP.toIsProfile hx, profile_of_nonpos hP.toIsProfile (by linarith : x - a ≤ 0),
        profile_of_nonpos hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 0),
        profile_of_nonpos hP.toIsProfile (by linarith : 0 - a ≤ 0)]
    have hmaxx (x : ℝ) : windowMass P a (max 0 x) = windowMass P a x := by
      rcases le_total x 0 with hx | hx
      · rw [max_eq_left hx, hzero x hx]
      · rw [max_eq_right hx]
    have hfit' : max 0 u + max 0 v ≤ b := by
      rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
      · simp [max_eq_left hu, max_eq_left hv]
        linarith
      · simp [max_eq_left hu, max_eq_right hv]
        exact hvs.trans hsb
      · simp [max_eq_right hu, max_eq_left hv]
        exact hus.trans hsb
      · simpa [max_eq_right hu, max_eq_right hv] using hfit
    have hcap := gate (le_max_left 0 u) (max_le hs hus) (le_max_left 0 v) le_rfl hfit'
    rw [hmaxx u, hmaxx v] at hcap
    simpa [max_eq_left (sub_nonpos.mpr hfit)] using hcap
  · let δ := u + v - b
    have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge hfit)
    rw [max_eq_right hδ.le]
    by_cases heq : i = j
    · have huv : u = v := by subst j; rfl
      let w := u - δ / 2
      have hwb : w + w = b := by dsimp [w, δ]; linarith
      have hw0 : 0 ≤ w := by linarith
      have hwu : w ≤ u := by dsimp [w]; linarith
      have hcap := gate hw0 (hwu.trans hus) hw0 ((hwu.trans_eq huv).trans (le_max_right _ _)) hwb.le
      have hlocal := (hgrowth hwu).trans (profile_sub_le hP.toIsProfile hwu)
      rw [ite_eq_left heq, div_one, ← huv]
      dsimp [w] at hlocal
      linarith
    · have hcut : 0 ≤ v - δ := by dsimp [δ]; linarith
      have hu0 : 0 ≤ u := by linarith
      have hstep : v - δ ≤ v := by linarith
      have hcap := gate hu0 hus hcut (hstep.trans (le_max_right _ _)) (by dsimp [δ]; linarith)
      let j' := h * (j - i) - 1
      have hpos : 1 ≤ h * (j - i) := by
        exact Nat.mul_pos (by omega) (by omega)
      have hcast : (j' : ℝ) = (h : ℝ) * ((j : ℝ) - i) - 1 := by
        dsimp [j']
        rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_sub hij]
        norm_num
      have hmid : (1 - (j' : ℝ) * a) / ((2 * h : ℕ) : ℝ) = (v - δ + v) / 2 := by
        rw [hcast, Nat.cast_mul]
        dsimp [δ, b, u, v]
        field_simp
        ring
      have hlocal := T6.shiftedCenteredStrip hP ha (h := 2 * h) (j := j') (ρ := δ / 2)
        (by omega) (by linarith) (by rw [hmid]; linarith)
      rw [hmid, show (v - δ + v) / 2 + δ / 2 = v by ring,
        show (v - δ + v) / 2 - δ / 2 = v - δ by ring] at hlocal
      rw [ite_eq_right heq]
      linarith [hgrowth hstep]

/-- The paired row keeps the short-sample guarantee after its inward trim. -/
theorem ratedTripledRow {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {i j : ℕ} {g : TripledStrength} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 1 / 25)
    (hex : bound s < P s) (hij : i ≤ j)
    (hshort : g = .full ∨ s - (j : ℝ) * a ≤ (1 + (g.width : ℝ)) * a) :
    windowMass P a (s - (i : ℝ) * a) + windowMass P a (s - (j : ℝ) * a) ≤
      (g.rate : ℝ) * a + max 0 (s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / 3) /
        (if i = j then (1 : ℝ) else 2) := by
  have ha : 0 < a := by linarith only [ha₀]
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hh : 3 * s ≤ 1 := by linarith only [hs₁]
  refine shiftedPairGap_of_short_bound hP ha (by decide : 2 ≤ 3) hij hs (by simpa using hh) ?_
  intro x y hx hxs hy hys hbudget
  have hys' : y ≤ s := hys.trans (max_le hs (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ha.le)))
  have hyfit : g = .full ∨ y ≤ (1 + (g.width : ℝ)) * a := by
    rcases hshort with h | h
    · exact Or.inl h
    · right
      have hw : (0 : ℝ) ≤ g.width := by cases g <;> norm_num [TripledStrength.width]
      exact hys.trans (max_le (by positivity) h)
  rcases le_total x y with hxy | hyx
  · exact ratedTripledGate hP hclass hs₀ hs₁ ha₀ ha₁ hex hx hxy hys' (by simpa using hbudget)
      (hyfit.imp id (hxy.trans ·))
  · rw [add_comm]
    exact ratedTripledGate hP hclass hs₀ hs₁ ha₀ ha₁ hex hy hyx hxs
      (by simpa [add_comm] using hbudget) hyfit

end Erdos361.Row26
