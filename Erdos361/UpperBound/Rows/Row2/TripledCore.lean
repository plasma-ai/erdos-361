module

public import Erdos361.UpperBound.Anchors.A15.TripledHeights
public import Erdos361.UpperBound.Anchors.A15.TripledProfile
public import Erdos361.UpperBound.Rows.Row2.Basic

import Mathlib.Tactic.NormNum

/-! # Core comparisons at the fixed Row 2 tripled rate -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row2

open A15 Shared

/-- A physical comparison on every fixed core for this order rules out a
violation in the actual quotient. -/
theorem profile_cap_of_tripled_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} {e : ℕ} (he : 0 < e) (he' : e ∈ deepTripledOrders)
    (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n))
    (hex : bound < P cutoff)
    (hcore : ∀ {C : Finset (ZMod e)} {b : ZMod e}, C.card = (e + 1) / 3 → 0 ∈ C →
      b ∉ C + C + C → Aperiodic (C + C + C) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
        ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ)) →
      (∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
        ProfileTail U S (1 : ZMod e) r ((k : ℝ) * (87 / 250))) → P cutoff ≤ bound) :
    windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num [shortEnd] : 0 < shortEnd).trans_le ha
  have hx := minimumPeriod hP hmin ha₀
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ := exists_fixed_tripled_labels (hQ.mono fun _ h => h.1)
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hQ.and hlabels).exists
  have hranks := hn.2
  dsimp only [SaturatedTripledRanks] at hranks
  rw [hXn, hYn] at hranks
  obtain ⟨hcard, hslots⟩ : (X + Y).card = (e + 1) / 3 ∧ X.card + Y.card = (e + 1) / 3 + 1 := by
    rcases hranks with h8 | ⟨-, -, -, -, hcard, hslot⟩
    · subst e
      simp [deepTripledOrders] at he'
    · exact ⟨hcard, hslot.trans (congrArg (· + 1) hcard)⟩
  have hz : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  have hfixed : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = X ∧
      (rowResidues (S n) (leastPositive (S n)) (V n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Y :=
    (hmin.and hlabels).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hUpper : a ≤ (1 - 3 * Row20.anchor) / 2 := haU.trans (by norm_num [highStart, Row20.anchor])
  have hraw (k : ℕ) (hk : 0 < k) (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ) :=
    tripled_profile_tail_at_height he he' hx hP.le_atTop ha hUpper hbudget hT hV hzT hzV hfixed hslots hviol hk hr
  have hsmall : (X.card : ℝ) + Y.card - 1 ≤ (179 / 500 : ℝ) * e := by
    have hf : ((1 : ℚ) : ℝ) ≤ (tripledFiberRate e : ℝ) := Rat.cast_le.mpr (by exact_mod_cast (tripledHeight_bounds he').1)
    have hsize : (X.card : ℝ) + Y.card = (((e + 1) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hslots
    simp only [tripledFiberRate, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] at hf
    linarith only [hf, hsize]
  have hrough (k : ℕ) (hk : 0 < k) (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod e) r ((k : ℝ) * (87 / 250)) := by
    apply (repeated_core_profile_tails he hx hP.le_atTop hT hV hzT hzV hfixed hsmall hviol hk hr).1.transport _
      (fun _ h => h)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    norm_num [highStart] at haU
    linarith only [haU, hbudget]
  exact (not_le_of_gt hex) (hcore hcard hz hmiss haper (hlabels.mono fun _ h => h.2.1) hraw hrough)

end Erdos361.Row2
