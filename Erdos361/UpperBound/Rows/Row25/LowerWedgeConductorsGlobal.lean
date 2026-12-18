module

public import Erdos361.UpperBound.Rows.Row25.LowerWedge
public import Erdos361.UpperBound.General.Labels
public import Erdos361.Certificates.LiteralConductor.Rows
public import Erdos361.Certificates.T4PrimeRanks.Cover
import Erdos361.Certificates.T4Conductor.Checker
import Erdos361.UpperBound.Anchors.LiteralConductor
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.Row25.Conductor
import Erdos361.UpperBound.Rows.Row25.G22Guards
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Conductor ceilings for the entire Row 25 lower wedge -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared

def literalOrders : Finset ℕ := {16, 18, 24, 25, 27}

def envelopeOrders : Finset ℕ := {8, 9} ∪ Certificates.T4PrimeRanks.primes

def envelopeFloor : ℕ → ℚ
  | 8 | 9 => 7 / 25
  | 17 => 153 / 575
  | 19 => 209 / 800
  | 23 => 63 / 250
  | 29 => 13 / 55
  | 31 => 47 / 200
  | 37 => 37 / 160
  | 41 => 33 / 145
  | 43 => 43 / 190
  | 47 => 1533 / 6800
  | _ => 0

/-- The zero-label tail ceilings valid over the full cutoff interval for `a ≥ 1/40`. -/
def lowerWedgeGlobalFloor (e : ℕ) : ℚ :=
  if e ∈ literalOrders then Certificates.LiteralConductor.literalCeilingQ e
  else if e = 13 then 1 / 4
  else if e ∈ envelopeOrders then envelopeFloor e
  else 0

private def cornerOK (e k : ℕ) (s D : ℚ) : Bool :=
  let R := (Certificates.T4Conductor.rankQ e k).val
  decide ((1 + (k : ℚ) - 3 * (e : ℚ) / 13) * s + (R - 1 / 2) * D ≤ R - (e : ℚ) / 52 ∧
    ((k : ℚ) - 3 * (e : ℚ) / 13) * s + (R + 1 / 2) * D ≤ R - (e : ℚ) / 52 + 1 / 40)

private def cornersOK (e : ℕ) (C : ℚ) : Bool :=
  (List.range (Row19.conductorTop e + 1)).all fun k =>
    cornerOK e k (41 / 180) 0 && cornerOK e k (41 / 180) C &&
      cornerOK e k (47 / 200) 0 && cornerOK e k (47 / 200) C

private theorem cornerOK_sound {e k : ℕ} {s D : ℚ} (h : cornerOK e k s D = true) :
    let R : ℝ := (Certificates.T4Conductor.rankQ e k).val
    (1 + (k : ℝ) - 3 * (e : ℝ) / 13) * (s : ℝ) + (R - 1 / 2) * (D : ℝ) ≤ R - (e : ℝ) / 52 ∧
      ((k : ℝ) - 3 * (e : ℝ) / 13) * (s : ℝ) + (R + 1 / 2) * (D : ℝ) ≤ R - (e : ℝ) / 52 + 1 / 40 := by
  simp only [cornerOK, decide_eq_true_eq] at h
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem envelopeOrder_shape {e : ℕ} (he : e ∈ envelopeOrders) :
    e = 8 ∨ e = 9 ∨ e ∈ Certificates.T4PrimeRanks.primes := by
  simpa only [envelopeOrders, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using he

private theorem envelopeOrder_conductor {e : ℕ} (he : e ∈ envelopeOrders) : Row19.ConductorOrder e := by
  rcases envelopeOrder_shape he with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have hp : e.Prime := by
    simp only [Certificates.T4PrimeRanks.primes, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Or.inr (Or.inr ⟨hp, fun J hJ => Row19.primeRankLower_t4 h hJ⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem envelopeOrder_checked {e : ℕ} (he : e ∈ envelopeOrders) :
    2 ≤ e ∧ 0 ≤ lowerWedgeGlobalFloor e ∧ lowerWedgeGlobalFloor e ≤ 7 / 25 ∧
      cornersOK e (lowerWedgeGlobalFloor e) = true := by
  rcases envelopeOrder_shape he with rfl | rfl | hp
  · decide +kernel
  · decide +kernel
  simp only [Certificates.T4PrimeRanks.primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every entry of the conductor table is a nonnegative height. -/
theorem lowerWedgeGlobalFloor_nonneg (e : ℕ) : 0 ≤ lowerWedgeGlobalFloor e := by
  unfold lowerWedgeGlobalFloor
  split_ifs with hLit h13 hEnv
  · unfold Certificates.LiteralConductor.literalCeilingQ
    split_ifs <;> norm_num
  · norm_num
  · simpa [lowerWedgeGlobalFloor, hLit, h13, hEnv] using (envelopeOrder_checked hEnv).2.1
  · exact le_rfl

private theorem conductor_le_of_globalCorners {e k : ℕ} {C : ℚ} {s a D : ℝ}
    (he : 2 ≤ e) (hk : k ≤ Row19.conductorTop e) (hcheck : cornersOK e C = true)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (hD : 0 ≤ D) (hD' : D ≤ (C : ℝ)) :
    max (s - D / 2) (D / 2 - a) + (k : ℝ) * s - (1 - D) * Row19.conductorRank e k ≤
      (e : ℝ) * bound s := by
  unfold cornersOK at hcheck
  have h := List.all_eq_true.mp hcheck k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩ := h
  have h00 := cornerOK_sound h₀₀
  have h01 := cornerOK_sound h₀₁
  have h10 := cornerOK_sound h₁₀
  have h11 := cornerOK_sound h₁₁
  dsimp only at h00 h01 h10 h11
  have h00' : ((41 / 180 : ℚ) : ℝ) = 41 / 180 := by norm_num
  have h11' : ((47 / 200 : ℚ) : ℝ) = 47 / 200 := by norm_num
  rw [h00', Rat.cast_zero] at h00
  rw [h00'] at h01
  rw [h11', Rat.cast_zero] at h10
  rw [h11'] at h11
  have h₁ := Row19.le_of_corners hs hs' hD hD' h00.1 h01.1 h10.1 h11.1
  have h₂ := Row19.le_of_corners hs hs' hD hD' h00.2 h01.2 h10.2 h11.2
  have hR : Row19.conductorRank e k = ((Certificates.T4Conductor.rankQ e k).val : ℝ) := by
    rw [Row19.conductorRank, Certificates.T4Conductor.rankQ_val e k he]
    split_ifs <;> simp [primeConductorRankBound]
  rw [hR, bound]
  rcases max_cases (s - D / 2) (D / 2 - a) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith only [h₁, h₂, ha]

/-- A zero-label tail at a positive table entry gives the Row 25 prefix bound. -/
theorem lowerWedge_le_of_globalFloor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (has : a ≤ s) {e : ℕ} (he : 0 < lowerWedgeGlobalFloor e)
    (htail : LabelTail U S e 0 (lowerWedgeGlobalFloor e : ℝ)) : P s ≤ bound s := by
  by_cases hLit : e ∈ literalOrders
  · apply lowerWedge_le_of_literalTail hP h4620 hs hs' hLit _ htail
    simp [lowerWedgeGlobalFloor, hLit, Anchors.literalCeiling]
  by_cases h13 : e = 13
  · subst e
    apply profile_le_bound_of_g22Tail_least hP h4620 (by linarith) hs hs' _ htail
    exact Or.inl ⟨by decide, by norm_num [lowerWedgeGlobalFloor, literalOrders]⟩
  by_cases hEnv : e ∈ envelopeOrders
  · obtain ⟨he₂, hC₀, hC₁, hcheck⟩ := envelopeOrder_checked hEnv
    have h420 := h4620.mono fun _ h => (by decide : 420 ∣ 4620).trans h
    have hC₀' : (0 : ℝ) ≤ lowerWedgeGlobalFloor e := by exact_mod_cast hC₀
    have hC₁' : (lowerWedgeGlobalFloor e : ℝ) ≤ 7 / 25 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hC₁
      push_cast at h
      exact h
    obtain ⟨D, k, hD, hD', hk, hmass⟩ := profile_le_of_conductor_least hP h420
      (envelopeOrder_conductor hEnv) (by linarith) has hC₀' (by linarith only [hs', hC₁']) htail
    have he₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    exact le_of_mul_le_mul_left
      (hmass.trans (conductor_le_of_globalCorners he₂ hk hcheck hs hs' ha hD hD')) he₀
  simp [lowerWedgeGlobalFloor, hLit, h13, hEnv] at he

/-- Under Row 25 excess, every positive ceiling in the global table excludes its zero-label tail. -/
theorem lowerWedge_noTail_of_globalFloor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1 / 40 ≤ a) (has : a ≤ s) (hex : bound s < P s)
    {e : ℕ} (he : 0 < lowerWedgeGlobalFloor e) :
    ¬ LabelTail U S e 0 (lowerWedgeGlobalFloor e : ℝ) :=
  fun htail => hex.not_ge (lowerWedge_le_of_globalFloor hP h4620 hs hs' ha has he htail)

end Erdos361.Row25
