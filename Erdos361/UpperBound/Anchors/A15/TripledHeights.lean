module

public import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
public import Erdos361.UpperBound.Rows.Row20.Basic

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tail heights and label exclusions for the ordinary tripled cores -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared Row20

/-- The lower bound on the combined occupancy of an occupied cross pair,
in units of one fiber. -/
def tripledFiberRate (e : ℕ) : ℚ := 179 * (e : ℚ) / 500 - ((e + 1) / 3 : ℕ) + 1

/-- The common bounding height in each repeated core support. -/
def tripledHeight (e k : ℕ) : ℚ :=
  let f := tripledFiberRate e
  if (k : ℚ) * (2 * f - 2) ≥ 1 then
    max (921 / 3080) (k * (1 / 3 + (1 / 3 - f) * (414127999 / 32541250000)))
  else
    k * (1 - 921 / 3080) / 2

private theorem tripledHeightsOK : deepTripledOrders.all (fun e =>
    decide (1 ≤ tripledFiberRate e ∧
      (921 / 3080 : ℚ) ≤ tripledHeight e 1 ∧ tripledHeight e 1 < tripledHeight e 2 ∧
      tripledHeight e 2 < tripledHeight e 3 ∧
      tripledHeight e 1 + 2 * (921 / 3080) < 1 ∧ tripledHeight e 2 + 921 / 3080 ≤ 1)) = true := by
  decide +kernel

/-- The exact heights cover the counting cutoff and have both complement gaps. -/
theorem tripledHeight_bounds {e : ℕ} (he : e ∈ deepTripledOrders) :
    (1 : ℝ) ≤ tripledFiberRate e ∧ anchor ≤ (tripledHeight e 1 : ℝ) ∧
      (tripledHeight e 1 : ℝ) < tripledHeight e 2 ∧
      (tripledHeight e 2 : ℝ) < tripledHeight e 3 ∧
      (tripledHeight e 1 : ℝ) + 2 * anchor < 1 ∧ (tripledHeight e 2 : ℝ) + anchor ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := of_decide_eq_true (List.all_eq_true.mp tripledHeightsOK e he)
  have h₂' : (((921 / 3080 : ℚ) : ℝ)) ≤ (tripledHeight e 1 : ℝ) := Rat.cast_le.mpr h₂
  have h₅' : ((tripledHeight e 1 + 2 * (921 / 3080) : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr h₅
  have h₆' : ((tripledHeight e 2 + 921 / 3080 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr h₆
  exact ⟨by exact_mod_cast h₁, by simpa [anchor] using h₂', Rat.cast_lt.mpr h₃, Rat.cast_lt.mpr h₄,
    by simpa [anchor] using h₅', by simpa [anchor] using h₆'⟩

/-- Enlarging a certified tail height or applying a normalization of the same
residue preserves the full tail. -/
theorem ProfileTail.transport {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ}
    {u v r q : ZMod d} {H K : ℝ} (htail : ProfileTail U S u r H) (hH : H ≤ K)
    (hres : ∀ z : ZMod d, v * z = q → u * z = r) :
    ProfileTail U S v q K := by
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hZ
  have hHeight : H + ε ≤ K + ε := by linarith only [hH]
  exact hn z (hres _ hz) ((mul_le_mul_of_nonneg_right hHeight
    (Nat.cast_nonneg n)).trans hZ)

/-- The limiting heights used by the finite width checks are supplied by
the full tails of the actual quotient. Only the order-eight branch uses
a different physical argument. -/
theorem tripled_profile_tail_at_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T V : ℕ → ℕ} {a t u zt zu : ℝ} {e : ℕ} (he : 0 < e) (he' : e ∈ deepTripledOrders)
    (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (ha : shortStart ≤ a) (ha' : a ≤ (1 - 3 * anchor) / 2) (hb : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzt : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 zt))
    (hzu : Tendsto (fun n => ((rowResidues (S n) (x n) (V n)).card : ℝ) / n) U (𝓝 zu))
    {X Y : Finset (ZMod e)} (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = X ∧
      (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Y)
    (hrank : X.card + Y.card = (e + 1) / 3 + 1)
    (hviol : 179 / 500 * a < zt + zu)
    {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
    ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ) := by
  have hsize : (X.card : ℝ) + Y.card = (((e + 1) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hrank
  let f : ℝ := tripledFiberRate e
  have hf : f = 2 - ((X.card : ℝ) + Y.card - 179 / 500 * e) := by
    dsimp [f, tripledFiberRate]
    push_cast
    rw [hsize]
    ring
  have hf₁ : 1 ≤ f := (tripledHeight_bounds he').1
  have hsmall : (X.card : ℝ) + Y.card - 1 ≤ (179 / 500 : ℝ) * e := by linarith only [hf, hf₁]
  obtain ⟨hrough, hshort⟩ := repeated_core_profile_tails he hx hl hT hV hzt hzu hQ hsmall hviol hk hr
  unfold tripledHeight
  dsimp only
  split_ifs with hfit
  · have hc : ((1 : ℚ) : ℝ) ≤ (((k : ℚ) * (2 * tripledFiberRate e - 2) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hfit
    have hfit' : 1 ≤ (k : ℝ) * (2 * f - 2) := by simpa [f] using hc
    have hshort' := hshort (by nlinarith only [hfit', congrArg (fun z : ℝ => (k : ℝ) * 2 * z) hf])
    apply hshort'.transport _ (fun _ h => h)
    rw [← hf, Rat.cast_max]
    apply le_max_of_le_right
    push_cast
    have hneg : 1 / 3 - f ≤ 0 := by linarith only [hf₁]
    have hbase : t + u - f * a ≤ 1 / 3 + (1 / 3 - f) * shortStart := by
      have h := mul_le_mul_of_nonpos_left ha hneg
      nlinarith only [h, hb]
    simpa only [shortStart, f] using mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg k)
  · apply hrough.transport _ (fun _ h => h)
    push_cast
    have hbase : t + u ≤ (1 - anchor) / 2 := by linarith only [ha', hb]
    norm_num [anchor] at hbase
    have h := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) k)
    linarith only [h]

end Erdos361.A15
