module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.UpperBound.Rows.Row26.TripledHeights
public import Erdos361.UpperBound.Rows.Row26.TripledRated
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tail heights at the tripled pair threshold

The shortening test is strict whenever it holds for a listed order
and one of the three required arities. Approaching the rate from
below therefore gives the same height even at equality.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared A15 Row26

private theorem strict_fit {e k : ℕ} (he : e ∈ tripledOrders) (h₃ : k ≤ 3)
    (h : 1 ≤ (k : ℚ) * (2 * fiberRate e - 2)) :
    1 < (k : ℚ) * (2 * fiberRate e - 2) := by
  have hne : ∀ e ∈ tripledOrders, ∀ j : Fin 4,
      (1 : ℚ) ≠ (j.val : ℚ) * (2 * fiberRate e - 2) := by decide +kernel
  exact lt_of_le_of_ne h (hne e he ⟨k, by omega⟩)

/-- For every smaller rate close enough to the limiting one the rank
test still holds. The finite windows and the labels stay fixed. -/
theorem ten_side_tripled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t u c : ℝ} {e k : ℕ} (D : TenSideSmallData U S P a s)
    (Q : RatedTripledPair U S P a t u TripledStrength.full.rate e)
    (ha : 0 < a) (he : e ∈ tripledOrders)
    (hslots : Q.leftLabels.card + Q.rightLabels.card = (e + 1) / 3 + 1)
    (hviol : 48 / 133 * a ≤ windowMass P a t + windowMass P a u)
    (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) (hb : 3 * (t + u) ≤ 1 + a)
    (hc : a ≤ c) (hk : 1 ≤ k) (hk' : k ≤ 3)
    {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod e) r (tailHeight e k s c) := by
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod D.hP ha
  have hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (Q.smaller n)).image
        (ZMod.cast : ZMod (x n) → ZMod e) = Q.leftLabels ∧
      (rowResidues (S n) (x n) (Q.larger n)).image
        (ZMod.cast : ZMod (x n) → ZMod e) = Q.rightLabels := by
    filter_upwards [D.hS, Q.labels] with n hn hlabel
    exact ⟨hn.2, hlabel.1, hlabel.2.2⟩
  let β : ℝ := 48 / 133
  let f (ρ : ℝ) := 2 - ((Q.leftLabels.card : ℝ) + Q.rightLabels.card - ρ * e)
  have hf : f β = (fiberRate e : ℝ) := by
    have h : (Q.leftLabels.card : ℝ) + Q.rightLabels.card =
        (((e + 1) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hslots
    dsimp [f, β, fiberRate]
    push_cast
    rw [h]
    ring
  have hf₁ : 1 < f β := by rw [hf]; exact_mod_cast (fiberRate_bounds he).1
  have hf₂ : f β < 2 := by rw [hf]; exact_mod_cast (fiberRate_bounds he).2
  have hρ : Tendsto id (𝓝[<] β) (𝓝 β) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto f (𝓝[<] β) (𝓝 (f β)) :=
    ((hρ.mul_const (e : ℝ)).const_sub ((Q.leftLabels.card : ℝ) + Q.rightLabels.card)).const_sub 2
  have hnear : ∀ᶠ ρ in 𝓝[<] β, ρ < β ∧ 1 < f ρ :=
    Eventually.and self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hf₁))
  have hbound (ρ : ℝ) (h : ρ < β ∧ 1 < f ρ) :=
    repeated_core_profile_tails Q.order_pos hx D.hP.le_atTop
      Q.smaller_limit Q.larger_limit Q.left_mass Q.right_mass hQ
      (show (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ ρ * e by
        have := h.2
        unfold f at this
        linarith only [this])
      ((mul_lt_mul_of_pos_right h.1 ha).trans_le hviol) hk hr
  unfold tailHeight
  split_ifs with hfit
  · have hfit' : 1 < (k : ℝ) * (2 * f β - 2) := by
      rw [hf]
      exact_mod_cast strict_fit he hk' hfit
    have hbase : t + u - f β * a ≤ s + (2 - f β) * ((1 - 3 * s) / 5) := by
      rcases hsum with hsum | hA
      · rcases le_total a ((1 - 3 * s) / 5) with hA | hA
        · nlinarith only [hsum, hA, hf₂]
        · nlinarith only [hb, hA, hf₁]
      · nlinarith only [hb, hA, hf₁]
    have h₁ := (((hlim.const_mul 2).sub_const 2).const_mul (k : ℝ)).eventually
      (lt_mem_nhds hfit')
    intro ε hε
    have h₂ := (((hlim.mul_const a).const_sub (t + u)).const_mul (k : ℝ)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
    obtain ⟨ρ, h, hfitρ, hheight⟩ := (hnear.and (h₁.and h₂)).exists
    have hshort := (hbound ρ h).2 (by
      change 1 < (k : ℝ) * (2 * f ρ - 2) at hfitρ
      unfold f at hfitρ
      linarith only [hfitρ])
    change (k : ℝ) * (t + u - f ρ * a) < k * (t + u - f β * a) + ε / 2 at hheight
    rw [← hf]
    filter_upwards [hshort (ε / 2) (half_pos hε)] with n hn z hz hZ
    apply hn z hz
    apply le_trans _ hZ
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    change (k : ℝ) * (t + u - f ρ * a) + ε / 2 ≤ _
    linarith only [hheight, mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) k)]
  · obtain ⟨ρ, h⟩ := hnear.exists
    apply (hbound ρ h).1.transport _ (fun _ hz => hz)
    have h := mul_le_mul_of_nonneg_left (show t + u ≤ (1 + c) / 3 by linarith only [hb, hc])
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [h]

end Erdos361.Reciprocal
