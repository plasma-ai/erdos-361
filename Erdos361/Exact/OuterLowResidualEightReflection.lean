module

public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
import Erdos361.UpperBound.Outer.LowBands.Band8Residual
import Erdos361.UpperBound.Rows.T7.DonorSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reflection in the two-row cell of band eight -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The terminal row lies in the interval from `x` to `n/8 - x`. Its
reflection is disjoint since eight copies of a pair would give `n`.
The terminal correction absorbs the rounding at the endpoints. -/
theorem outer_low_eight_reflection {n x D : ℕ} {S : AddSubmonoid ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : 2520 ∣ n)
    (ha : 59 / 1000 ≤ (x : ℝ) / n) (hb : (x : ℝ) / n ≤ 11 / 180) :
    correctedBandRowMass S 8 n x ⌊bandJoin 8 * n⌋₊ D 1 ≤ 1 / 16 - (x : ℝ) / n := by
  classical
  let E := ⌊bandJoin 8 * n⌋₊
  let N := n / 8
  have hN : 8 * N = n := Nat.mul_div_cancel' ((by decide : 8 ∣ 2520).trans hdiv)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hjoin : 0 ≤ bandJoin 8 := by rw [bandJoin_eight]; norm_num
  have hE : (E : ℝ) ≤ bandJoin 8 * n := Nat.floor_le (by positivity)
  have hEN : E ≤ N := by
    have he : 8 * E ≤ n := by
      rw [bandJoin_eight] at hE
      exact_mod_cast (show 8 * (E : ℝ) ≤ n by linarith)
    omega
  have h₂ : 2 * x ≤ E := by
    apply Nat.le_floor
    rw [bandJoin_eight]
    push_cast
    linarith only [(div_le_iff₀ hnR).mp hb]
  have h₃ : E < 3 * x := by
    rw [bandJoin_eight] at hE
    exact_mod_cast (show (E : ℝ) < 3 * x by linarith only [hE, (le_div_iff₀ hnR).mp ha, hnR])
  let C := (Finset.Icc 1 (E - x)).filter (· ∈ S)
  have hc : C ⊆ Finset.Icc x (N - x) := by
    intro y hy
    obtain ⟨hyI, hyS⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy₀, hy₁⟩ := Finset.mem_Icc.mp hyI
    exact Finset.mem_Icc.mpr ⟨hmin y hyS hy₀, by omega⟩
  have hr := T7.two_mul_card_le_of_reflect hc (N := N) (by omega) (by
    intro y hy hy'
    have hyN := (Finset.mem_Icc.mp (hc hy)).2
    have hs := S.add_mem (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy').2
    rw [show y + (N - y) = N by omega] at hs
    exact hmiss (by simpa only [smul_eq_mul, hN] using S.nsmul_mem hs 8))
  have hcount : 16 * (C.card : ℝ) + 16 * x ≤ n + 16 * D := by
    exact_mod_cast (show 16 * C.card + 16 * x ≤ n + 16 * D by omega)
  have hm : bandRowMass S n x E 1 ≤ 1 / 16 - (x : ℝ) / n + D / n := by
    have hrow : 1 < E / x := (Nat.le_div_iff_mul_le hx).mpr h₂
    rw [bandRowMass, ite_eq_left hrow, one_mul,
      rowResidues_card_eq_prefix_of_lt_twice hx hxS hmin (by omega) (by omega)]
    change (C.card : ℝ) / n ≤ _
    rw [div_le_iff₀ hnR, add_mul, sub_mul, div_mul_cancel₀ _ hnR.ne', div_mul_cancel₀ _ hnR.ne']
    linarith only [hcount]
  have ha₀ : 0 < (x : ℝ) / n := by positivity
  have hM : ⌊bandJoin 8 / ((x : ℝ) / n)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ ha₀, div_lt_iff₀ ha₀, bandJoin_eight]
    push_cast
    constructor <;> linarith
  unfold correctedBandRowMass
  dsimp only
  rw [hM, ite_eq_left (by decide : 1 = 2 - (1 : ℕ))]
  exact max_le (by linarith only [hb])
    (by linarith only [hm, show 0 ≤ (x : ℝ) / n / D by positivity])

end Erdos361.Reciprocal
