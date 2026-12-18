module

public import Erdos361.Exact.OuterLargeData
import Erdos361.Exact.OuterLargeTrimBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lev compression at equality in the outer bands

The direct quadratic test bounds the arity. Under the scalar test,
failure of that bound gives a unit-step interval wider than the
least positive member and starting below the target.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem outer_large_trim {k d κ : ℕ} {a b m s : ℝ}
    (hk : 10 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ))
    (ha : 0 ≤ a) (hb : b ≤ s) (hm : bandBase k s ≤ m) (hd : 1 ≤ d) (hκ : 1 ≤ κ)
    (hlo : (κ : ℝ) * (d * m) ≤ b - a) (hhi : b - a ≤ ((κ : ℝ) + 1) * (d * m))
    (hscale : OuterLargeScale k a s) :
    ((κ : ℝ) + 1) * (a + b + d * m) ≤ 1 ∨
    (d = 1 ∧ ∃ H : ℕ, 2 * κ ≤ H ∧ (H : ℝ) * a + outerLargeLoss d κ a b m < 1 ∧
      a < (H : ℝ) * (b - a) - 2 * outerLargeLoss d κ a b m) := by
  have hbase : bandBaseline k ≤ bandBase k s := le_max_left _ _
  have hB : 0 < bandBase k s :=
    (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le hbase
  have hm₀ := hB.trans_le hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm' := le_mul_of_one_le_left hm₀.le hd'
  have ht := (le_mul_of_one_le_left (hm₀.le.trans hm') hκ').trans hlo
  have htB := hm.trans hm'
  refine or_iff_not_imp_left.mpr fun hfail => ?_
  have hX := lt_of_not_ge hfail
  have hold : a ^ 2 < (s + bandBase k s) ^ 2 - bandBase k s := by
    by_contra! h
    have hbound := levTrim_arity_bound ha hb hB htB ht hlo
    have hq : ((s + bandBase k s) ^ 2 - a ^ 2) / bandBase k s ≤ 1 :=
      (div_le_iff₀ hB).mpr (by linarith)
    linarith only [hX, hbound, hq]
  rcases hscale with ⟨h, -⟩ | ⟨-, h⟩ | ⟨hk₁, A, hA, hAa, hq⟩
  · omega
  · exact False.elim (hold.not_ge h)
  obtain ⟨ht₂, hwide⟩ := outer_trim_sizes hk₁ hl.le hu.le ha hb htB ht hlo hX
  have hd₁ : d = 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    linarith [mul_le_mul_of_nonneg_right h₂ hm₀.le]
  subst d
  simp only [Nat.cast_one, one_mul] at ht₂ ht hlo hhi hX
  let θ : ℝ := if k < 28 then 3 / 2 else 1
  have hθ : 1 ≤ θ := by dsimp [θ]; split_ifs <;> norm_num
  have hθ' : θ ≤ 3 / 2 := by dsimp [θ]; split_ifs <;> norm_num
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hs : s ≤ 1 / 18 := hu.le.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have htrim := outer_trim_quadratic hl.le hs hA hAa (by linarith) hθ' hq
  have hcost := levTrim_reserve_cost (κ := κ) (u := (a + b + m) / 2) hk₁ (hbase.trans hm)
    (by linarith) (by linarith only [hX]) (hold.le.trans (band_oldTrim_sq_le hk hl.le hu.le))
  have haB := (bandBase_le_two_baseline (by omega) hu.le).trans (hA.trans hAa)
  refine ⟨rfl, ?_⟩
  simpa only [outerLargeLoss, Nat.cast_one, one_mul] using
    outer_trim_reserve ha haB hm ht₂ hb hs hwide ht hθ hlo hhi hcost htrim

end Erdos361.Reciprocal
