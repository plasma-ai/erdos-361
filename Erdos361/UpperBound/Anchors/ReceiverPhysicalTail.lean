module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical pair tails with the order-51 deficit -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Anchors

/-- Two fibers with at most two elevenths of a label period of combined holes fill their
sum label from the indicated physical cutoff, with `2 * e` allowed for lattice rounding. -/
theorem mem_of_receiver51_windowHoles {S : AddSubmonoid ℕ} {x e T₁ T₂ z : ℕ}
    {α β : ZMod e} (hx : x ∈ S) (hx0 : 0 < x) (he : 0 < e) (hex : e ∣ x)
    (hholes : 11 * (windowHoles S x e T₁ α + windowHoles S x e T₂ β) ≤ 2 * (x / e))
    (hz : (z : ZMod e) = α + β)
    (hzbound : (T₁ : ℝ) + T₂ - 20 * (x : ℝ) / 11 + 2 * (e : ℝ) ≤ z) : z ∈ S := by
  let d₁ := windowHoles S x e T₁ α
  let d₂ := windowHoles S x e T₂ β
  have hφ : e * (x / e) = x := Nat.mul_div_cancel' hex
  have hφ0 : 0 < x / e := Nat.div_pos (Nat.le_of_dvd hx0 hex) he
  have hbudget : 2 * (d₁ + d₂) + 1 ≤ x / e := by
    change 11 * (d₁ + d₂) ≤ 2 * (x / e) at hholes
    omega
  have hφR : (e : ℝ) * (x / e : ℕ) = x := by exact_mod_cast hφ
  have hholesR : (11 : ℝ) * ((d₁ : ℝ) + d₂) ≤ 2 * (x / e : ℕ) := by
    exact_mod_cast hholes
  have hwidth : (e : ℝ) * ((d₁ : ℝ) + d₂) ≤ 2 * (x : ℝ) / 11 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 11)).2
    have hmul := mul_le_mul_of_nonneg_left hholesR (Nat.cast_nonneg (α := ℝ) e)
    nlinarith only [hmul, hφR]
  obtain ⟨w₁, hw₁⟩ := Shared.exists_windowStart he T₁ x α
  obtain ⟨w₂, hw₂⟩ := Shared.exists_windowStart he T₂ x β
  have hw₁R : (w₁ : ℝ) ≤ (T₁ : ℝ) - x + e := by exact_mod_cast hw₁.2.2
  have hw₂R : (w₂ : ℝ) ≤ (T₂ : ℝ) - x + e := by exact_mod_cast hw₂.2.2
  have hbelow : w₁ + w₂ + e * ((d₁ : ℤ) + d₂) ≤ z := by
    exact_mod_cast (show (w₁ : ℝ) + w₂ + e * ((d₁ : ℝ) + d₂) ≤ z by
      linarith only [hw₁R, hw₂R, hwidth, hzbound])
  refine Shared.filledTails S x e 2 ![T₁, T₂] ![α, β] ![w₁, w₂] hx he hex (Or.inl rfl)
    ?_ ?_ z ?_ ?_
  · intro i
    fin_cases i
    · exact hw₁
    · exact hw₂
  · simpa [Fin.sum_univ_two, d₁, d₂] using hbudget
  · simpa [Fin.sum_univ_two] using hz
  · simpa [Fin.sum_univ_two, d₁, d₂] using hbelow

/-- The two-slot physical tail used by the exceptional receiver at order 51. -/
theorem labelTail_of_receiver51_windowHoles {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T₁ T₂ : ℕ → ℕ} {a t u : ℝ} {e : ℕ} {α β : ZMod e} (hl : l ≤ atTop)
    (hx : ∀ᶠ n in l, 0 < x n ∧ x n ∈ S n) (he : 0 < e)
    (hxlim : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a))
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) l (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) l (𝓝 u))
    (hfibers : ∀ᶠ n in l, e ∣ x n ∧ 11 * (windowHoles (S n) (x n) e (T₁ n) α +
      windowHoles (S n) (x n) e (T₂ n) β) ≤ 2 * (x n / e)) :
    LabelTail l S e (α + β) (t + u - 20 * a / 11) := by
  let H := fun n => (T₁ n : ℝ) + T₂ n - 20 * (x n : ℝ) / 11 + 2 * (e : ℝ)
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hl
  have hlim : Tendsto (fun n => H n / n) l (𝓝 (t + u - 20 * a / 11)) := by
    have h' := ((hT₁.add hT₂).sub ((hxlim.const_mul 20).div_const 11)).add herr
    convert h' using 1
    · funext n
      dsimp [H]
      ring
    · ring
  intro ε hε
  have hnear := hlim.eventually (gt_mem_nhds (show
    t + u - 20 * a / 11 < t + u - 20 * a / 11 + ε by linarith))
  filter_upwards [hnear, hx, hfibers, hl (eventually_gt_atTop 0)] with n
    hnlim ⟨hnx, hnxS⟩ ⟨hdiv, hholes⟩ hn
  intro z hz hzbound
  have hcut : H n / n < t + u - 20 * a / 11 + ε := hnlim
  have hbound := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hcut
  exact mem_of_receiver51_windowHoles hnxS hnx he hdiv hholes hz
    (hbound.le.trans hzbound)

end Erdos361.Anchors
