module

public import Erdos361.UpperBound.Rows.Row19.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict sixfold bound below minimum scale one tenth

The large-order term converges to a third of the actual minimum
scale. Thus it stays strictly below one thirtieth even at the left
endpoint of the cutoff range.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row19

theorem fourth_eleven_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs : 2 / 9 ≤ s) (hs' : s ≤ 18629 / 82500)
    (ha : 49 / 500 ≤ a) (ha' : a < 1 / 10) :
    P s < (3 * s - 3 / 10) / 11 := by
  by_contra! hexcess
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have ha₀ : 0 < a := by linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  have hgap : 0 < P s - a / 3 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (4 * a / (3 * (P s - a / 3))))
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans_le ((le_max_left _ _).trans hM.le)
  have hMbound : (M + 4 : ℝ) / (3 * M) * a < P s := by
    have h := (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hM)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let T (n : ℕ) := ⌊s * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  have hL : Tendsto (fun n => ((T n : ℝ) - 2 * x n) / n) U (𝓝 (s - 2 * a)) := by
    simpa only [sub_div, mul_div_assoc] using hT.sub (hx.tendsto.const_mul 2)
  have hconst : Tendsto (fun n : ℕ => (M : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hev : ∀ᶠ n : ℕ in U, 0 < n ∧ x n ≤ T n ∧ T n < 3 * x n ∧ 4 * T n + 1 ≤ n + x n ∧
      3 * T n + 3 * (T n - x n) + 1 ≤ n + x n := by
    have h₁ := (hT.sub hx.tendsto).eventually (lt_mem_nhds (show 0 < s - a by linarith))
    have h₂ := ((hx.tendsto.const_mul 3).sub hT).eventually
      (lt_mem_nhds (show 0 < 3 * a - s by linarith))
    have h₃ := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (hx.tendsto.sub (hT.const_mul 4))).eventually (lt_mem_nhds (show 0 < 1 + (a - 4 * s) by linarith))
    have h₄ := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((hx.tendsto.const_mul 4).sub (hT.const_mul 6))).eventually
      (lt_mem_nhds (show 0 < 1 + (4 * a - 6 * s) by linarith))
    filter_upwards [h₁, h₂, h₃, h₄, hP.le_atTop (eventually_gt_atTop 0)] with n h₁ h₂ h₃ h₄ hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← sub_div, div_pos_iff_of_pos_right hn'] at h₁
    rw [← mul_div_assoc, ← sub_div, div_pos_iff_of_pos_right hn'] at h₂
    rw [← mul_div_assoc, ← sub_div, ← div_self hn'.ne', ← add_div,
      div_pos_iff_of_pos_right hn'] at h₃
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← div_self hn'.ne', ← add_div,
      div_pos_iff_of_pos_right hn'] at h₄
    have hxT : x n ≤ T n := by exact_mod_cast (show (x n : ℝ) ≤ T n by linarith)
    refine ⟨hn, hxT, by exact_mod_cast (show (T n : ℝ) < 3 * x n by linarith), ?_, ?_⟩
    · exact_mod_cast (show (4 * T n : ℝ) < n + x n by linarith)
    · have : 3 * T n + 3 * (T n - x n) < n + x n := by
        have hc : ((T n - x n : ℕ) : ℝ) = T n - x n := Nat.cast_sub hxT
        exact_mod_cast (show (3 * T n + 3 * (T n - x n : ℕ) : ℝ) < n + x n by
          push_cast [hc]; linarith)
      omega
  have hcases : ∀ᶠ n in U, (∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      1 / 10 * α + sixfoldWidth * β ≤ 1 / 30 - 97 / 151250 ∧
      (semigroupPrefixCard (S n) (T n) : ℝ) ≤ x n * α + ((T n - 2 * x n : ℕ) : ℝ) * β + M) ∨
      3 * M * semigroupPrefixCard (S n) (T n) ≤ (M + 4) * x n := by
    filter_upwards [hx.mem, hx.tendsto.eventually (lt_mem_nhds ha₀), hP.omits, h420, hev]
      with n hxS hxpos hno hdn hn
    obtain ⟨-, hxT, hT3, h4, h6⟩ := hn
    have hx₀ : 0 < x n := Nat.pos_of_ne_zero fun h => by simp [h] at hxpos
    exact sixfold_count hxS hx₀ (fun z hz hz₀ => Nat.sInf_le ⟨hz₀, hz⟩) hno hdn hxT hT3 h4 h6
  have h2x : ∀ᶠ n in U, 2 * x n ≤ T n := by
    filter_upwards [hL.eventually (lt_mem_nhds (show 0 < s - 2 * a by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    rw [div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
    exact_mod_cast (show 2 * (x n : ℝ) ≤ T n by linarith)
  have hdens (n : ℕ) : prefixDensity (S n) n s = (semigroupPrefixCard (S n) (T n) : ℝ) / n := rfl
  rcases Ultrafilter.eventually_or.mp hcases with hsmall | hlarge
  · have hxb := hx.tendsto.eventually
      (gt_mem_nhds (show a < 1 / 10 + (97 / 151250 : ℝ) / 8 by linarith))
    have hLb := hL.eventually
      (gt_mem_nhds (show s - 2 * a < sixfoldWidth + (97 / 151250 : ℝ) / 8 by
      unfold sixfoldWidth; linarith))
    have hMb := hconst.eventually
      (gt_mem_nhds (show (0 : ℝ) < (97 / 151250 : ℝ) / 8 by positivity))
    have hle : P s ≤ 1 / 30 - (97 / 151250 : ℝ) / 2 := by
      refine le_of_tendsto (hP.tendsto s) ?_
      filter_upwards [hsmall, hxb, hLb, hMb, hev, h2x] with n hαβ hxn hLn hMn hevn h2xn
      obtain ⟨α, β, hα₀, hα₁, hβ₀, hβ₁, henv, hc⟩ := hαβ
      obtain ⟨hn, -⟩ := hevn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [hdens, div_le_iff₀ hn']
      rw [div_lt_iff₀ hn'] at hxn hLn hMn
      have hLc : ((T n - 2 * x n : ℕ) : ℝ) = T n - 2 * x n := by
        norm_num [Nat.cast_sub h2xn]
      rw [hLc] at hc
      have h₁ := mul_le_mul_of_nonneg_right hxn.le hα₀
      have h₂ := mul_le_mul_of_nonneg_right hLn.le hβ₀
      have h₃ := mul_le_mul_of_nonneg_right henv hn'.le
      have h₄ := mul_le_mul_of_nonneg_right hα₁ hn'.le
      have h₅ := mul_le_mul_of_nonneg_right hβ₁ hn'.le
      linarith
    linarith
  · have hle : P s ≤ (M + 4 : ℝ) / (3 * M) * a := by
      refine le_of_tendsto_of_tendsto (hP.tendsto s) (hx.tendsto.const_mul _) ?_
      filter_upwards [hlarge, hev] with n hc hevn
      obtain ⟨hn, -⟩ := hevn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [hdens, div_le_iff₀ hn', mul_div_assoc', div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      have : (3 * M * semigroupPrefixCard (S n) (T n) : ℝ) ≤ (M + 4) * x n := by
        exact_mod_cast hc
      linarith
    linarith

end Erdos361.Reciprocal
