module

public import Erdos361.Exact.OrderFiveJoin
public import Erdos361.Exact.RampMore
import Erdos361.Exact.OrderFiveRank
import Erdos361.Exact.RampMoreDouble
import Erdos361.Exact.CriticalLimitBound
import Erdos361.Exact.HalfLarge
import Erdos361.Exact.HalfMiddleStable
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two possible profiles at 17/36

Above minimum scale one ninth the interval estimate applies at the
endpoint itself. At or below it the conductor at the cutoff gives the
missing multiples estimate for both roundings.
-/

@[expose] public section

open Filter Topology Finset
open scoped Classical

namespace Erdos361.Reciprocal

/-- Both choices of prefix admit the same two alternatives. -/
theorem order_five_stable {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (17 / 36)))
    (hu : ∀ n, M n ≤ 17 * n / 36) :
    ∀ᶠ n in atTop, 6 ∣ n → ¬ 5 ∣ n → OrderFiveControl (M n) n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | (6 ∣ n ∧ ¬ 5 ∣ n) ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 3 + 1 ≤ A.card ∧ ¬ (HalfMiddleDense (M n) n A ∨
      (¬ 5 ∣ n ∧ 5000 * ((multiplesInInterval (M n) 5 \ A).card + 10) ≤ M n))}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    obtain ⟨h6, h⟩ := not_forall.mp h
    obtain ⟨h5, h⟩ := not_forall.mp h
    unfold OrderFiveControl at h
    simp only [not_forall, exists_prop] at h
    exact ⟨⟨h6, h5⟩, h⟩
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (by norm_num : (17 : ℝ) / 36 < 1))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  have hsize : ∀ᶠ n in (U : Filter ℕ), (M n : ℝ) / n - 1 / 3 ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 3 * M n ≤ 3 * (A n).card + n := by have := hs n hg; omega
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_left₀ hn', add_mul,
      div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne']
    linarith [show 3 * (M n : ℝ) ≤ 3 * (A n).card + n by exact_mod_cast h]
  obtain ⟨S, B, P, a, hP, _, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num : (0 : ℝ) < 17 / 36 - 1 / 3)
      (hlim.sub (tendsto_const_nhds (x := 1 / 3))) hsize
  have hd := hG.mono fun _ h => h.1
  have h6 := hd.mono fun _ h => h.1
  rcases le_or_gt a (1 / 9) with ha' | ha'
  · have he : P (17 / 36) = 5 / 36 := by
      linarith [ramp_more_cap hP h6 (by norm_num : (1 : ℝ) / 3 ≤ 17 / 36) le_rfl]
    have hC := order_five_small hP (h6.and hx) ha' he.ge
    have hh := (order_five_conductor hP (by norm_num) le_rfl hC (by linarith)).2
    have hflo (n : ℕ) : ⌊(17 : ℝ) / 36 * n⌋₊ = 17 * n / 36 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (17 * n) 36
    simp only [hflo] at hh
    have hh' : Tendsto (fun n => ((multiplesInInterval (M n) 5 \
        ((Icc 1 (M n)).filter (· ∈ S n))).card : ℝ) / n) U (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) _ hh
      refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi, hi'⟩ := mem_Icc.mp hi
      have := hu n
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi, by omega⟩, rfl⟩, ?_⟩
      exact fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (mem_filter.mp h).2⟩)
    have hf := hlim.sub (tendsto_const_nhds (x := 1 / 3))
    rw [show (17 : ℝ) / 36 - 1 / 3 = P (17 / 36) by linarith] at hf
    have hholes := ramp_more_limit (D := fun n => multiplesInInterval (M n) 5) hP
      hlim hf hsize (hG.mono hA) hB hloss hh'
    obtain ⟨n, hg, hn, hcut, hcount⟩ := (hG.and (hpos.and
      ((hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 3 < 17 / 36))).and
        (eventual_linear_bound (by decide : 0 < 3) hU hholes 5000 50000)))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : n ≤ 3 * M n := by
      exact_mod_cast (show (n : ℝ) ≤ 3 * M n by linarith [(lt_div_iff₀ hn').mp hcut])
    exact hbad n hg (Or.inr ⟨hg.1.2, by omega⟩)
  · have hscale := half_large_even hP (h6.mono fun _ h => even_iff_two_dvd.mpr
      ((by decide : 2 ∣ 6).trans h)) le_rfl (by norm_num) hm (by linarith)
    have hzero := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _
      hscale
    have hdense := half_middle_dense_of_zero hP (by norm_num) hlim hzero hB hloss
    obtain ⟨n, hg, h⟩ := (hG.and hdense).exists
    exact hbad n hg (Or.inl (h (hA n hg) (hs n hg)))

/-- The interval alternative already covers targets divisible by thirty. -/
theorem order_five_control {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (17 / 36)))
    (hu : ∀ n, M n ≤ 17 * n / 36) :
    ∀ᶠ n in atTop, 6 ∣ n → OrderFiveControl (M n) n := by
  filter_upwards [order_five_stable hM hu, half_middle_stable (by norm_num)
    (by norm_num) hM] with n h5 h30
  intro h6
  by_cases hd : 5 ∣ n
  · exact fun A hA ha hs => Or.inl (h30 (by omega) A hA ha hs)
  · exact h5 h6 hd

/-- Both fixed floor cutoffs for all multiples of six. -/
theorem order_five_endpoint :
    ∀ᶠ n in atTop, 6 ∣ n →
      maximumSizeReal (17 / 36) n =
        17 * n / 36 - n / 3 + 1 + triangularInverse (n - 2 * (17 * n / 36)) ∧
      maximumSizeReal (19 / 36) n = n / 6 + 1 := by
  have hf (n : ℕ) (k : ℕ) : ⌊(k : ℝ) / 36 * n⌋₊ = k * n / 36 := by
    rw [div_mul_eq_mul_div]
    exact_mod_cast Nat.floor_div_eq_div (K := ℝ) (k * n) 36
  have hM : Tendsto (fun n : ℕ => ((17 * n / 36 : ℕ) : ℝ) / n) atTop (𝓝 (17 / 36)) := by
    apply Shared.tendsto_div_of_abs_sub_le le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 17 / 36) n
    simpa using (show ⌊(17 : ℝ) / 36 * n⌋₊ = 17 * n / 36 by simpa using hf n 17) ▸ h
  have hN : Tendsto (fun n : ℕ => ((n - 19 * n / 36 - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 (17 / 36)) := by
    have h := Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_reflectedCutoff_sub_le
        (by norm_num : (0 : ℝ) ≤ 19 / 36) (by norm_num)))
    have he (n : ℕ) : ⌊(19 : ℝ) / 36 * n⌋₊ = 19 * n / 36 := by simpa using hf n 19
    simpa only [he, show (1 : ℝ) - 19 / 36 = 17 / 36 by norm_num] using h
  filter_upwards [order_five_control (M := fun n => 17 * n / 36) hM (fun _ => le_rfl),
    order_five_control (M := fun n => n - 19 * n / 36 - 1) hN (fun _ => by omega),
    eventually_ge_atTop 1000] with n hl hu hn
  exact fun h6 => order_five_join_real h6 hn (hl h6) (hu h6)

end Erdos361.Reciprocal
