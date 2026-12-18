module

public import Erdos361.Certificates.Row3Rank.Sound
import Erdos361.Certificates.Row3Rank.Knots
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The large indices of the doubled-pair rank bound

For odd `e ≥ 513`, the pair sum is `⌈5e/9⌉`. The rank bounds from repeated letters give
the six steps of `G`, at the thresholds `1/9, 2/17, 3/23, 3/19, 2/9, 5/19`. Summing the widths
of the unpaired ranks is bounded by the step integral, and the paired ranks have average width
at most `c - ℓ₀/2`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Rank

open scoped BigOperators

private def pairSum (e : ℕ) : ℕ := (5 * e + 8) / 9

private theorem mem_divisors_large {e d : ℕ} (he : Odd e) (hd : 1 < d)
    (hde : d ∣ e) (hdM : ¬ d ∣ 15015) : d % 2 = 1 ∧ 9 ≤ d ∧ d ≠ 11 ∧ d ≠ 13 ∧ d ≠ 15 := by
  have hodd := Nat.odd_iff.mp (he.of_dvd_nat hde)
  refine ⟨hodd, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hd' : d = 3 ∨ d = 5 ∨ d = 7 := by omega
    rcases hd' with rfl | rfl | rfl <;> exact hdM (by decide)
  all_goals rintro rfl; exact hdM (by decide)

private theorem div_eq_of_factor {e d m : ℕ} (j : ℕ) (hd : 0 < d) (hm : e = d * m) :
    j * d / e = j / m := by
  rw [hm, Nat.mul_comm d m, Nat.mul_div_mul_right _ _ hd]

private theorem floor_le_of_threshold {p q j d m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hj : p * (d * m) ≤ q * j) : p * d / q ≤ j / m := by
  apply (Nat.le_div_iff_mul_le hm).2
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * (p * d / q * m) = (p * d / q * q) * m := by ring
    _ ≤ (p * d) * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = p * (d * m) := Nat.mul_assoc ..
    _ ≤ q * j := hj

private theorem copies_of_threshold {e j p q k : ℕ} (he : Odd e) (he' : 513 ≤ e)
    (hq : 0 < q) (hj : p * e ≤ q * j) (hmain : (e + 1) / 2 ≤ k * j)
    (hproper : ∀ d : ℕ, d % 2 = 1 → 9 ≤ d → d ≠ 11 → d ≠ 13 → d ≠ 15 →
      (d - 1) / 2 ≤ k * (p * d / q)) :
    ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ k * (j * d / e) := by
  intro d hd hde hdM
  by_cases h : d = e
  · subst d
    rw [ite_eq_left rfl, Nat.mul_div_cancel _ (by omega)]
    exact hmain
  · rw [ite_eq_right h]
    obtain ⟨hodd, hd9, hd11, hd13, hd15⟩ := mem_divisors_large he hd hde hdM
    obtain ⟨m, hm⟩ := hde
    have hmpos : 0 < m := by
      by_contra! hm0
      have : m = 0 := by omega
      simp [this] at hm
      omega
    rw [div_eq_of_factor j (by omega) hm]
    exact (hproper d hodd hd9 hd11 hd13 hd15).trans
      (Nat.mul_le_mul_left k (floor_le_of_threshold hq hmpos (hm ▸ hj)))

private theorem pair_of_q0 {e j j' : ℕ} (he : Odd e) (he' : 513 ≤ e)
    (hjj' : j + j' = pairSum e) : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ j * d / e + j' * d / e := by
  intro d hd hde hdM
  unfold pairSum at hjj'
  by_cases h : d = e
  · subst d
    rw [ite_eq_left rfl]
    simp only [Nat.mul_div_cancel _ (show 0 < e by omega)]
    omega
  · rw [ite_eq_right h]
    obtain ⟨hodd, hd9, _⟩ := mem_divisors_large he hd hde hdM
    obtain ⟨m, hm⟩ := hde
    have hmpos : 0 < m := by
      by_contra! hm0
      have : m = 0 := by omega
      simp [this] at hm
      omega
    have hq : 5 * (d * m) ≤ 9 * (j + j') := by
      rw [← hm]
      omega
    have hfloor := floor_le_of_threshold (by decide : 0 < 9) hmpos hq
    have hsum := Nat.add_div_le_div_add_div_add_one j j' m
    have hheight : (d - 1) / 2 + 1 ≤ 5 * d / 9 := by omega
    rw [div_eq_of_factor j (by omega) hm, div_eq_of_factor j' (by omega) hm]
    omega

private theorem lam_ge_threshold {e ν j p q k : ℕ} {lam : ℕ → ℚ}
    (he : Odd e) (he' : 513 ≤ e) (hrank : RankBound e ν lam) (hj : 1 ≤ j) (hjν : j ≤ ν)
    (hq : 0 < q) (hk : 0 < k) (hmain : p * e ≤ q * j → (e + 1) / 2 ≤ k * j)
    (hproper : ∀ d : ℕ, d % 2 = 1 → 9 ≤ d → d ≠ 11 → d ≠ 13 → d ≠ 15 →
      (d - 1) / 2 ≤ k * (p * d / q))
    (ht : (p : ℚ) / q ≤ j / (e : ℚ)) : (11099 : ℚ) / 20000 / k ≤ lam j := by
  have hepos : (0 : ℚ) < e := by exact_mod_cast (show 0 < e by omega)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq
  have hmul : p * e ≤ q * j := by
    have h := (div_le_div_iff₀ hqpos hepos).mp ht
    rw [mul_comm (j : ℚ)] at h
    exact_mod_cast h
  have hcopy := rank_copies hrank hj hjν
    (copies_of_threshold he he' hq hmul (hmain hmul) hproper)
  exact (div_le_iff₀ (show (0 : ℚ) < k by exact_mod_cast hk)).2
    (by simpa only [mul_comm] using hcopy)

private def stepGain (z t delta : ℚ) : ℚ := if t ≤ z then delta else 0

private def gainSum (z : ℚ) : ℚ :=
  stepGain z (1 / 9) (2307 / 160000) + stepGain z (2 / 17) (11099 / 480000) +
    stepGain z (3 / 23) (11099 / 600000) + stepGain z (3 / 19) (11099 / 400000) +
    stepGain z (2 / 9) (11099 / 240000) + stepGain z (5 / 19) (11099 / 120000)

/-- The rank bounds give all six levels of the step function `G`. -/
private theorem lam_ge_steps {e ν j : ℕ} {lam : ℕ → ℚ}
    (he : Odd e) (he' : 513 ≤ e) (hrank : RankBound e ν lam)
    (hj : 1 ≤ j) (hjν : j ≤ ν) (hlam : 1099 / 20000 ≤ lam j) :
    1099 / 20000 + gainSum (j / (e : ℚ)) ≤ lam j := by
  have h₁ : (1 : ℚ) / 9 ≤ j / (e : ℚ) → (11099 : ℚ) / 20000 / 8 ≤ lam j :=
    lam_ge_threshold (p := 1) (q := 9) (k := 8) he he' hrank hj hjν (by decide) (by decide)
      (by intro h; omega) (by intro d hodd hd _ _ _; omega)
  have h₂ : (2 : ℚ) / 17 ≤ j / (e : ℚ) → (11099 : ℚ) / 20000 / 6 ≤ lam j :=
    lam_ge_threshold (p := 2) (q := 17) (k := 6) he he' hrank hj hjν (by decide) (by decide)
      (by intro h; omega) (by intro d hodd hd _ _ _; omega)
  have h₃ : (3 : ℚ) / 23 ≤ j / (e : ℚ) → (11099 : ℚ) / 20000 / 5 ≤ lam j :=
    lam_ge_threshold (p := 3) (q := 23) (k := 5) he he' hrank hj hjν (by decide) (by decide)
      (by intro h; omega) (by intro d hodd hd _ _ _; omega)
  have h₄ : (3 : ℚ) / 19 ≤ j / (e : ℚ) → (11099 : ℚ) / 20000 / 4 ≤ lam j :=
    lam_ge_threshold (p := 3) (q := 19) (k := 4) he he' hrank hj hjν (by decide) (by decide)
      (by intro h; omega) (by intro d hodd hd _ _ _; omega)
  have h₅ : (2 : ℚ) / 9 ≤ j / (e : ℚ) → (11099 : ℚ) / 20000 / 3 ≤ lam j :=
    lam_ge_threshold (p := 2) (q := 9) (k := 3) he he' hrank hj hjν (by decide) (by decide)
      (by intro h; omega) (by intro d hodd hd _ _ _; omega)
  have h₆ : (5 : ℚ) / 19 ≤ j / (e : ℚ) → (11099 : ℚ) / 20000 / 2 ≤ lam j :=
    lam_ge_threshold (p := 5) (q := 19) (k := 2) he he' hrank hj hjν (by decide) (by decide)
      (by intro h; omega) (by intro d hodd hd _ _ _; omega)
  simp only [gainSum, stepGain]
  split_ifs <;>
    first
    | linarith
    | linarith [h₆ (by assumption)]
    | linarith [h₅ (by assumption)]
    | linarith [h₄ (by assumption)]
    | linarith [h₃ (by assumption)]
    | linarith [h₂ (by assumption)]
    | linarith [h₁ (by assumption)]

private theorem gain_controls_hinge (z t h delta : ℚ) (hh : 0 ≤ h) (hdelta : 0 ≤ delta) :
    delta * max 0 (z + h - t) ≤ delta * max 0 (z - t) + h * stepGain (z + h) t delta := by
  by_cases ht : t ≤ z + h
  · rw [stepGain, ite_eq_left ht, mul_comm h delta, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hdelta
    exact max_le (add_nonneg (le_max_left _ _) hh) (by linarith [le_max_right (0 : ℚ) (z - t)])
  · rw [stepGain, ite_eq_right ht, max_eq_left (by linarith), max_eq_left (by linarith)]
    simp

private theorem hingeSum_succ_le (z h : ℚ) (hh : 0 ≤ h) :
    hingeSum (z + h) ≤ hingeSum z + h * gainSum (z + h) := by
  rw [hingeSum_eq, hingeSum_eq, gainSum]
  linarith only [gain_controls_hinge z (1 / 9) h (2307 / 160000) hh (by norm_num),
    gain_controls_hinge z (2 / 17) h (11099 / 480000) hh (by norm_num),
    gain_controls_hinge z (3 / 23) h (11099 / 600000) hh (by norm_num),
    gain_controls_hinge z (3 / 19) h (11099 / 400000) hh (by norm_num),
    gain_controls_hinge z (2 / 9) h (11099 / 240000) hh (by norm_num),
    gain_controls_hinge z (5 / 19) h (11099 / 120000) hh (by norm_num)]

/-- Each interval of length `1/e` below a rank contributes at least its width at the rank. -/
private theorem sum_unpaired {e m : ℕ} (lam : ℕ → ℚ) (he : (0 : ℚ) < e)
    (hG : ∀ j : ℕ, 1 ≤ j → j ≤ m → 1099 / 20000 + gainSum (j / (e : ℚ)) ≤ lam j) :
    (∑ j ∈ Finset.Icc 1 m, (67 / 220 - lam j)) / (e : ℚ) ≤
      (m / (e : ℚ)) * (67 / 220 - 1099 / 20000) - hingeSum (m / (e : ℚ)) := by
  induction m with
  | zero => norm_num [hingeSum_eq, Finset.Icc_eq_empty_of_lt]
  | succ m ih =>
    have hm := ih fun j hj hjm => hG j hj (by omega)
    have hj := hG (m + 1) (by omega) le_rfl
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnext : ((↑(m + 1) : ℚ) / (e : ℚ)) = (m : ℚ) / e + 1 / e := by
      push_cast
      exact add_div _ _ _
    have hone : (0 : ℚ) ≤ 1 / e := by positivity
    have hstep := hingeSum_succ_le ((m : ℚ) / e) (1 / e) hone
    rw [← hnext] at hstep
    have hw : (67 / 220 - lam (m + 1)) / (e : ℚ) ≤
        (1 / e) * (67 / 220 - 1099 / 20000 - gainSum ((m + 1 : ℕ) / (e : ℚ))) := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left (by linarith only [hj]) (by positivity)
    rw [hIcc, Finset.sum_insert (by simp), add_div]
    linarith only [hm, hstep, hw, hnext]

/-- **The rank bound, large indices.** For odd `e ≥ 513`, the rank bound gives the uniform
step-integral estimate. -/
theorem bound_large {e ν : ℕ} {lam : ℕ → ℚ} (he : Odd e) (he' : 513 ≤ e)
    (hν : 2 * ν + 1 ≤ e) (hlam : ∀ j, 1 ≤ j → j ≤ ν → 1099 / 20000 ≤ lam j)
    (hrank : RankBound e ν lam) :
    (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / (e : ℚ) ≤
      244387403 / 4514400000 := by
  have hepos : (0 : ℚ) < e := by exact_mod_cast (show 0 < e by omega)
  let q := pairSum e
  have hqν : ν < q := by unfold q pairSum; omega
  let m := min ν (q - ν - 1)
  have hmν : m ≤ ν := min_le_left ..
  have hpair (j j' : ℕ) (hj : 1 ≤ j) (hjν : j ≤ ν) (hj' : 1 ≤ j') (hj'ν : j' ≤ ν)
      (hjj' : j + j' = q) : (11099 : ℚ) / 20000 ≤ lam j + lam j' :=
    rank_pair hrank hj hjν hj' hj'ν (pair_of_q0 he he' hjj')
  obtain ⟨hmq, hs⟩ := sum_split lam hqν hpair
  change 2 * m + 1 ≤ q at hmq
  change _ ≤ (∑ j ∈ Finset.Icc 1 m, (67 / 220 - lam j)) +
    (↑(q - 1 - 2 * m) : ℚ) * (67 / 220 - 11099 / 40000) at hs
  have hq : 9 * (q - 1) ≤ 5 * e := by unfold q pairSum; omega
  let z : ℚ := m / (e : ℚ)
  have hz₀ : 0 ≤ z := by unfold z; positivity
  have hz : z ≤ 5 / 18 := by
    unfold z
    rw [div_le_div_iff₀ hepos (by norm_num : (0 : ℚ) < 18)]
    exact_mod_cast (show m * 18 ≤ 5 * e by omega)
  have hn : (↑(q - 1 - 2 * m) : ℚ) / e ≤ 5 / 9 - 2 * z := by
    have hnat : 9 * (q - 1 - 2 * m) + 18 * m ≤ 5 * e := by omega
    have hrat : (9 : ℚ) * ↑(q - 1 - 2 * m) + 18 * (m : ℚ) ≤ 5 * (e : ℚ) := by
      exact_mod_cast hnat
    rw [div_le_iff₀ hepos]
    calc
      _ ≤ 5 / 9 * (e : ℚ) - 2 * m := by linarith only [hrat]
      _ = _ := by unfold z; field_simp
  have hp := mul_le_mul_of_nonneg_right hn (by norm_num : (0 : ℚ) ≤ 67 / 220 - 11099 / 40000)
  have h₀ : (67 / 220 - 1099 / 20000) / (e : ℚ) ≤ (67 / 220 - 1099 / 20000) / 513 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast he')
  have hu : (∑ j ∈ Finset.Icc 1 m, (67 / 220 - lam j)) / (e : ℚ) ≤
      z * (67 / 220 - 1099 / 20000) - hingeSum z :=
    sum_unpaired lam hepos fun j hj hjm =>
      lam_ge_steps he he' hrank hj (hjm.trans hmν) (hlam j hj (hjm.trans hmν))
  calc
    _ ≤ (67 / 220 - 1099 / 20000 + (∑ j ∈ Finset.Icc 1 m, (67 / 220 - lam j)) +
        (↑(q - 1 - 2 * m) : ℚ) * (67 / 220 - 11099 / 40000)) / (e : ℚ) :=
      div_le_div_of_nonneg_right (by linarith only [hs]) hepos.le
    _ ≤ rankBound z := by
      rw [add_div, add_div, mul_div_right_comm, rankBound]
      linarith only [h₀, hu, hp]
    _ ≤ _ := knotsOK_sound knots_ok hz₀ hz

end Erdos361.Certificates.Row3Rank
