module

public import Erdos361.UpperBound.Candidate
public import Erdos361.UpperBound.Seed
public import Erdos361.UpperBound.PrimeRamp
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite maximum for the three construction families -/

@[expose] public section

namespace Erdos361

private theorem initialGrid_sum (d m : ℕ) (hd : 0 < d) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) / d) = m * ((m : ℝ) + 1) / (2 * d) := by
  have hD : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have hh : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hh, Finset.sum_insert (by simp), ih]
    push_cast
    field_simp
    ring

private theorem clippedGrid_sum {k d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s)
    (hks : ⌊(d : ℝ) * s⌋₊ ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, min s ((j : ℝ) / d)) =
      (let m := (⌊(d : ℝ) * s⌋₊ : ℝ); m * (m+1) / (2*d) + (k-m) * s) := by
  let m := ⌊(d : ℝ) * s⌋₊
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h₁ := Nat.floor_le (mul_nonneg hD.le hs)
  have h₂ := Nat.lt_floor_add_one ((d : ℝ) * s)
  change (∑ j ∈ Finset.Icc 1 k, min s ((j : ℝ) / d)) =
    (m : ℝ) * (m+1) / (2*d) + (k-m) * s
  change m ≤ k at hks
  induction k, hks using Nat.le_induction with
  | base =>
    have small (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : min s ((j : ℝ) / d) = (j : ℝ) / d := by
      have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
      apply min_eq_right
      apply (div_le_iff₀ hD).mpr
      rw [mul_comm s d]
      exact hjm.trans h₁
    rw [Finset.sum_congr rfl small, initialGrid_sum _ _ hd]
    ring
  | succ k hmk ih =>
    have hh : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmk' : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk
    have hb : s ≤ ((k+1 : ℕ) : ℝ) / d := by
      apply (le_div_iff₀ hD).mpr
      rw [mul_comm s d, Nat.cast_add_one]
      exact h₂.le.trans (by simpa [m] using add_le_add_right hmk' 1)
    rw [hh, Finset.sum_insert (by simp), min_eq_left hb, ih]
    push_cast
    ring

/-- Exact correction to the quadratic integral for a clipped uniform grid. -/
theorem clippedGrid_fraction {k d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s)
    (hks : ⌊(d : ℝ) * s⌋₊ ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, min s ((j : ℝ) / d)) =
      (let f := (d : ℝ)*s - ⌊(d : ℝ)*s⌋₊;
       k*s - d*s^2/2 + s/2 - f*(1-f)/(2*d)) := by
  rw [clippedGrid_sum hd hs hks]
  dsimp only
  field_simp
  ring

/-- The error in a reciprocal seed is the difference of the endpoint
corrections of two neighboring uniform grids. -/
theorem reciprocalSeedScore_fraction {k : ℕ} (hk : 0 < k) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    reciprocalSeedScore k s - s^2 / 2 =
      Int.fract ((k+1 : ℕ) * s) * (1 - Int.fract ((k+1 : ℕ) * s)) / (2 * (k+1 : ℕ)) -
      Int.fract (k * s) * (1 - Int.fract (k * s)) / (2 * k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have floor₁ : ⌊(k : ℝ) * s⌋₊ ≤ k := by
    apply Nat.floor_le_of_le
    nlinarith [mul_le_mul_of_nonneg_left hs' (show 0 ≤ (k : ℝ) by positivity)]
  have floor₂ : ⌊((k+1 : ℕ) : ℝ) * s⌋₊ ≤ k := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs' (show 0 ≤ (k : ℝ) + 1 by positivity)]
  unfold reciprocalSeedScore
  rw [reciprocalSeedScore_eq_grid_difference hk, clippedGrid_fraction hk hs floor₁,
    clippedGrid_fraction (Nat.succ_pos k) hs floor₂]
  dsimp only
  simp only [Int.fract, ← natCast_floor_eq_intCast_floor (mul_nonneg (Nat.cast_nonneg _) hs)]
  push_cast
  ring

/-- Every positive seed order has the same quadratic tail, with error below
one eighth of its reciprocal order. -/
theorem reciprocalSeedScore_tail {k : ℕ} (hk : 0 < k) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    reciprocalSeedScore k s ≤ s^2/2 + 1 / (8 * (k + 1 : ℕ)) := by
  let f (d : ℕ) := Int.fract ((d : ℝ) * s)
  have h := reciprocalSeedScore_fraction hk hs hs'
  change reciprocalSeedScore k s - s^2 / 2 =
    f (k+1) * (1-f (k+1))/(2*(k+1 : ℕ)) - f k*(1-f k)/(2*k) at h
  have nonneg : 0 ≤ f k * (1-f k)/(2*k) :=
    div_nonneg (mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le))
      (by positivity)
  have first : f (k+1) * (1-f (k+1))/(2*(k+1 : ℕ)) ≤ 1 / (8*(k+1 : ℕ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hf : f (k+1) * (1-f (k+1)) ≤ 1/4 := by nlinarith [sq_nonneg (f (k+1) - 1/2)]
    nlinarith [mul_le_mul_of_nonneg_right hf (show (0 : ℝ) ≤ (k+1 : ℕ) by positivity)]
  linarith

/-- Dirichlet approximation gives a seed whose score exceeds the limiting
quadratic by a positive amount depending only on the cutoff. -/
theorem exists_winning_reciprocalSeedScore {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    ∃ k ∈ Finset.Icc 1 ⌈64/s⌉₊, s^2 / 2 + s / (64 * ⌈64/s⌉₊) ≤ reciprocalSeedScore k s := by
  let N := ⌈64/s⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNs : 64 ≤ s * N := by
    have h := (div_le_iff₀ hs).mp (Nat.le_ceil (64/s))
    simpa only [N, mul_comm] using h
  obtain ⟨k, hk, hkN, hdir⟩ := Real.exists_nat_abs_mul_sub_round_le s hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let j : ℤ := round ((k : ℝ) * s)
  let e := (k : ℝ) * s - (j : ℝ)
  have he : |e| ≤ s / 64 := hdir.trans (by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [hs, hNs])
  obtain ⟨hel, heu⟩ := abs_le.mp he
  have hje : (k : ℝ) * s = (j : ℝ) + e := by simp [e]
  have hsucc : ((k + 1 : ℕ) : ℝ) * s = (j : ℝ) + (s + e) := by
    push_cast
    linarith
  have hse : s/2 ≤ s + e := by linarith
  have hse' : s + e ≤ 3/4 := by linarith
  have hfract : Int.fract (((k + 1 : ℕ) : ℝ) * s) = s + e := by
    rw [hsucc, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hproduct : s/8 ≤ Int.fract (((k+1 : ℕ) : ℝ)*s) * (1-Int.fract (((k+1 : ℕ) : ℝ)*s)) := by
    rw [hfract]
    have hh := mul_le_mul hse (show 1/4 ≤ 1-(s+e) by linarith) (by norm_num) (by linarith)
    linarith
  have herr : Int.fract ((k : ℝ)*s) * (1-Int.fract ((k : ℝ)*s)) ≤ s/64 := by
    rw [hje, Int.fract_intCast_add]
    rcases le_or_gt 0 e with he₀ | he₀
    · rw [Int.fract_eq_self.mpr ⟨he₀, by linarith⟩]
      nlinarith only [sq_nonneg e, hel, heu]
    · have h := Int.fract_intCast_add (1 : ℤ) e
      simp only [Int.cast_one] at h
      rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at h
      rw [← h]
      nlinarith only [sq_nonneg e, hel, heu]
  have hfirst : s / (32 * k) ≤
      Int.fract ((k+1 : ℕ)*s) * (1 - Int.fract ((k+1 : ℕ)*s)) / (2 * (k+1 : ℕ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_right hproduct (show 0 ≤ 32 * (k : ℝ) by positivity)
    push_cast at hmul ⊢
    linarith only [hmul, mul_le_mul_of_nonneg_right hk1 hs.le]
  have hsecond : Int.fract ((k : ℝ)*s) * (1-Int.fract ((k : ℝ)*s)) / (2*k) ≤ s / (128*k) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right herr (show 0 ≤ 128 * (k : ℝ) by positivity)]
  have hsmall : s / (64 * N) ≤ s / (64*k) := by
    apply div_le_div_of_nonneg_left hs.le (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN) (by norm_num)
  have hgap : s / (64*k) ≤ s / (32*k) - s / (128*k) := by
    field_simp
    linarith only [hs]
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk, hkN⟩, by
    change s^2/2 + s/(64*N) ≤ _
    linarith [reciprocalSeedScore_fraction hk hs.le hs']⟩

/-- Every construction index is dominated by one in the finite candidate. -/
theorem constructionScore_le_lowCutoffCandidate {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (n d : ℕ) : constructionScore s n d ≤ lowCutoffCandidate s n := by
  classical
  let N := ⌈64 / s⌉₊
  obtain ⟨h, hh, hscore⟩ := exists_winning_reciprocalSeedScore hs hs'
  have hl := Finset.mem_Icc.mp hh
  have hN : 0 < N := by
    change 0 < ⌈64/s⌉₊
    exact Nat.ceil_pos.mpr (by positivity)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK : 64 * (N : ℝ) / s ≤ constructionCutoff s := Nat.le_ceil _
  have hNK : N ≤ constructionCutoff s := by
    apply Nat.cast_le.mp <| le_trans _ hK
    apply (le_div_iff₀ hs).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs' hNr.le]
  have inside (i : ℕ) (hi : i ≤ constructionCutoff s) :
      constructionScore s n i ≤ lowCutoffCandidate s n :=
    Finset.le_sup' (f := constructionScore s n) (Finset.mem_range_succ_iff.mpr hi)
  by_cases hd : d ≤ constructionCutoff s
  · exact inside d hd
  have hdR : (constructionCutoff s : ℝ) < d := Nat.cast_lt.mpr (lt_of_not_ge hd)
  have hdscale : 64 * (N : ℝ) < d * s := (div_lt_iff₀ hs).mp (hK.trans_lt hdR)
  have hd' : (0 : ℝ) < d := (Nat.cast_nonneg _).trans_lt hdR
  have hd'' : 0 < d := Nat.cast_pos.mp hd'
  have hdN : 64 * (N : ℝ) < d := by nlinarith [mul_le_mul_of_nonneg_left hs' hd'.le]
  have hsmall : s / (d : ℝ) ≤ s / (64*N) :=
    div_le_div_of_nonneg_left hs.le (by positivity) hdN.le
  have hband : 1 / (8 * (d+1 : ℕ)) ≤ s / (64 * (N : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith
  have seed := (reciprocalSeedScore_tail hd'' hs.le hs').trans
    (add_le_add le_rfl hband)
  have pbound (hp : d.Prime) :
      primeRampScore d s ≤ s^2/2 + s/(64*(N : ℝ)) :=
    (primeRampScore_tail hp.two_le hs.le).trans (add_le_add le_rfl hsmall)
  have small : s / (d : ℝ) ≤ s^2/2 + s/(64*(N : ℝ)) := by nlinarith [sq_nonneg s]
  have score : constructionScore s n d ≤ s^2/2 + s/(64*(N : ℝ)) := by
    unfold constructionScore
    split_ifs with hz hdiv hp
    · omega
    · exact seed
    · exact max_le seed (pbound hp)
    · exact max_le seed small
    · exact seed
  have winner : reciprocalSeedScore h s ≤ constructionScore s n h := by
    unfold constructionScore
    split_ifs with hz <;> first | exact le_rfl | exact le_max_left .. | omega
  exact ((score.trans hscore).trans winner).trans (inside h <| hl.2.trans hNK)

/-- The explicit cutoff computes the unrestricted maximum over all indices. -/
theorem lowCutoffCandidate_isGreatest {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (n : ℕ) :
    IsGreatest (Set.range (constructionScore s n)) (lowCutoffCandidate s n) := by
  constructor
  · obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.range (constructionCutoff s + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (constructionScore s n)
    exact ⟨d, hd.symm⟩
  · rintro _ ⟨d, rfl⟩
    exact constructionScore_le_lowCutoffCandidate hs hs' n d

end Erdos361
