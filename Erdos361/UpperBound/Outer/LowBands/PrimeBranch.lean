module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Reciprocal.Normalization
import Erdos361.UpperBound.LevInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The prime branch

On the band `1/(k+1) ≤ s ≤ 1/k`, let every positive integer below `q` divide `n ∉ S`. Then the
members of `S` through `s n` number at most `n max(s/q, U)` plus two, where
`U = (2s - 1/(k+1))/(k+2)`. Otherwise the gcd `d` of the members is below `q`, so it divides
`n`, and the normalized members have Lev parameter `κ ≤ k + 1`, since the count exceeds
`s n/(k+2)`. Lev's lower endpoint `γ` satisfies `d γ ≤ n`: for `κ ≤ k` because `γ ≤ κ L` and
`k s ≤ 1`, and for `κ = k + 1` because the count exceeds `n U`. A long word then sums to `n`.

At band nine with `2520 ∣ n` and `q = 11`, the bound is the first two terms of the ramp of 11.
A bound on the counts that holds eventually bounds the profile
(`profile_le_of_eventually_card_le`). -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- **Prime branch.** If every positive integer below `q` divides `n ∉ S`, then on the band
`1/(k+1) ≤ s ≤ 1/k` the members of `S` through `s n` number at most
`n max(s/q, (2s - 1/(k+1))/(k+2)) + 2`. -/
theorem semigroupPrefixCard_le_primeBranch {k n q : ℕ} {s : ℝ} (hk : 1 ≤ k)
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) (hq : 0 < q)
    (hdvd : ∀ d : ℕ, 0 < d → d < q → d ∣ n) {S : AddSubmonoid ℕ} (hn : n ∉ S) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤
      n * max (s / q) ((2 * s - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2)) + 2 := by
  classical
  set E := ⌊s * n⌋₊
  set A := (Finset.Icc 1 E).filter (· ∈ S)
  set U := (2 * s - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2)
  set V := max (s / q) U
  change (A.card : ℝ) ≤ n * V + 2
  by_contra! hbig
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  -- The ramp coefficient is at least `s / (k + 2)`, since `s ≥ 1/(k+1)`.
  have hU : s / ((k : ℝ) + 2) ≤ U := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hV0 : 0 ≤ V := (div_nonneg hs0.le hqR.le).trans (le_max_left _ _)
  have hnV : (n : ℝ) * (s / q) ≤ n * V := mul_le_mul_of_nonneg_left (le_max_left _ _) hnR
  have hnU : (n : ℝ) * U ≤ n * V := mul_le_mul_of_nonneg_left (le_max_right _ _) hnR
  have hN2 : 2 ≤ A.card := by
    have : (2 : ℝ) < A.card := by linarith [mul_nonneg hnR hV0]
    exact_mod_cast this.le
  obtain ⟨d, L, B, hd, hdcount, hLcount, hLE, hzero, htop, hbounded, hgcd, hBcard, hscale⟩ :=
    Reciprocal.exists_gcd_normalization (Finset.filter_subset (· ∈ S) (Finset.Icc 1 E)) hN2
  -- The gcd is below `q`, else the members are at most `s n / q`.
  have hdq : d < q := by
    by_contra! hqd
    have hNd : A.card * q ≤ E :=
      (Nat.mul_le_mul_left _ hqd).trans ((Nat.le_div_iff_mul_le hd).mp hdcount)
    have : (A.card : ℝ) * q ≤ s * n := (by exact_mod_cast hNd : (A.card : ℝ) * q ≤ E).trans hER
    have : (A.card : ℝ) ≤ n * (s / q) := by
      rw [mul_div_assoc', le_div_iff₀ hqR]
      linarith
    linarith
  have hdn : d ∣ n := hdvd d hd hdq
  have hBA : B.card = A.card + 1 := hBcard
  set m := B.card - 2 with hm
  have hmN : m = A.card - 1 := by omega
  have hB3 : 3 ≤ B.card := by omega
  have hL1 : 1 ≤ L := by
    have := (Finset.card_le_card hbounded).trans_eq (Nat.card_Icc 0 L)
    omega
  have hdL : (d : ℝ) * L ≤ s * n := (by exact_mod_cast hLE : (d : ℝ) * L ≤ E).trans hER
  have hLR : (L : ℝ) ≤ s * n :=
    (le_mul_of_one_le_left (Nat.cast_nonneg L) (by exact_mod_cast hd)).trans hdL
  have hmR : (n : ℝ) * V + 1 < m := by
    rw [hmN, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  -- Lev's parameter is at most `k + 1`.
  set κ := (L - 1) / m with hκ
  have hm0 : 0 < m := by omega
  have hκk : κ ≤ k + 1 := by
    have hlt : L - 1 < (k + 2) * m := by
      have : ((L - 1 : ℕ) : ℝ) < ((k + 2) * m : ℕ) := by
        push_cast
        have hsU : s * n ≤ ((k : ℝ) + 2) * (n * V) := by
          have h₁ : s / ((k : ℝ) + 2) ≤ V := hU.trans (le_max_right _ _)
          rw [div_le_iff₀ (by positivity)] at h₁
          linarith [mul_le_mul_of_nonneg_right h₁ hnR]
        have hL' : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
        linarith [mul_lt_mul_of_pos_left hmR (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
      exact_mod_cast this
    have := (Nat.div_lt_iff_lt_mul hm0).mpr hlt
    omega
  have hLκ : L - 1 < (κ + 1) * m := by
    have := Nat.lt_mul_div_succ (L - 1) hm0
    rwa [mul_comm] at this
  -- Lev's lower endpoint `γ` times the gcd is at most `n`.
  set γ := κ * (2 * L - 2 - (κ + 1) * m) with hγ
  have hkE : k * E ≤ n := by
    have : (k : ℝ) * E ≤ n := by
      linarith [mul_le_mul_of_nonneg_left hER (show (0 : ℝ) ≤ k by positivity),
        mul_le_mul_of_nonneg_right hks hnR]
    exact_mod_cast this
  have hdγ : d * γ ≤ n := by
    rcases Nat.lt_or_ge κ (k + 1) with hκ' | hκ'
    · generalize hX : (κ + 1) * m = X at hLκ hγ
      have hγL : γ ≤ k * L := by
        rw [hγ]
        exact (Nat.mul_le_mul_right _ (show κ ≤ k by omega)).trans
          (Nat.mul_le_mul_left _ (by omega))
      calc d * γ ≤ d * (k * L) := Nat.mul_le_mul_left _ hγL
        _ = k * (d * L) := by ring
        _ ≤ k * E := Nat.mul_le_mul_left _ hLE
        _ ≤ n := hkE
    · have hκeq : κ = k + 1 := le_antisymm hκk hκ'
      have hX : d * (2 * L - 2 - (k + 2) * m) ≤ 2 * E - (k + 2) * m := by
        rcases Nat.lt_or_ge (2 * L - 2) ((k + 2) * m) with h | h
        · rw [Nat.sub_eq_zero_of_le h.le, Nat.mul_zero]
          exact Nat.zero_le _
        have hQ : (k + 2) * m ≤ d * ((k + 2) * m) := Nat.le_mul_of_pos_left _ hd
        have hsum : d * (2 * L - 2 - (k + 2) * m) + d * ((k + 2) * m) ≤ 2 * E := by
          rw [← Nat.mul_add]
          calc d * (2 * L - 2 - (k + 2) * m + (k + 2) * m) ≤ d * (2 * L) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (d * L) := by ring
            _ ≤ 2 * E := by omega
        omega
      have hbound : (k + 1) * (2 * E - (k + 2) * m) ≤ n := by
        rcases Nat.lt_or_ge (2 * E) ((k + 2) * m) with h | h
        · rw [Nat.sub_eq_zero_of_le h.le, Nat.mul_zero]
          exact Nat.zero_le n
        · have hcast : (((k + 1) * (2 * E - (k + 2) * m) : ℕ) : ℝ) ≤ n := by
            rw [Nat.cast_mul, Nat.cast_sub h]
            push_cast
            have hjoin : ((k : ℝ) + 1) * (2 * s - ((k : ℝ) + 2) * U) = 1 := by
              simp only [U]
              field_simp
              ring
            have hUm : ((k : ℝ) + 2) * (n * U) ≤ ((k : ℝ) + 2) * m :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h₁ : ((k : ℝ) + 1) * (2 * E - ((k : ℝ) + 2) * m) ≤
                ((k : ℝ) + 1) * (2 * (s * n) - ((k : ℝ) + 2) * (n * U)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h₂ : ((k : ℝ) + 1) * (2 * (s * n) - ((k : ℝ) + 2) * (n * U)) =
                n * (((k : ℝ) + 1) * (2 * s - ((k : ℝ) + 2) * U)) := by ring
            rw [hjoin, mul_one] at h₂
            linarith
          exact_mod_cast hcast
      calc d * γ = (k + 1) * (d * (2 * L - 2 - (k + 2) * m)) := by
            rw [hγ, hκeq, show k + 1 + 1 = k + 2 from rfl]
            ring
        _ ≤ (k + 1) * (2 * E - (k + 2) * m) := Nat.mul_le_mul_left _ hX
        _ ≤ n := hbound
  -- A long word of normalized members sums to `n / d`.
  have hγt : γ ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hdγ)
  have hrep := lev_thm2 hzero htop hbounded hgcd hB3 hκ (h := 2 * κ + n / d + γ) (t := n / d)
    (by omega) hγt ((show n / d + γ ≤ 2 * κ + n / d + γ by omega).trans
      (Nat.le_mul_of_pos_right _ hL1))
  obtain ⟨xs, -, hmem, hsum⟩ := Reciprocal.exists_list_of_repeated_sum hrep hscale
  rw [Nat.mul_div_cancel' hdn] at hsum
  exact hn (hsum ▸ S.list_sum_mem fun y hy => (Finset.mem_filter.mp (hmem y hy)).2)

/-- **Eventual counts bound the profile.** If along the filter the members of `S n` through
`s n` number at most `n V + C`, the profile at `s` is at most `V`. -/
theorem profile_le_of_eventually_card_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) {s V C : ℝ}
    (h : ∀ᶠ n : ℕ in l, (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) ≤ n * V + C) : P s ≤ V := by
  have hC : Tendsto (fun n : ℕ => V + C / n) l (𝓝 V) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat C).mono_left hP.le_atTop)
  refine le_of_tendsto_of_tendsto (hP.tendsto s) hC ?_
  filter_upwards [h, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  unfold prefixDensity
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

end Erdos361
