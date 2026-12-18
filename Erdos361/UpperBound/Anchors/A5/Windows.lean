module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0Ranges.Quotients
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Anchor A5: two windows of length `a`

For a cutoff `σ` with `2a ≤ σ ≤ 14a/5` and `4(σ - a) ≤ 1 + a`, the short prefix through `σ - a`
has mass at most `a/4`: four copies of it make a word within budget, and a surplus over `a`
would confine the prefix to at most `(e + 2)/4` labels modulo an order `e ≥ 8`, in a physical
interval of width `σ - 2a ≤ 4a/5`. With the repeated-slot triple `(σ - a, σ, σ)` this bounds the
whole prefix through `σ`, which closes `9/56 ≤ a ≤ 17/100`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The short window.** On multiples of 420, if `2a ≤ σ`, `5σ ≤ 14a` and
`4(σ - a) ≤ 1 + a`, then `P(σ - a) ≤ a/4`. -/
theorem shortWindow_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {σ : ℝ} (h2a : 2 * a ≤ σ) (hσ : 5 * σ ≤ 14 * a) (hbudget : 4 * (σ - a) ≤ 1 + a) :
    P (σ - a) ≤ a / 4 := by
  classical
  by_contra! hgt
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (σ - a - a) (by linarith)
  -- The four slots share the cutoff `σ - a`, capped by the budget of the word.
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℕ,
      T = fun n : ℕ => min ⌊(σ - a) * n⌋₊ ((n + leastPositive (S n) - 1) / 4) := ⟨_, rfl⟩
  have hTq (n : ℕ) : T n ≤ (n + leastPositive (S n) - 1) / 4 := by
    simp only [hTdef]
    exact min_le_right _ _
  have hTlim : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (σ - a)) := by
    have hfloor : Tendsto (fun n : ℕ => (⌊(σ - a) * n⌋₊ : ℝ) / n) U (𝓝 (σ - a)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hsum : Tendsto (fun n : ℕ => ((n : ℝ) + leastPositive (S n)) / 4 / n) U
        (𝓝 ((1 + a) / 4)) := by
      have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
        tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
      refine ((hone.add hP.scale).div_const 4).congr fun n => ?_
      ring
    -- The quotient by `4` is within `1` of `(n + x_n)/4`.
    have hgap : Tendsto (fun n : ℕ => ((((n + leastPositive (S n) - 1) / 4 : ℕ) : ℝ) -
        ((n : ℝ) + leastPositive (S n)) / 4) / n) U (𝓝 0) := by
      refine tendsto_div_of_abs_sub_le (K := 1) hl (Eventually.of_forall fun n => ?_)
      have h₁ : (n + leastPositive (S n) - 1) / 4 * 4 ≤ n + leastPositive (S n) := by omega
      have h₂ : n + leastPositive (S n) ≤ (n + leastPositive (S n) - 1) / 4 * 4 + 4 := by omega
      generalize (n + leastPositive (S n) - 1) / 4 = q at h₁ h₂ ⊢
      have h₁' : (q : ℝ) * 4 ≤ n + leastPositive (S n) := by exact_mod_cast h₁
      have h₂' : (n : ℝ) + leastPositive (S n) ≤ q * 4 + 4 := by exact_mod_cast h₂
      rw [zero_mul, sub_zero, abs_le]
      constructor <;> linarith
    have hquarter := hgap.add hsum
    rw [zero_add] at hquarter
    have hquarter' : Tendsto (fun n : ℕ => (((n + leastPositive (S n) - 1) / 4 : ℕ) : ℝ) / n) U
        (𝓝 ((1 + a) / 4)) := hquarter.congr fun n => by ring
    have hmin := hfloor.min hquarter'
    rw [min_eq_left (by linarith)] at hmin
    refine hmin.congr fun n => ?_
    simp only [hTdef, Nat.cast_min, min_div_div_right (Nat.cast_nonneg (α := ℝ) n)]
  have hbud : ∀ᶠ n in U, ∑ _i : Fin 4, T n + 1 ≤ n + leastPositive (S n) := by
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have := hTq n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- The surplus word with four equal slots.
  obtain ⟨e, b, A, he, -, hev, hA0, -, -, hcard, -, -⟩ := surplusWord hP h420 hx (h := 4)
    (t := fun _ => σ - a) (T := fun _ => T) (by norm_num) (fun _ => hTlim) hbud
    (fun _ _ _ => Eventually.of_forall fun _ => le_rfl)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, windowMass,
      hzero]; push_cast; linarith)
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hAeq (i : Fin 4) : A i = A 0 := (hn₀.2.2 i).symm.trans (hn₀.2.2 0)
  have hcard4 : 4 * (A 0).card + 2 ≤ e + 4 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [hAeq i], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hcard
    exact hcard
  -- The prefix through `T n` lies in `[x_n, T n]` with labels in `A 0`.
  have hcount : ∀ᶠ n in U, (semigroupPrefixCard (S n) (T n) : ℝ) / n ≤
      (A 0).card * (((T n : ℝ) - min (leastPositive (S n) : ℝ) (T n)) / n / e + 1 / n) := by
    filter_upwards [hev, hl (eventually_gt_atTop 0)] with n hn hpos
    have hX : prefixMembers (S n) (T n) ⊆
        Finset.Icc (min (leastPositive (S n)) (T n)) (T n) := by
      intro z hz
      obtain ⟨⟨hz1, hzT⟩, hzS⟩ := mem_prefixMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨(min_le_left _ _).trans (Nat.sInf_le ⟨hz1, hzS⟩), hzT⟩
    have hlab : ∀ z ∈ prefixMembers (S n) (T n), (z : ZMod e) ∈ A 0 := by
      intro z hz
      obtain ⟨⟨-, hzT⟩, hzS⟩ := mem_prefixMembers.mp hz
      rw [← hn.2.2 0]
      exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hzS hzT, ZMod.cast_natCast hn.1 z⟩
    have h := Row0Ranges.card_le_card_labels_mul hX hlab (hA0 0)
    rw [card_prefixMembers] at h
    have hdiv : (((T n - min (leastPositive (S n)) (T n)) / e : ℕ) : ℝ) ≤
        ((T n : ℝ) - min (leastPositive (S n) : ℝ) (T n)) / e := by
      refine Nat.cast_div_le.trans_eq ?_
      rw [Nat.cast_sub (min_le_right _ _), Nat.cast_min]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have h' : (semigroupPrefixCard (S n) (T n) : ℝ) ≤
        (A 0).card * (((T n : ℝ) - min (leastPositive (S n) : ℝ) (T n)) / e + 1) := by
      calc (semigroupPrefixCard (S n) (T n) : ℝ)
          ≤ (A 0).card * ((((T n - min (leastPositive (S n)) (T n)) / e : ℕ) : ℝ) + 1) := by
            exact_mod_cast h
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ hn']
    calc (semigroupPrefixCard (S n) (T n) : ℝ) ≤ _ := h'
      _ = _ := by field_simp
  -- The limits give `e P(σ - a) ≤ |A| (σ - 2a)`.
  have hlhs := profileAlongCutoffs U S P hP.toIsProfile T (σ - a) hTlim
  have hrhs : Tendsto (fun n => ((A 0).card : ℝ) *
      (((T n : ℝ) - min (leastPositive (S n) : ℝ) (T n)) / n / e + 1 / n)) U
      (𝓝 ((A 0).card * ((σ - a - min a (σ - a)) / e + 0))) := by
    refine tendsto_const_nhds.mul (Tendsto.add (Tendsto.div_const ?_ _)
      ((tendsto_one_div_atTop_nhds_zero_nat).mono_left hl))
    refine (hTlim.sub (hP.scale.min hTlim)).congr fun n => ?_
    rw [min_div_div_right (Nat.cast_nonneg n), sub_div]
  have hle := le_of_tendsto_of_tendsto hlhs hrhs hcount
  rw [min_eq_left (by linarith), add_zero] at hle
  -- Counting: `|A| ≤ (e + 2)/4` and `e ≥ 8` force `P(σ - a) ≤ a/4`.
  have he' : (8 : ℝ) ≤ e := by exact_mod_cast he
  have hcard' : 4 * ((A 0).card : ℝ) ≤ e + 2 := by
    have : (4 * (A 0).card + 2 : ℝ) ≤ e + 4 := by exact_mod_cast hcard4
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hcard' (show 0 ≤ σ - a - a by linarith),
    mul_le_mul_of_nonneg_left (show σ - a - a ≤ 4 * a / 5 by linarith)
      (show (0 : ℝ) ≤ e + 2 by linarith),
    mul_lt_mul_of_pos_right hgt (show (0 : ℝ) < e by linarith),
    mul_le_mul_of_nonneg_left he' ha.le]

/-- **The repeated-slot triple** `(σ - a, σ, σ)` at period `x_n`:
`2 P(σ) - P(σ - a) ≤ a + (5σ - 1 - 7a)₊/16` for `2a ≤ σ ≤ 3a` and `3σ ≤ 1 + 2a`. -/
theorem repeated_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {σ : ℝ} (h2a : 2 * a ≤ σ) (h3a : σ ≤ 3 * a) (hbudget : 3 * σ ≤ 1 + 2 * a) :
    2 * P σ - P (σ - a) ≤ a + max 0 (5 * σ - 1 - 7 * a) / 16 := by
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (σ - a - a) (by linarith)
  have hmin : min a (σ - a - a) = σ - a - a := min_eq_right (by linarith)
  have h := repeatedSlotTriple U S P a _ a (σ - a) σ 1 hP h420 (leastPositive_actualPeriod hP ha)
    (Or.inl rfl) (by linarith) (by linarith) (by linarith) (by push_cast; linarith)
    (by norm_num)
  simp only [windowMass, hzero, hmin, Nat.cast_one] at h
  rcases le_total 0 (5 * σ - 1 - 7 * a) with hY | hY
  · rw [max_eq_right hY]
    rw [max_eq_right] at h <;> linarith
  · rw [max_eq_left hY]
    rw [max_eq_left] at h <;> linarith

/-- **Two windows.** With `ξ = (5σ - 1 - 7a)₊/16`, `P(σ) ≤ 5a/8 + ξ/2` and
`2 P(σ) - a - ξ ≤ P(σ - a)`. -/
theorem twoWindows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {σ : ℝ} (h2a : 2 * a ≤ σ) (hσ : 5 * σ ≤ 14 * a) (hshort : 4 * (σ - a) ≤ 1 + a)
    (hbudget : 3 * σ ≤ 1 + 2 * a) :
    P σ ≤ 5 * a / 8 + max 0 (5 * σ - 1 - 7 * a) / 32 ∧
      2 * P σ - a - max 0 (5 * σ - 1 - 7 * a) / 16 ≤ P (σ - a) := by
  have hshort := shortWindow_le hP h420 ha h2a hσ hshort
  have hrep := repeated_le hP h420 ha h2a (by linarith) hbudget
  constructor <;> linarith

/-- **The direct two-window bound.** On `9/56 ≤ a ≤ 17/100`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_of_twoWindows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 9 / 56 ≤ a) (ha₂ : a ≤ 17 / 100) : P (37 / 84) ≤ 3 / 28 := by
  have h := (twoWindows hP h420 (by linarith) (σ := 37 / 84) (by linarith) (by linarith)
    (by linarith) (by linarith)).1
  rw [max_eq_right (by linarith)] at h
  linarith

end Erdos361.A5
