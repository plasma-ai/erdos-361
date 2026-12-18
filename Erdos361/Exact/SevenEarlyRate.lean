module

public import Erdos361.Exact.SevenEarlyData
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rank ratios for the saturated pairs below eight twenty-sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- In the stabilizer quotient of order `l`, use the triple sum
for the first interval. In later intervals use the half support
and `h` copies of the eligible labels. -/
def sevenEarlyRank (e h l : ℕ) : ℕ :=
  if h = 1 then (l + 1) / 3 else 1 + (l - (if l = e then 1 else 3)) / (2 * h)

/-- A quotient label lifts to `e / l` original labels. -/
noncomputable def sevenEarlyRate (e h : ℕ) : ℝ :=
  let L := (Finset.range (e + 1)).filter fun l => l ∣ e ∧ ¬ l ∣ 60
  ((L.sup (fun l => e / l * sevenEarlyRank e h l) : ℕ) : ℝ) / e

theorem sevenEarlyRate_nonneg (e h : ℕ) : 0 ≤ sevenEarlyRate e h :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem seven_early_rank_le_rate {e h l k : ℕ} (he : 0 < e)
    (hd : l ∣ e) (hn : ¬ l ∣ 60) (hk : k * l ≤ sevenEarlyRank e h l * e) :
    (k : ℝ) ≤ (e : ℝ) * sevenEarlyRate e h := by
  have hl : 0 < l := Nat.pos_of_dvd_of_pos hd he
  have hle : k ≤ e / l * sevenEarlyRank e h l := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.mul_comm (e / l), Nat.mul_assoc, Nat.div_mul_cancel hd]
    exact hk
  unfold sevenEarlyRate
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr he).ne']
  apply Nat.cast_le.mpr
  exact Finset.le_sup_of_le
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd he hd)),
      hd, hn⟩) hle

/-- An upper bound can be checked separately on every eligible quotient. -/
theorem seven_early_rate_le {e h : ℕ} {M : ℝ} (he : 11 ≤ e) (hM : 0 ≤ M)
    (hc : ∀ l : ℕ, l ∣ e → ¬ l ∣ 60 →
      ((if h = 1 then (l + 1) / 3 else 1 + (l - (if l = e then 1 else 3)) / (2 * h) : ℕ) : ℝ)
        ≤ M * l) :
    sevenEarlyRate e h ≤ M := by
  let L := (Finset.range (e + 1)).filter fun l => l ∣ e ∧ ¬ l ∣ 60
  have he' : 0 < e := by omega
  unfold sevenEarlyRate
  apply (div_le_iff₀ (Nat.cast_pos.mpr he')).mpr
  rcases L.eq_empty_or_nonempty with hempty | hL
  · simp only [L] at hempty
    rw [hempty, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact mul_nonneg hM (Nat.cast_nonneg _)
  obtain ⟨l, hl, hsup⟩ := Finset.exists_mem_eq_sup L hL (fun l => e / l * sevenEarlyRank e h l)
  obtain ⟨_, hd, hn⟩ := Finset.mem_filter.mp hl
  rw [hsup, Nat.cast_mul]
  have hmul : ((e / l : ℕ) : ℝ) * l = e := by exact_mod_cast Nat.div_mul_cancel hd
  exact (mul_le_mul_of_nonneg_left (hc l hd hn) (Nat.cast_nonneg (e / l))).trans_eq
    (by rw [mul_left_comm, hmul])

/-- For a large ambient order the two-word ratio is at most two sevenths. -/
theorem seven_early_rate_two {e : ℕ} (he : 150 < e) : sevenEarlyRate e 2 ≤ 2 / 7 := by
  apply seven_early_rate_le (by omega) (by norm_num)
  intro l hd hn
  have hl := Nat.pos_of_dvd_of_pos hd (by omega : 0 < e)
  have hl₇ : 7 ≤ l := by
    by_contra! h
    interval_cases l <;> exact hn (by decide)
  have h : 7 * sevenEarlyRank e 2 l ≤ 2 * l := by
    unfold sevenEarlyRank
    split_ifs <;> omega
  have h' : (7 : ℝ) * (sevenEarlyRank e 2 l : ℝ) ≤ 2 * l := by exact_mod_cast h
  unfold sevenEarlyRank at h'
  linarith only [h']

end Erdos361.Reciprocal
