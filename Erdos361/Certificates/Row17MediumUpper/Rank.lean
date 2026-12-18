module

public import Erdos361.Certificates.Kernel
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Exact mixed-triple rank comparisons for the upper-middle band -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumUpper

/-- The top hits in every possible further quotient if this ceiling test passes. -/
def topTripleTest (e i : ℕ) : Bool :=
  (List.range' 2 (Nat.sub e 1)).all fun d =>
    !Nat.beq (Nat.mod e d) 0 || Nat.beq (Nat.mod 60 d) 0 ||
      Nat.ble d (Nat.sub (Nat.mul 3 (Nat.div (Nat.add (Nat.mul i d) (Nat.sub e 1)) e)) 2)

/-- The independent middle rate, indexed by whether the fourfold index grows. -/
def middleRateQ : Bool → NQ
  | false => NQ.ofFrac 2 7
  | true => NQ.ofFrac 1 4

/-- The uniform upper-middle mixed rate in the two fourfold cases. -/
def mixedRateQ : Bool → NQ
  | false => NQ.ofFrac 19 28
  | true => NQ.ofFrac 9 14

/-- The independent middle rate as a real. -/
noncomputable def middleRate (growing : Bool) : ℝ := (middleRateQ growing).val

/-- The uniform mixed rate as a real. -/
noncomputable def mixedRate (growing : Bool) : ℝ := (mixedRateQ growing).val

/-- A top triple hit loses one quarter of a label fiber after restoration. -/
noncomputable def topDeficit (e i : ℕ) : ℝ := if topTripleTest e i then 1 / (4 * (e : ℝ)) else 0

/-- Verify a rank pair against a proposed mixed rate. -/
def checkRankAt (ρ cap : NQ) (e i j : ℕ) : Bool :=
  let left := (NQ.ofFrac i e).add ((NQ.ofFrac j e).min ρ)
  let δ := cond (topTripleTest e i) (NQ.ofFrac 1 (Nat.mul 4 e)) (NQ.ofNat 0)
  left.le (cap.add δ)

/-- For fixed order and top rank, check all eligible middle ranks. -/
def checkTopRank (e i : ℕ) : Bool :=
  (List.range' 1 (min i (Nat.sub (Nat.succ e) (Nat.mul 2 i)))).all fun j =>
    checkRankAt (middleRateQ false) (mixedRateQ false) e i j &&
      checkRankAt (middleRateQ true) (mixedRateQ true) e i j

/-- Check all live top ranks at a single order. -/
def checkRanks (e : ℕ) : Bool :=
  (List.range' 1 (Nat.div (Nat.sub e 1) 2)).all (checkTopRank e)

/-- The finite enumeration excludes orders already dividing 60. -/
def checkRankBlock (lo count : ℕ) : Bool :=
  (List.range' lo count).all fun e => Nat.beq (Nat.mod 60 e) 0 || checkRanks e

/-- The finite triple test certifies each required projected ceiling inequality. -/
theorem topTripleTest_sound {e i d : ℕ} (he : 0 < e) (h : topTripleTest e i = true)
    (hd : 2 ≤ d) (hdiv : d ∣ e) (hndiv : ¬ d ∣ 60) : d ≤ 3 * ((i * d + e - 1) / e) - 2 := by
  have hd' : d ≤ e := Nat.le_of_dvd he hdiv
  rw [topTripleTest, List.all_eq_true] at h
  have hm : d ∈ List.range' 2 (Nat.sub e 1) := by rw [List.mem_range'_1, Nat.sub_eq]; omega
  have hx := h d hm
  have hmod : Nat.mod 60 d ≠ 0 := fun hc => hndiv (Nat.dvd_iff_mod_eq_zero.mpr hc)
  have hmod' : Nat.mod e d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hb : Nat.beq (Nat.mod 60 d) 0 = false := by
    cases h' : Nat.beq (Nat.mod 60 d) 0
    · rfl
    · exact (hmod (Nat.eq_of_beq_eq_true h')).elim
  simp only [hmod', hb, Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.sub_eq,
    Nat.mul_eq, Nat.add_eq] at hx
  change d ≤ 3 * ((i * d + (e - 1)) / e) - 2 at hx
  have hassoc : i * d + (e - 1) = i * d + e - 1 := by omega
  rwa [hassoc] at hx

private theorem cast_deficit {e i : ℕ} (he : 0 < e) :
    ((cond (topTripleTest e i) (NQ.ofFrac 1 (Nat.mul 4 e)) (NQ.ofNat 0)).val : ℝ) = topDeficit e i := by
  have hp : 0 < Nat.mul 4 e := Nat.mul_pos (by decide) he
  have hrat : ((NQ.ofFrac 1 (Nat.mul 4 e)).val : ℝ) = 1 / (4 * (e : ℝ)) := by
    rw [NQ.val_ofFrac _ hp]
    push_cast [Nat.mul_eq]
    rfl
  cases h : topTripleTest e i
  · simp [topDeficit, h, NQ.val_ofNat]
  · rw [topDeficit, h, Bool.cond_true]
    exact hrat

/-- A checked finite order supplies the full real comparison for any feasible rank pair. -/
theorem checkRankBlock_sound {lo count e i j : ℕ} (hc : checkRankBlock lo count = true)
    (he₀ : lo ≤ e) (he₁ : e < lo + count) (he : 0 < e) (hn : ¬ e ∣ 60)
    (hi₀ : 1 ≤ i) (hi₁ : i ≤ (e - 1) / 2) (hj₀ : 1 ≤ j) (hji : j ≤ i)
    (hrank : 2 * i + j ≤ e + 1) (growing : Bool) :
    (i : ℝ) / e + min ((j : ℝ) / e) (middleRate growing) - topDeficit e i ≤ mixedRate growing := by
  rw [checkRankBlock, List.all_eq_true] at hc
  have hm : e ∈ List.range' lo count := by rw [List.mem_range'_1]; exact ⟨he₀, he₁⟩
  have hm₀ : Nat.mod 60 e ≠ 0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
  have ho := hc e hm
  rw [Bool.or_eq_true] at ho
  rcases ho with hx | ho
  · exact (hm₀ (Nat.eq_of_beq_eq_true hx)).elim
  rw [checkRanks, List.all_eq_true] at ho
  have hmi : i ∈ List.range' 1 (Nat.div (Nat.sub e 1) 2) := by
    rw [List.mem_range'_1]
    change 1 ≤ i ∧ i < 1 + (e - 1) / 2
    exact ⟨hi₀, by omega⟩
  have hi := ho i hmi
  rw [checkTopRank, List.all_eq_true] at hi
  have hmj : j ∈ List.range' 1 (min i (Nat.sub (Nat.succ e) (Nat.mul 2 i))) := by
    rw [List.mem_range'_1, Nat.sub_eq, Nat.mul_eq]
    refine ⟨hj₀, ?_⟩
    have hj : j ≤ min i (e + 1 - 2 * i) := le_min hji (by omega)
    omega
  have hj := Bool.and_eq_true_iff.mp (hi j hmj)
  have hk : checkRankAt (middleRateQ growing) (mixedRateQ growing) e i j = true := by
    cases growing
    · exact hj.1
    · exact hj.2
  rw [checkRankAt, NQ.le_iff, NQ.val_add, NQ.val_add, NQ.val_min, NQ.val_ofFrac _ he,
    NQ.val_ofFrac _ he] at hk
  have hr := (Rat.cast_le (K := ℝ)).mpr hk
  push_cast at hr
  rw [cast_deficit he] at hr
  unfold mixedRate middleRate
  linarith

/-- The comparison when the order is at least 61 needs only the mixed rank inequality. -/
theorem large_mixed_rank {e i j : ℕ} (he : 61 ≤ e) (h : 2 * i + j ≤ e + 1) (growing : Bool) :
    (i : ℝ) / e + min ((j : ℝ) / e) (middleRate growing) - topDeficit e i ≤ mixedRate growing := by
  have he' : (61 : ℝ) ≤ e := by exact_mod_cast he
  have he₀ : (0 : ℝ) < e := by linarith
  have h' : 2 * (i : ℝ) + j ≤ e + 1 := by exact_mod_cast h
  have h₂ := div_le_div_of_nonneg_right h' he₀.le
  rw [add_div, add_div, mul_div_assoc, div_self he₀.ne'] at h₂
  have hinv : (1 : ℝ) / e ≤ 1 / 61 := one_div_le_one_div_of_le (by norm_num) he'
  have hcap : (1 + 1 / 61 + middleRate growing) / 2 ≤ mixedRate growing := by
    cases growing <;> norm_num [middleRate, mixedRate, middleRateQ, mixedRateQ, NQ.ofFrac, NQ.val, NQ.den]
  have hd : 0 ≤ topDeficit e i := by unfold topDeficit; split <;> positivity
  linarith [min_le_left ((j : ℝ) / e) (middleRate growing),
    min_le_right ((j : ℝ) / e) (middleRate growing)]

end Erdos361.Certificates.Row17MediumUpper
