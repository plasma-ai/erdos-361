module

public import Erdos361.Certificates.Row17MediumLower.Data
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Soundness of the lower Row 17 medium-scale checks -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumLower

private theorem corner_sound {q r a s : NQ} (h : cornerOK q r a s = true)
    (hs : (1 / 2 : ℝ) ≤ 3 * s.val) :
    (q.val : ℝ) * a.val + (r.val : ℝ) * max 0 ((s.val : ℝ) - 3 * a.val) ≤
      (3 * (s.val : ℝ) - 1 / 2) / 7 := by
  rw [cornerOK, NQ.le_iff] at h
  simp only [ramp, NQ.val_add, NQ.val_mul, NQ.val_tsub, NQ.val_divNat, NQ.val_ofNat,
    NQ.val_ofFrac _ (by decide : 0 < 2)] at h
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    Rat.cast_div, Rat.cast_natCast, Nat.cast_ofNat] at hR
  norm_num at hR
  rw [max_eq_left (sub_nonneg.mpr hs), max_comm ((s.val : ℝ) - 3 * a.val) 0] at hR
  exact hR

private theorem affine_le {k c l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hL : k * l + c ≤ 0) (hU : k * u + c ≤ 0) : k * x + c ≤ 0 := by
  rcases le_total 0 k with hk | hk
  · linarith only [hU, mul_le_mul_of_nonneg_left hu hk]
  · linarith only [hL, mul_le_mul_of_nonpos_left hl hk]

private theorem affine_rectangle_le {q r c a s al ah sl sh : ℝ}
    (ha₀ : al ≤ a) (ha₁ : a ≤ ah) (hs₀ : sl ≤ s) (hs₁ : s ≤ sh)
    (hll : q * al + r * sl + c ≤ 0) (hlh : q * al + r * sh + c ≤ 0)
    (hhl : q * ah + r * sl + c ≤ 0) (hhh : q * ah + r * sh + c ≤ 0) :
    q * a + r * s + c ≤ 0 := by
  have hl : r * s + (q * al + c) ≤ 0 :=
    affine_le hs₀ hs₁ (by linarith only [hll]) (by linarith only [hlh])
  have hh : r * s + (q * ah + c) ≤ 0 :=
    affine_le hs₀ hs₁ (by linarith only [hhl]) (by linarith only [hhh])
  have h : q * a + (r * s + c) ≤ 0 :=
    affine_le ha₀ ha₁ (by linarith only [hl]) (by linarith only [hh])
  linarith only [h]

/-- Every point of the closed cutoff and minimum rectangle passes its checked corner cap. -/
theorem rectangle_sound {q r : NQ} {a s : ℝ} (h : rectangleOK q r = true)
    (ha₀ : 1 / 9 ≤ a) (ha₁ : a ≤ 1 / 8) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) :
    (q.val : ℝ) * a + (r.val : ℝ) * max 0 (s - 3 * a) ≤ (3 * s - 1 / 2) / 7 := by
  obtain ⟨habc, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp habc
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
  have hA := corner_sound ha (by norm_num [NQ.val_ofFrac])
  have hB := corner_sound hb (by norm_num [NQ.val_ofFrac])
  have hC := corner_sound hc (by norm_num [NQ.val_ofFrac])
  have hD := corner_sound hd (by norm_num [NQ.val_ofFrac])
  simp only [NQ.val_ofFrac _ (by decide : 0 < 9), NQ.val_ofFrac _ (by decide : 0 < 8),
    NQ.val_ofFrac _ (by decide : 0 < 36), Rat.cast_div, Nat.cast_one,
    Nat.cast_ofNat] at hA hB hC hD
  have hr : (0 : ℝ) ≤ r.val := Rat.cast_nonneg.mpr r.val_nonneg
  have hsplit (x : ℝ) : (r.val : ℝ) * max 0 x = max 0 ((r.val : ℝ) * x) := by
    by_cases h : 0 ≤ x
    · rw [max_eq_right h, max_eq_right (mul_nonneg hr h)]
    · rw [max_eq_left (le_of_not_ge h), mul_zero,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge h))]
  simp only [hsplit, add_max, add_zero, max_le_iff] at hA hB hC hD ⊢
  constructor
  · have h := affine_rectangle_le (q := q.val) (r := -(3 / 7)) (c := 1 / 14) ha₀ ha₁ hs₀ hs₁
      (by linarith only [hA.1]) (by linarith only [hB.1])
      (by linarith only [hC.1]) (by linarith only [hD.1])
    linarith only [h]
  · have h := affine_rectangle_le (q := (q.val : ℝ) - 3 * r.val) (r := (r.val : ℝ) - 3 / 7)
      (c := 1 / 14) ha₀ ha₁ hs₀ hs₁
      (by linarith only [hA.2]) (by linarith only [hB.2])
      (by linarith only [hC.2]) (by linarith only [hD.2])
    linarith only [h]

/-- A checked triple-hit case passes every divisor that can have a nonzero target. -/
theorem tripleHit_sound {e k : ℕ} (he : 0 < e) (h : tripleHitOK e k = true)
    {d : ℕ} (hd : d ∣ e) (hd60 : ¬ d ∣ 60) : d + 2 ≤ 3 * ((k * d + e - 1) / e) := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd he
  have hde := Nat.le_of_dvd he hd
  have hmem : d ∈ List.range' 1 e := List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩
  have hdiv : Nat.beq (Nat.mod e d) 0 = true := Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hdiv60 : Nat.beq (Nat.mod 60 d) 0 = false := by
    cases hc : Nat.beq (Nat.mod 60 d) 0
    · rfl
    · exact (hd60 (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hc))).elim
  have hc := List.all_eq_true.mp h d hmem
  change (!_ || _ || _) = true at hc
  simp only [hdiv, hdiv60, Bool.not_true, Bool.false_or] at hc
  exact Nat.ble_eq.mp hc

/-- The top coefficient is the uncharged support fraction or the fraction with the
checked triple deficit removed. -/
theorem top_val {e k : ℕ} (hk : 1 ≤ k) :
    ((top e k).val : ℝ) = ((k : ℝ) - if tripleHitOK e k then 5 / 12 else 0) / e := by
  unfold top
  rw [NQ.val_divNat, Rat.cast_div, Rat.cast_natCast, NQ.val_tsub, Rat.cast_max, Rat.cast_sub,
    Rat.cast_zero, NQ.val_ofNat, Rat.cast_natCast]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  cases h : tripleHitOK e k
  · simp [NQ.val_ofNat]
  · have ht : (0 : ℝ) ≤ (k : ℝ) - 5 / 12 := by linarith only [hkR]
    norm_num [NQ.val_ofFrac, max_eq_left ht]

/-- The finite mixed certificate covers each admissible support-size pair. -/
theorem mixed_covered {e k₀ k₁ : ℕ} (he₀ : 7 ≤ e) (he₁ : e ≤ 27)
    (hno : ¬ e ∣ 60) (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₀)
    (htop : k₀ ≤ (e - 1) / 2) (hmix : 2 * k₀ + k₁ ≤ e + 1) : mixedOK e k₀ k₁ = true := by
  have hmem : e ∈ List.range' 7 21 := List.mem_range'.mpr ⟨e - 7, by omega, by omega⟩
  have ho := List.all_eq_true.mp allOrders_ok e hmem
  have hdiv60 : Nat.beq (Nat.mod 60 e) 0 = false := by
    cases hc : Nat.beq (Nat.mod 60 e) 0
    · rfl
    · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hc))).elim
  unfold orderOK at ho
  simp only [hdiv60, Bool.false_or] at ho
  have hmem₀ : k₀ ∈ List.range' 1 (Nat.div (Nat.sub e 1) 2) :=
    List.mem_range'.mpr ⟨k₀ - 1, by change k₀ - 1 < (e - 1) / 2; omega, by omega⟩
  have hb := List.all_eq_true.mp ho k₀ hmem₀
  apply List.all_eq_true.mp hb k₁
  apply List.mem_range'.mpr
  refine ⟨k₁ - 1, ?_, by omega⟩
  change _ < cond (Nat.ble k₀ (e + 1 - 2 * k₀)) k₀ (e + 1 - 2 * k₀)
  cases ht : Nat.ble k₀ (e + 1 - 2 * k₀) <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- The finite mixed certificate gives the common bound for the two upper windows. -/
theorem mixed_low_sound {e k₀ k₁ : ℕ} (he : 0 < e) (h : mixedOK e k₀ k₁ = true) :
    ((top e k₀).val : ℝ) + min ((k₁ : ℝ) / e) (2 / 7) ≤ 37 / 56 := by
  have hb := (Bool.and_eq_true_iff.mp h).1
  have hs := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hb)
  norm_num [NQ.val_add, NQ.val_min, Rat.cast_min, NQ.val_ofFrac _ he, NQ.val_ofFrac] at hs
  exact hs

/-- The finite mixed certificate gives the clipped bound when the fourfold index diverges. -/
theorem mixed_high_sound {e k₀ k₁ : ℕ} {a s : ℝ} (he : 0 < e) (h : mixedOK e k₀ k₁ = true)
    (ha₀ : 1 / 9 ≤ a) (ha₁ : a ≤ 1 / 8) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) :
    (((top e k₀).val : ℝ) + min ((k₁ : ℝ) / e) (1 / 4)) * a +
      ((k₁ : ℝ) / e) * max 0 (s - 3 * a) ≤ (3 * s - 1 / 2) / 7 := by
  have hb := (Bool.and_eq_true_iff.mp h).2
  have hs := rectangle_sound hb ha₀ ha₁ hs₀ hs₁
  norm_num [NQ.val_add, NQ.val_min, Rat.cast_min, NQ.val_ofFrac _ he, NQ.val_ofFrac] at hs
  exact hs

/-- The fourfold quotient cardinality implies the universal two-sevenths rate. -/
theorem fourfold_rate {e k : ℕ} (he : 7 ≤ e) (hno : ¬ e ∣ 60) (hk : 4 * k ≤ e + 2) :
    (k : ℝ) / e ≤ 2 / 7 := by
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ heR]
  have hK : 7 * k ≤ 2 * e := by
    by_cases hE : 14 ≤ e
    · omega
    · have hmem : e ∈ List.range' 7 7 := List.mem_range'.mpr ⟨e - 7, by omega, by omega⟩
      have h := List.all_eq_true.mp fourfold_ok e hmem
      have h' : Nat.beq (Nat.mod 60 e) 0 = false := by
        cases hdiv : Nat.beq (Nat.mod 60 e) 0
        · rfl
        · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hdiv))).elim
      simp only [h', Bool.false_or] at h
      have hb : 7 * ((e + 2) / 4) ≤ 2 * e := Nat.ble_eq.mp h
      have hc : k ≤ (e + 2) / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact (Nat.mul_le_mul_left _ hc).trans hb
  have hR : 7 * (k : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast hK
  linarith only [hR]

/-- The lower rectangle attaches at the minimum `7/66` across the cutoff band. -/
theorem join_bound {s : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) :
    (37 / 56 : ℝ) * (7 / 66) + (2 / 7) * (s - 3 * (7 / 66)) ≤ (3 * s - 1 / 2) / 7 := by
  have hlo := corner_sound joinLow_ok (by norm_num [NQ.val_ofFrac])
  have hhi := corner_sound joinHigh_ok (by norm_num [NQ.val_ofFrac])
  norm_num [NQ.val_ofFrac] at hlo hhi
  have h := affine_le (k := 2 / 7 - 3 / 7) (c := 37 / 56 * (7 / 66) - (2 / 7) * (3 * (7 / 66)) + 1 / 14)
    hs₀ hs₁ (by linarith only [hlo]) (by linarith only [hhi])
  linarith only [h]

end Erdos361.Certificates.Row17MediumLower
