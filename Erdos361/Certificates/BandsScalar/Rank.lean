module

public import Erdos361.Certificates.BandsScalar.ProfileSound
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Divisor and projected-rank bounds at a scalar breakpoint -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The least common multiple of the positive integers up to the argument. -/
def rankMod : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (rankMod n)

/-- The profile modulus divides every target in the fully divisible case. -/
theorem rankMod_dvd {n m : ℕ} (hm : ∀ i, 0 < i → i ≤ m → i ∣ n) : rankMod m ∣ n := by
  induction m with
  | zero => exact one_dvd n
  | succ m ih =>
    exact Nat.lcm_dvd (hm _ (by omega) le_rfl)
      (ih fun i hi hi' => hm _ hi (by omega))

/-- Check an integer interval of denominator values for a rank inequality. -/
def scan (lo stop : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range (Nat.sub stop lo)).all (fun i => test (Nat.add lo i))

/-- Every integer in a passing half-open scan satisfies its test. -/
theorem scan_sound {lo stop d : ℕ} {test : ℕ → Bool} (h : scan lo stop test = true)
    (hl : lo ≤ d) (hu : d < stop) : test d = true := by
  have hh := List.all_eq_true.mp h (d - lo) (List.mem_range.mpr (by change d - lo < stop - lo; omega))
  simpa only [Nat.add_eq, Nat.add_sub_of_le hl] using hh

/-- Check a projected rank by cross multiplication, or discard an index dividing the modulus. -/
def rankTest (m j d : ℕ) (v : NQ) : Bool :=
  Nat.ble (Nat.mul j v.den) (Nat.mul d v.num) || Nat.beq (Nat.mod m d) 0

/-- Check a fixed rank for every denominator from the starting index onwards. -/
def orderOK (m j lo : ℕ) (v : NQ) : Bool :=
  let stop := Nat.add (Nat.div (Nat.mul j v.den) v.num) 1
  Nat.ble (Nat.mul j v.den) (Nat.mul stop v.num) &&
    scan lo stop (fun d => rankTest m j d v)

/-- Test a bounded range for a rank, stopping as soon as cross multiplication suffices. -/
def shortOrderOK (m j lo hi : ℕ) (v : NQ) : Bool :=
  let stop := Nat.add (Nat.div (Nat.mul j v.den) v.num) 1
  Nat.ble (Nat.mul j v.den) (Nat.mul stop v.num) &&
    scan lo (Nat.min hi stop) (fun d => rankTest m j d v)

/-- Small missing orders permit at most two occupied labels. -/
def smallOK (m k i : ℕ) (v : NQ) : Bool :=
  let hi := Nat.sub (Nat.mul 2 k) 2
  shortOrderOK m 1 (Nat.add k 2) hi v && shortOrderOK m 2 (Nat.add i 2) hi v

/-- The large-order check uses eight explicit ranks and the decreasing rank-nine tail. -/
def largeOK (m k i : ℕ) (v : NQ) : Bool :=
  (List.range 8).all (fun r => orderOK m (Nat.add r 1)
    (Nat.max (Nat.sub (Nat.mul 2 k) 2) (Nat.add (Nat.mul i r) 2)) v) &&
    Nat.ble (Nat.mul 9 v.den) (Nat.mul (Nat.add (Nat.mul 8 i) 2) v.num)

/-- Validate each cap when it changes. -/
def rankChangesOK (m k : ℕ) (v : Cap) : List Change → Bool
  | [] => true
  | (i, u) :: xs =>
    (same v.1 u.1 || smallOK m k i u.1) && (same v.2 u.2 || largeOK m k i u.2) &&
      rankChangesOK m k u xs

/-- The supplied modulus is checked once for the whole profile. -/
def ranksOK (m : ℕ) (p : Profile) : Bool :=
  Nat.beq m (rankMod (Nat.add p.index 1)) && smallOK m p.index p.index p.initial.1 &&
    largeOK m p.index p.index p.initial.2 && rankChangesOK m p.index p.initial p.changes

private theorem rankTest_sound {m j d : ℕ} {v : NQ} (h : rankTest m j d v = true)
    (hm : ¬ d ∣ m) : j * v.den ≤ d * v.num := by
  simp only [rankTest, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact h.elim id (fun hd => False.elim (hm (Nat.dvd_of_mod_eq_zero hd)))

private theorem frac_le_real {j d : ℕ} {v : NQ} (hd : 0 < d)
    (h : j * v.den ≤ d * v.num) : (j : ℝ) / d ≤ real v := by
  simp only [real, NQ.val, Rat.cast_div, Rat.cast_natCast]
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast v.den_pos)]
  exact_mod_cast h.trans_eq (Nat.mul_comm _ _)

/-- A passing fixed-rank check bounds every allowed denominator, including the infinite tail. -/
theorem orderOK_sound {m j lo : ℕ} {v : NQ} (h : orderOK m j lo v = true)
    {d : ℕ} (hd : 0 < d) (hlo : lo ≤ d) (hm : ¬ d ∣ m) : (j : ℝ) / d ≤ real v := by
  let stop := Nat.add (Nat.div (Nat.mul j v.den) v.num) 1
  have hh : j * v.den ≤ stop * v.num ∧ scan lo stop (fun d => rankTest m j d v) = true := by
    simpa only [orderOK, stop, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] using h
  apply frac_le_real hd
  rcases lt_or_ge d stop with hl | hl
  · exact rankTest_sound (scan_sound hh.2 hlo hl) hm
  · exact hh.1.trans (Nat.mul_le_mul_right _ hl)

private theorem shortOrderOK_sound {m j lo hi : ℕ} {v : NQ} (h : shortOrderOK m j lo hi v = true)
    {d : ℕ} (hd : 0 < d) (hl : lo ≤ d) (hu : d < hi) (hm : ¬ d ∣ m) : (j : ℝ) / d ≤ real v := by
  let stop := Nat.add (Nat.div (Nat.mul j v.den) v.num) 1
  have hh : j * v.den ≤ stop * v.num ∧ scan lo (min hi stop) (fun d => rankTest m j d v) = true := by
    simpa only [shortOrderOK, stop, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.min_eq_min] using h
  apply frac_le_real hd
  rcases lt_or_ge d stop with he | he
  · exact rankTest_sound (scan_sound hh.2 hl (lt_min hu he)) hm
  · exact hh.1.trans (Nat.mul_le_mul_right _ he)

/-- Every small denominator is bounded by a cap checked at a lower arity. -/
theorem smallOK_sound {m k i : ℕ} {v : NQ} (hc : smallOK m k i v = true)
    {h j d : ℕ} (hi : k ≤ i) (hh : i ≤ h) (hd : k + 2 ≤ d) (hd1 : d < 2*k-2)
    (hm : ¬ d ∣ m) (hj : 0 < j) (hr : h * (j-1) + 2 ≤ d) : (j : ℝ) / d ≤ real v := by
  simp only [smallOK, Bool.and_eq_true, Nat.add_eq] at hc
  have hj2 : j ≤ 2 := by
    by_contra! ht
    have := Nat.mul_le_mul (hi.trans hh) (by omega : 2 ≤ j-1)
    omega
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
  · exact shortOrderOK_sound hc.1 (by omega) hd hd1 hm
  · simp only [Nat.reduceSub, Nat.mul_one] at hr
    exact shortOrderOK_sound hc.2 (by omega) (by omega) hd1 hm

/-- Rank nine bounds every larger rank because the rational rank ratio decreases. -/
theorem largeRankTail {i h j d : ℕ} {v : NQ} (hi : 2 ≤ i) (hh : i ≤ h) (hj : 9 ≤ j)
    (hr : h * (j-1) + 2 ≤ d) (hv : 9 * v.den ≤ (8*i+2)*v.num) : (j : ℝ) / d ≤ real v := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hr' : (i : ℝ) * ((j : ℝ) - 1) + 2 ≤ d := by
    have hc := (Nat.add_le_add_right (Nat.mul_le_mul_right (j-1) hh) 2).trans hr
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ j by omega),
      Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_le.mpr hc : (_ : ℝ) ≤ _)
  calc
    (j : ℝ) / d ≤ 9 / ((8 : ℝ)*i+2) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < d by omega)) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj : (9 : ℝ) ≤ j))
        (sub_nonneg.mpr hi')]
    _ ≤ real v := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (frac_le_real (by omega : 0 < 8*i+2) hv)

/-- Every large denominator is bounded by a cap checked at a lower arity. -/
theorem largeOK_sound {m k i : ℕ} {v : NQ} (hc : largeOK m k i v = true)
    {h j d : ℕ} (hi : 2 ≤ i) (hh : i ≤ h) (hd : 2*k-2 ≤ d) (hm : ¬ d ∣ m)
    (hj : 0 < j) (hr : h * (j-1) + 2 ≤ d) : (j : ℝ) / d ≤ real v := by
  simp only [largeOK, Bool.and_eq_true, Nat.ble_eq] at hc
  rcases le_or_gt 9 j with ht | ht
  · exact largeRankTail hi hh ht hr hc.2
  · have hv := List.all_eq_true.mp hc.1 (j-1) (List.mem_range.mpr (by omega))
    have hv' : orderOK m j (max (2*k-2) (i*(j-1)+2)) v = true := by
      simpa only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.max_eq_max, Nat.sub_add_cancel hj] using hv
    exact orderOK_sound hv' (by omega) (max_le hd
      ((Nat.add_le_add_right (Nat.mul_le_mul_right (j-1) hh) 2).trans hr)) hm

end Erdos361.Certificates.BandsScalar
