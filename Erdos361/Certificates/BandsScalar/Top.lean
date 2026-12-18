module

public import Erdos361.Certificates.BandsScalar.Rank

/-! # The three top alternatives and upward-rounded Lev trim -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The coefficient in the improved Lev trim on the scalar bands. -/
def trimTheta (k : ℕ) : NQ :=
  if Nat.blt k 28 then NQ.ofFrac 3 2 else NQ.ofNat 1

/-- The scalar trim uses three halves below band 28 and one thereafter. -/
theorem real_trimTheta (k : ℕ) : real (trimTheta k) = (if k < 28 then (3/2 : ℝ) else 1) := by
  by_cases hk : k < 28
  · norm_num [trimTheta, Nat.blt_eq, hk, real, NQ.val_ofFrac 3 (by decide : 0 < 2)]
  · simp [trimTheta, Nat.blt_eq, hk, real, NQ.val_ofNat]

/-- The rounded trim lies above the larger root of the join quadratic. -/
def trimOK (k : ℕ) (b : Branch) : Bool :=
  let B := baseline k
  let t := top k
  let z := b.trim
  let c := (trimTheta k).mul B
  c.le z && ((t.mul t).add (c.mul z)).le ((z.mul z).add (((NQ.ofNat 1).add t).mul B)) &&
    (NQ.nsmul 2 B).le z && z.le (reciprocal k)

/-- Check the fixed-large top against the remaining rank alternatives. -/
def fixedTopOK (m k : ℕ) (v : NQ) : Bool :=
  (reciprocal (k + 2)).le v &&
    orderOK m 4 (Nat.max (Nat.add (Nat.mul 3 k) 2) (Nat.add (Nat.div (Nat.mul 10 k) 3) 1)) v &&
    (List.range 4).all (fun r => orderOK m (Nat.add r 5)
      (Nat.add (Nat.mul k (Nat.add r 4)) 2) v) &&
    Nat.ble (Nat.mul 9 v.den) (Nat.mul (Nat.add (Nat.mul 8 k) 2) v.num)

/-- Check the top factors and trim for all three alternatives. -/
def topsOK (m k : ℕ) : List Branch → Bool
  | [a,b,c] =>
    same a.cap (reciprocal k) && same a.strip (NQ.ofNat 1) &&
    same b.cap b.strip && fixedTopOK m k b.cap &&
    same c.cap (reciprocal (k+2)) && same c.strip ((NQ.ofNat 2).divNat (k+2)) &&
    trimOK k a && trimOK k b && trimOK k c
  | _ => false

/-- The literal trim lies to the right of the quadratic vertex and passes the join inequality. -/
theorem trimBounds_of_ok {k : ℕ} {b : Branch} (hb : trimOK k b = true) :
    real (trimTheta k)*bandBaseline k ≤ real b.trim ∧
      (bandJoin k)^2 + real (trimTheta k)*bandBaseline k*real b.trim ≤
      (real b.trim)^2 + (1+bandJoin k)*bandBaseline k := by
  simp only [trimOK, Bool.and_eq_true] at hb
  have ht := real_top k
  have hB := real_baseline k
  unfold real at ht hB ⊢
  constructor
  · have hc := le_real hb.1.1.1
    simpa only [real, NQ.val_mul, Rat.cast_mul, hB] using hc
  · have hd := le_real hb.1.1.2
    simpa only [real, NQ.val_add, NQ.val_mul, NQ.val_ofNat, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Nat.cast_one, Rat.cast_one, ht, hB, pow_two] using hd

/-- The trim lies between twice the baseline and the top reciprocal. -/
theorem trimRange_of_ok {k : ℕ} {b : Branch} (hb : trimOK k b = true) :
    2*bandBaseline k ≤ real b.trim ∧ real b.trim ≤ 1 / (k : ℝ) := by
  simp only [trimOK, Bool.and_eq_true] at hb
  refine ⟨?_, (le_real hb.2).trans_eq (real_reciprocal _)⟩
  rw [← real_baseline]
  simpa only [real, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Nat.cast_ofNat, Rat.cast_ofNat] using le_real hb.1.2

/-- The real trim bounds every solution of the quadratic inequality at the join. -/
theorem trimOK_sound {k : ℕ} {b : Branch} (hb : trimOK k b = true) {a : ℝ}
    (ha : a^2 ≤ (bandJoin k)^2 - (1 + bandJoin k)*bandBaseline k +
      real (trimTheta k)*a*bandBaseline k) : a ≤ real b.trim := by
  obtain ⟨hc, hd⟩ := trimBounds_of_ok hb
  by_contra! h
  have hb0 : 0 ≤ real b.trim := by unfold real; exact_mod_cast b.trim.val_nonneg
  have hlin : 0 < a + real b.trim - real (trimTheta k)*bandBaseline k := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) hlin]

/-- The checked fixed-top cap covers a large missing denominator after the geometric exclusions.
At two or fewer classes the caller uses the two-class bound directly. -/
theorem fixedTopOK_sound {m k d j : ℕ} {v : NQ} (hv : fixedTopOK m k v = true)
    (hk : 2 ≤ k) (hd : 0 < d) (hm : ¬ d ∣ m) (hj : 4 ≤ j)
    (h4 : j = 4 → 10*k/3 < d) (hr : k * (j-1)+2 ≤ d) : (j : ℝ)/d ≤ real v := by
  simp only [fixedTopOK, Bool.and_eq_true, Nat.ble_eq] at hv
  rcases eq_or_lt_of_le hj with rfl | hj'
  · simp only [Nat.reduceSub] at hr
    have hcheck : orderOK m 4 (max (3*k+2) (10*k/3+1)) v = true := hv.1.1.2
    exact orderOK_sound hcheck hd (max_le (by omega) (by have := h4 rfl; omega)) hm
  rcases le_or_gt 9 j with h9 | h9
  · exact largeRankTail hk le_rfl h9 hr hv.2
  · have hh := List.all_eq_true.mp hv.1.2 (j-5) (List.mem_range.mpr (by omega))
    have h4' : j-5+4 = j-1 := by omega
    have h5' : j-5+5 = j := by omega
    simp only [Nat.add_eq, h4', h5'] at hh
    exact orderOK_sound hh hd hr hm

end Erdos361.Certificates.BandsScalar
