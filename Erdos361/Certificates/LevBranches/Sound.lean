module

public import Erdos361.Certificates.LevBranches.Checker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Soundness of the translated Lev checker

`Box.score_le` turns passing checks into the score bound on every translated Lev alternative,
and `Box.alternative_of_lev` derives the alternatives from Lev's brackets of a donor: a donor
whose interval does not straddle `1` at any compatible arity crosses it at the first compatible
arity or between two successive ones below `hmax`. -/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- A row in the coordinates `(s, b, a, p)`, written out. -/
theorem row_holds {cs cb ca cp rhs : SQ} {st : Bool} {s b a p : ℝ} :
    (row cs cb ca cp rhs st).Holds ![s, b, a, p] ↔
      ((cs.val : ℝ) * s + cb.val * b + ca.val * a + cp.val * p ≤ rhs.val ∧
        (st = true → (cs.val : ℝ) * s + cb.val * b + ca.val * a + cp.val * p < rhs.val)) := by
  simp only [Row.Holds, Row.lhs, row, Fin.sum_univ_four]
  rfl

/-- The value of a natural coefficient. -/
theorem val_nat (n : ℕ) : ((nat n).val : ℝ) = n := by
  rw [nat, SQ.val_ofNat, Rat.cast_natCast]

/-- The value of a negated natural coefficient. -/
theorem val_neg (n : ℕ) : ((neg n).val : ℝ) = -n := by
  rw [neg, SQ.val_negate, SQ.val_ofNat, Rat.cast_neg, Rat.cast_natCast]

/-- Refuting extra rows together with the excess, the region and `p ≥ 0`. -/
private theorem refute {B : Box} {x : Fin 4 → ℝ} (hbase : ∀ r ∈ B.base, r.Holds x)
    {rs : List (Row 4)} (hrs : ∀ r ∈ rs, r.Holds x) (hc : infeasible (rs ++ B.base) = true) :
    False :=
  infeasible_sound hc x fun r hr => (List.mem_append.mp hr).elim (hrs r) (hbase r)

/-- The stride is positive. -/
theorem Box.stride_pos (B : Box) {d : ℕ} (hd : 1 ≤ d) : 0 < B.stride d := by
  unfold Box.stride
  split <;> omega

/-- The first compatible arity is a multiple of the stride. -/
theorem Box.stride_dvd_first (B : Box) (d k : ℕ) : B.stride d ∣ B.first d k :=
  Nat.dvd_mul_left _ _

/-- The first compatible arity is at least `2k`. -/
theorem Box.le_first (B : Box) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : 2 * k ≤ B.first d k := by
  have hm := B.stride_pos hd
  unfold Box.first
  set m := B.stride d
  have h₁ := Nat.div_add_mod (2 * k + m - 1) m
  have h₂ := Nat.mod_lt (2 * k + m - 1) hm
  rw [Nat.mul_comm m] at h₁
  omega

/-- **Soundness.** When the checks pass, every point of the region with `p ≥ 0` that satisfies
a translated Lev alternative has score at most the benchmark. -/
theorem Box.score_le {B : Box} (hx : B.extraOK = true)
    (hs : ∀ d ∈ List.range' 1 15, B.stepOK d = true) {s b a p : ℝ}
    (hs0 : (B.s0.val : ℝ) ≤ s) (hs1 : s ≤ B.s1.val) (ha0 : (B.a0.val : ℝ) ≤ a)
    (ha1 : a ≤ B.a1.val) (hclip : ∀ r ∈ B.clip, r.Holds ![s, b, a, p]) (hp : 0 ≤ p)
    (halt : B.Alternative s b a p) :
    (B.rate.val : ℝ) * a + p ≤ B.slope.val * s + B.intercept.val := by
  by_contra! hlt
  have hbase : ∀ r ∈ B.base, r.Holds ![s, b, a, p] := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [row_holds, val_nat, val_neg, SQ.val_negate, SQ.val_ofNQ, Rat.cast_neg,
          Nat.cast_zero, Nat.cast_one, Bool.false_eq_true, false_implies, and_true,
          true_implies] <;>
        first | exact ⟨by linarith, by linarith⟩ | linarith
    · exact hclip r hr
  have htop : B.top s a = (B.top0.val : ℝ) + B.topS.val * s + B.topA.val * a := rfl
  obtain ⟨hzero, hwide⟩ := Bool.and_eq_true_iff.mp hx
  rcases halt with h | h | ⟨d, k, hd1, hd15, hk1, hkd, hdrop, halt⟩
  · refine refute hbase (rs := [zeroRow]) ?_ hzero
    simp only [List.mem_singleton, forall_eq, zeroRow, row_holds, val_nat, Nat.cast_zero,
      Nat.cast_one, Bool.false_eq_true, false_implies, and_true]
    linarith
  · refine refute hbase (rs := [B.wideRow 16]) ?_ hwide
    simp only [List.mem_singleton, forall_eq, Box.wideRow, row_holds, val_nat, SQ.val_negate,
      SQ.val_sub, Rat.cast_neg, Rat.cast_sub, Bool.false_eq_true, false_implies, and_true]
    push_cast
    linarith
  have hd0 : 0 < d := hd1
  have hk : k ∈ List.range' 1 (15 / d) :=
    List.mem_range'_1.mpr ⟨hk1, by have := (Nat.le_div_iff_mul_le hd0).mpr hkd; omega⟩
  have hf := List.all_eq_true.mp (hs d (List.mem_range'_1.mpr ⟨hd1, by omega⟩)) k hk
  have hdrop' : ¬((B.dropEight && d == 8 && k == 1) = true) := by
    simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hdrop
  rw [Box.familyOK, ite_eq_right hdrop'] at hf
  rcases halt with ⟨hdiv, hw⟩ | ⟨hdiv, hb, hlo, hhi, hlev⟩
  · rw [ite_eq_right hdiv] at hf
    refine refute hbase (rs := [B.wideRow (k * d)]) ?_ hf
    simp only [List.mem_singleton, forall_eq, Box.wideRow, row_holds, val_nat, SQ.val_negate,
      SQ.val_sub, Rat.cast_neg, Rat.cast_sub, Bool.false_eq_true, false_implies, and_true]
    push_cast
    linarith
  rw [ite_eq_left hdiv] at hf
  obtain ⟨hfirst, hseams⟩ := Bool.and_eq_true_iff.mp hf
  have hpack : ∀ r ∈ B.packRows d k, r.Holds ![s, b, a, p] := by
    intro r hr
    simp only [Box.packRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [row_holds, val_nat, val_neg, SQ.val_negate, Rat.cast_neg, Nat.cast_zero,
        Nat.cast_one, Bool.false_eq_true, false_implies, and_true] <;>
      push_cast <;> linarith
  have hlower {h : ℕ} (h2k : 2 * k ≤ h) (hL : 1 ≤ levL d k h b a p) :
      (levLower d k h).Holds ![s, b, a, p] := by
    have hcast : ((h - 2 * k : ℕ) : ℝ) = h - 2 * k := by
      rw [Nat.cast_sub h2k]
      push_cast
      ring
    rw [levLower, row_holds]
    simp only [val_nat, val_neg, hcast, Bool.false_eq_true, false_implies, and_true]
    unfold levL at hL
    push_cast
    linarith
  have h2k := B.le_first hd1 k
  rcases hlev with hL | ⟨h, hh0, hh, hdvd, hU, hL⟩
  · refine refute hbase (rs := [levLower d k (B.first d k)] ++ B.packRows d k) ?_ hfirst
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton.mp hr]
      exact hlower h2k hL
    · exact hpack r hr
  · have hcast : ((h - 2 * k : ℕ) : ℝ) = h - 2 * k := by
      rw [Nat.cast_sub (h2k.trans hh0)]
      push_cast
      ring
    have hseam := List.all_eq_true.mp hseams h (List.mem_range'_1.mpr ⟨hh0, by omega⟩)
    rw [Nat.mod_eq_zero_of_dvd hdvd] at hseam
    simp only [bne_self_eq_false, Bool.false_or] at hseam
    refine refute hbase (rs := [levUpper d k h, levLower d k (h + B.stride d)] ++
      B.packRows d k) ?_ hseam
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [levUpper, row_holds]
        simp only [val_nat, hcast, Nat.cast_one, Bool.false_eq_true, false_implies, and_true]
        unfold levU at hU
        push_cast
        linarith
      · exact hlower (by omega) hL
    · exact hpack r hr

/-- `L_h ≥ h a` for a packed donor. -/
private theorem levL_ge {d k h : ℕ} {b a p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hlo : a + k * d * p ≤ b) : (h : ℝ) * a ≤ levL d k h b a p := by
  unfold levL
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 ≤ (k : ℝ) * (b - a - k * d * p) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ ((k : ℝ) - 1) * (k * d * p) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- **The alternatives from Lev's brackets.** A donor of mass `p ≥ 0` with top
`b ≤ t(s, a)`, difference step `d` and Lev parameter `k`, packed as
`a + k d p ≤ b ≤ a + (k + 1) d p`, whose interval does not straddle `1` at any compatible
arity when `d` divides the class, satisfies `B.Alternative` once `(hmax + 1) a ≥ 1`. -/
theorem Box.alternative_of_lev {B : Box} {s b a p : ℝ} {d k : ℕ} (hp : 0 ≤ p)
    (hmax : 1 ≤ ((B.hmax : ℝ) + 1) * a) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdrop : ¬(B.dropEight = true ∧ d = 8 ∧ k = 1)) (hb : b ≤ B.top s a)
    (hlo : a + k * d * p ≤ b) (hhi : b ≤ a + (k + 1) * d * p)
    (hlev : B.divisor % d = 0 → ∀ h : ℕ, 2 * k ≤ h → B.stride d ∣ h →
      1 ≤ levL d k h b a p ∨ levU d k h b a p ≤ 1) :
    B.Alternative s b a p := by
  by_cases hwide : 16 ≤ k * d
  · refine Or.inr (Or.inl ?_)
    have : (16 : ℝ) ≤ k * d := by exact_mod_cast hwide
    nlinarith [mul_le_mul_of_nonneg_right this hp]
  push Not at hwide
  refine Or.inr (Or.inr ⟨d, k, hd, (Nat.le_mul_of_pos_left d hk).trans (by omega), hk, by omega,
    hdrop, ?_⟩)
  by_cases hD : B.divisor % d = 0
  swap
  · exact Or.inl ⟨hD, hlo.trans hb⟩
  refine Or.inr ⟨hD, hb, hlo, hhi, ?_⟩
  by_cases h0 : 1 ≤ levL d k (B.first d k) b a p
  · exact Or.inl h0
  refine Or.inr ?_
  set m := B.stride d
  have hm := B.stride_pos hd
  have h2k := B.le_first hd k
  -- The least step `i` with `L ≥ 1` at the arity `first + m i`.
  have hex : ∃ i, 1 ≤ levL d k (B.first d k + m * i) b a p := by
    refine ⟨B.hmax + 1, le_trans hmax ?_⟩
    refine le_trans ?_ (levL_ge hp hk hlo)
    have : ((B.hmax : ℝ) + 1) ≤ ((B.first d k + m * (B.hmax + 1) : ℕ) : ℝ) := by
      have : B.hmax + 1 ≤ B.first d k + m * (B.hmax + 1) := by
        have := Nat.le_mul_of_pos_left (B.hmax + 1) (show 0 < m from hm)
        omega
      exact_mod_cast this
    have ha : 0 ≤ a := by
      by_contra! ha
      nlinarith [Nat.cast_nonneg (α := ℝ) B.hmax]
    exact mul_le_mul_of_nonneg_right this ha
  classical
  set i := Nat.find hex
  have hi : 1 ≤ levL d k (B.first d k + m * i) b a p := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at hi
    exact h0 hi
  have hprev : ¬1 ≤ levL d k (B.first d k + m * (i - 1)) b a p := Nat.find_min hex (by omega)
  push Not at hprev
  set h := B.first d k + m * (i - 1)
  have hstep : h + m = B.first d k + m * i := by
    have : m * i = m * (i - 1) + m := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]
    rw [this]
    ring
  have hU := (hlev hD h (h2k.trans (Nat.le_add_right _ _))
    (dvd_add (B.stride_dvd_first d k) (dvd_mul_right m _))).resolve_left (not_le.mpr hprev)
  refine ⟨h, Nat.le_add_right _ _, ?_, dvd_add (B.stride_dvd_first d k) (dvd_mul_right m _), hU,
    by rw [hstep]; exact hi⟩
  have hha := (levL_ge (h := h) hp hk hlo).trans_lt hprev
  by_contra! hh
  have : ((B.hmax : ℝ) + 1) ≤ h := by exact_mod_cast Nat.succ_le_of_lt hh
  have ha : 0 ≤ a := by
    by_contra! ha
    nlinarith [Nat.cast_nonneg (α := ℝ) B.hmax]
  nlinarith [mul_le_mul_of_nonneg_right this ha]

end Erdos361.Certificates.LevBranches
