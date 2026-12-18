module

public import Erdos361.UpperBound.General.LabelRows
public import Erdos361.UpperBound.General.RankLabelCost
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two physical tails of the P8 sample -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A10

open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- Two nonnegative-scale residue tails sum to a residue tail at the sum of their heights. -/
theorem labelTail_add_labelTail {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    [NeZero e] {r t : ZMod e} {C D : ℝ} (hl : l ≤ atTop)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : LabelTail l S e r C) (ht : LabelTail l S e t D) :
    LabelTail l S e (r + t) (C + D) := by
  intro ε hε
  let d := ε / 3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (((e : ℝ) + 1) / d)
  filter_upwards [hr d hd, ht d hd, hl (eventually_ge_atTop N)] with n hrn htn hn
  intro z hz hzsize
  let A := ⌈(D + d) * (n : ℝ)⌉₊
  let B := A + (t - (A : ZMod e)).val
  have hB : (B : ZMod e) = t := by
    dsimp only [B]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm (A : ZMod e), sub_add_cancel]
  have hA : (D + d) * (n : ℝ) ≤ A := Nat.le_ceil _
  have hBge : (D + d) * (n : ℝ) ≤ (B : ℝ) :=
    hA.trans (by dsimp [B]; exact_mod_cast Nat.le_add_right _ _)
  have hBupper : (B : ℝ) ≤ (D + 2 * d) * n := by
    have hAupper : (A : ℝ) < (D + d) * n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg n))
    have hval : ((t - (A : ZMod e)).val : ℝ) < e := by exact_mod_cast ZMod.val_lt _
    have hsmall : (e : ℝ) + 1 ≤ d * n := by
      rw [mul_comm]
      apply (div_le_iff₀ hd).mp
      exact hN.le.trans (Nat.cast_le.mpr hn)
    dsimp [B]
    push_cast
    linarith only [hAupper, hval, hsmall]
  have hBz : B ≤ z := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine hBupper.trans ((mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)).trans hzsize)
    dsimp [d]
    linarith
  have hzlabel : ((z - B : ℕ) : ZMod e) = r := by
    rw [Nat.cast_sub hBz, hz, hB, add_sub_cancel_right]
  have hzheight : (C + d) * n ≤ ((z - B : ℕ) : ℝ) := by
    rw [Nat.cast_sub hBz]
    have hε' : ε = 3 * d := by dsimp [d]; ring
    rw [hε'] at hzsize
    linarith only [hzsize, hBupper]
  simpa only [Nat.sub_add_cancel hBz] using (S n).add_mem
    (hrn _ hzlabel hzheight) (htn _ hB hBge)

private theorem sumFinset_double {G : Type} [AddCommMonoid G] [DecidableEq G]
    (C : Finset G) : sumFinset (fun _ : Fin 2 => C) = C + C := by
  change 0 + C + C = _
  rw [zero_add]

private theorem projected_half_card {e d c q : ℕ} (hhalf : 2 * c + 1 = e)
    (hcap : c * d ≤ q * e) (hd : Odd d) (hde : d < e) : (d + 1) / 2 ≤ q := by
  obtain ⟨j, hj⟩ := hd
  by_contra! h
  have hsmall : 2 * q + 1 ≤ d := by omega
  have hmul := Nat.mul_le_mul_right e hsmall
  have hcap' := Nat.mul_le_mul_left 2 hcap
  have hhalf' := congrArg (· * d) hhalf
  simp only [Nat.add_mul, one_mul, Nat.mul_assoc] at hmul hcap' hhalf'
  rw [Nat.mul_comm d e] at hmul
  omega

/-- A half-sized support missing its target in two slots has at least e - 2
labels in its doubled sum. -/
theorem halfSupport_double_card {e n : ℕ} [NeZero e] {C : Finset (ZMod e)}
    (he : Odd e) (h0 : 0 ∈ C) (hhalf : 2 * C.card + 1 = e)
    (hmiss : (n : ZMod e) ∉ C + C) : e ≤ (C + C).card + 2 := by
  classical
  obtain ⟨d, hde, hd, hpre, _, hlocal, _, hcapacity⟩ :=
    Shared.kneserZModQuotient e 2 (fun _ => C) (by decide) (fun _ => ⟨0, h0⟩)
  let _ : NeZero d := ⟨hd.ne'⟩
  have hbound := (hlocal 2 (by decide) (by decide)).2
  let D := C.image (ZMod.cast : ZMod e → ZMod d)
  have hDmiss : (n : ZMod d) ∉ D + D := by
    intro h
    apply hmiss
    rw [← sumFinset_double C, hpre, ZMod.cast_natCast hde n]
    exact (sumFinset_double D).symm ▸ h
  by_cases h : d = e
  · subst d
    simp only [ZMod.cast_id', Finset.image_id, Fin.sum_univ_two, sumFinset_double] at hbound
    omega
  have hdodd : Odd d := by
    obtain ⟨k, hk⟩ := hde
    rw [hk] at he
    exact Nat.Odd.of_mul_left he
  have hdlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos e) hde) h
  have hpack : (d + 1) / 2 ≤ D.card :=
    projected_half_card hhalf (hcapacity 0) hdodd hdlt
  have hpair := (Shared.halfWordZMod d n D hDmiss).1 hdodd
  obtain ⟨j, hj⟩ := hdodd
  omega

/-- Kneser bounds the size of the physical support when the saturated labels and two
physical labels cannot reach the target. -/
theorem halfSupport_twoSlotPacking {e n : ℕ} [NeZero e] {C A : Finset (ZMod e)}
    (he : Odd e) (hn : 60 ∣ n) (h0 : 0 ∈ C) (hA₀ : 0 ∈ A)
    (hhalf : 2 * C.card + 1 = e) (hmiss : (n : ZMod e) ∉ C + A + A) :
    4 * A.card ≤ e + 3 ∨ 7 * A.card ≤ 2 * e := by
  classical
  let W : Fin 3 → Finset (ZMod e) := ![C, A, A]
  have hw (i : Fin 3) : 0 ∈ W i := by fin_cases i <;> assumption
  have hW : sumFinset W = C + A + A := by
    change 0 + C + A + A = _
    rw [zero_add]
  obtain ⟨d, hde, hd, hpre, _, _, hOmit, hcap⟩ :=
    Shared.kneserZModQuotient e 3 W (by decide) (fun i => ⟨0, hw i⟩)
  let D := C.image (ZMod.cast : ZMod e → ZMod d)
  let E := A.image (ZMod.cast : ZMod e → ZMod d)
  have hCcap : C.card * d ≤ D.card * e := hcap 0
  have hAcap : A.card * d ≤ E.card * e := hcap 1
  have hO := hOmit n (hW.symm ▸ hmiss)
  have hQ : D.card + E.card + E.card + 2 ≤ d + 3 := by
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, W, Matrix.cons_val_zero,
      Matrix.cons_val_succ, D, E, add_assoc] using hO
  have hmissd : (n : ZMod d) ∉ sumFinset
      (fun i => (W i).image (ZMod.cast : ZMod e → ZMod d)) := by
    intro hm
    apply hmiss
    rw [← hW, hpre, ZMod.cast_natCast hde n]
    exact hm
  have hnot : ¬ d ∣ 60 := by
    intro hdiv
    apply hmissd
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hn)]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun i => Finset.mem_image.mpr ⟨0, hw i, by simp⟩, by simp⟩
  by_cases h : d = e
  · left
    subst d
    simp only [D, E, ZMod.cast_id', Finset.image_id] at hQ
    omega
  right
  have hdodd : Odd d := by
    obtain ⟨k, hk⟩ := hde
    rw [hk] at he
    exact Nat.Odd.of_mul_left he
  have hdlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos e) hde) h
  have hpack : (d + 1) / 2 ≤ D.card := projected_half_card hhalf hCcap hdodd hdlt
  have hd7 : 7 ≤ d := by
    by_contra! h
    interval_cases d <;> simp_all
  obtain ⟨j, hj⟩ := hdodd
  have hE : 7 * E.card ≤ 2 * d := by omega
  have hmul : (7 * A.card) * d ≤ (2 * e) * d := calc
    _ = 7 * (A.card * d) := by rw [Nat.mul_assoc]
    _ ≤ 7 * (E.card * e) := Nat.mul_le_mul_left _ hAcap
    _ = (7 * E.card) * e := by rw [Nat.mul_assoc]
    _ ≤ (2 * d) * e := Nat.mul_le_mul_right _ hE
    _ = (2 * e) * d := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm d e]
  exact Nat.le_of_mul_le_mul_right hmul hd

end Erdos361.A10
