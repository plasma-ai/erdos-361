module

public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Addition and size bounds for saturated half-word label tails -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T2

/-- The sum of two nonnegative physical label tails starts at the sum of their
heights. A lattice rounding error vanishes for every fixed order. -/
theorem labelTail_add_labelTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {e : ℕ} [NeZero e] {p q : ZMod e} {H K : ℝ}
    (htop : (U : Filter ℕ) ≤ atTop) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hp : LabelTail U S e p H) (hq : LabelTail U S e q K) : LabelTail U S e (p + q) (H + K) := by
  intro ε heps
  let δ := ε / 4
  have hd : 0 < δ := by dsimp [δ]; linarith
  have he : (0 : ℝ) < e := Nat.cast_pos.mpr (NeZero.pos e)
  have herr : ∀ᶠ n : ℕ in U, 2 * (e : ℝ) / n < δ :=
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left htop).eventually (gt_mem_nhds hd)
  filter_upwards [hp δ hd, hq δ hd, herr, htop (eventually_gt_atTop 0)] with n hpN hqN hE hn
  intro z hz hzN
  let R := (H + δ) * n / e
  let j := ⌊R⌋₊ + 1
  let w := j * e + p.val
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR₁ : R < j := by simpa [j] using Nat.lt_floor_add_one R
  have hR₂ : (j : ℝ) ≤ R + 1 := by simpa [j] using add_le_add_right (Nat.floor_le hR) 1
  have hEq : R * e = (H + δ) * n := by dsimp [R]; exact div_mul_cancel₀ _ he.ne'
  have hl := mul_lt_mul_of_pos_right hR₁ he
  have hu := mul_le_mul_of_nonneg_right hR₂ he.le
  rw [hEq] at hl
  rw [add_mul, hEq, one_mul] at hu
  have hwL : (H + δ) * n ≤ (w : ℝ) := by
    push_cast [w]
    linarith only [hl, Nat.cast_nonneg (α := ℝ) p.val]
  have hwU : (w : ℝ) ≤ (H + 2 * δ) * n := by
    have hval : (p.val : ℝ) < e := by exact_mod_cast ZMod.val_lt p
    have hE' := (div_lt_iff₀ hnR).mp hE
    push_cast [w]
    linarith only [hu, hval, hE']
  have hwM : (w : ZMod e) = p := by simp [w]
  have hw := hpN w hwM hwL
  have hwz : w ≤ z := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hnonneg : 0 ≤ (K + δ) * n := by positivity
    dsimp [δ] at hwU hnonneg
    linarith only [hwU, hnonneg, hzN, mul_nonneg heps.le hnR.le]
  have hzw : ((z - w : ℕ) : ZMod e) = q := by
    rw [Nat.cast_sub hwz, hz, hwM, add_sub_cancel_left]
  have hrem : (K + δ) * n ≤ ((z - w : ℕ) : ℝ) := by
    rw [Nat.cast_sub hwz]
    dsimp [δ] at hwU ⊢
    have hnonneg := mul_nonneg heps.le hnR.le
    linarith only [hwU, hzN, hnonneg]
  simpa only [Nat.sub_add_cancel hwz] using (S n).add_mem (hqN _ hzw hrem) hw

/-- A saturated half support with an omitted target has at least `e-2`
doubled labels. A smaller stabilizer quotient would project the support to
strictly more than half the quotient. -/
theorem halfSupport_double_card {e : ℕ} [NeZero e] {C : Finset (ZMod e)} {b : ZMod e}
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C) :
    e - 2 ≤ (C + C).card := by
  classical
  let A : Fin 2 → Finset (ZMod e) := fun _ => C
  obtain ⟨d, hde, hd, _, _, hstep, hbound, hsize⟩ :=
    Shared.kneserZModQuotient e 2 A (by decide) (fun _ => ⟨0, hC₀⟩)
  have hmiss' : b ∉ OpenMathAgents.sumFinset A := by
    simpa only [Shared.sumFinset_two, A] using hmiss
  have hd₂ : d = e := by
    by_contra hne
    have hdlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos e) hde) hne
    have ho : Odd e := ⟨C.card, by omega⟩
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat ho hde
    have hbound' := hbound b hmiss'
    rw [Fin.sum_univ_two] at hbound'
    change (C.image (ZMod.cast : ZMod e → ZMod d)).card +
      (C.image (ZMod.cast : ZMod e → ZMod d)).card + 2 ≤ d + 2 at hbound'
    have hx : 2 * (C.image (ZMod.cast : ZMod e → ZMod d)).card + 1 ≤ d := by omega
    have h1 := Nat.mul_le_mul_right e hx
    have h2 := Nat.mul_le_mul_left 2 (hsize 0)
    have h3 := congrArg (· * d) hcard
    simp only [A, Nat.mul_assoc, Nat.add_mul, one_mul] at h1 h2 h3
    rw [Nat.mul_comm d e] at h1
    omega
  subst d
  have hp := (hstep 2 le_rfl (by decide)).2
  simp only [A, ZMod.cast_id', Finset.image_id, Fin.sum_univ_two, Shared.sumFinset_two,
    Nat.reduceSub] at hp
  omega

end Erdos361.T2
