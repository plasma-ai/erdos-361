module

public import Erdos361.UpperBound.Anchors.A15.TripledProfile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Step-size tails from the windows of a saturated tripled pair -/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared

private def FilledRun (S : AddSubmonoid ℕ) (e : ℕ) (W : ℤ) (L : ℕ) : Prop :=
  ∀ g ≤ L, ∃ z ∈ S, (z : ℤ) = W + e * g

private theorem FilledRun.add {S : AddSubmonoid ℕ} {e L M : ℕ} {W V : ℤ}
    (hW : FilledRun S e W L) (hV : FilledRun S e V M) :
    FilledRun S e (W + V) (L + M) := by
  intro g hg
  obtain ⟨x, hx, hxe⟩ := hW (min g L) (min_le_right _ _)
  obtain ⟨y, hy, hye⟩ := hV (g - min g L) (by omega)
  refine ⟨x + y, S.add_mem hx hy, ?_⟩
  have hsplit : min g L + (g - min g L) = g := by omega
  have hsplit' : ((min g L : ℕ) : ℤ) + ((g - min g L : ℕ) : ℤ) = g := by exact_mod_cast hsplit
  push_cast
  linear_combination hxe + hye + (e : ℤ) * hsplit'

/-- Two last-window fibers with at most `D` holes between them give a full
step-size block of length `2*(x/e-D)-1`. The sign of the window start is
irrelevant, since every point produced comes from a sum in the semigroup. -/
theorem pair_block_of_holes {S : AddSubmonoid ℕ} {x e T V D : ℕ} {α β : ZMod e}
    (he : 0 < e) (hex : e ∣ x) (hD : D < x / e)
    (hholes : windowHoles S x e T α + windowHoles S x e V β ≤ D) :
    ∃ W : ℤ, (W : ZMod e) = α + β ∧
      W ≤ (T : ℤ) + V - 2 * x + e * (D + 2) ∧
      ∀ g ≤ 2 * (x / e - D - 1), ∃ z ∈ S, (z : ℤ) = W + e * g := by
  classical
  obtain ⟨w, hw⟩ := exists_windowStart he T x α
  obtain ⟨v, hv⟩ := exists_windowStart he V x β
  let φ := x / e
  let G (w : ℤ) := (Finset.range φ).filter (fun g : ℕ => ∃ z ∈ S, (z : ℤ) = w + e * g)
  have hG (w : ℤ) : G w ⊆ Finset.range φ := Finset.filter_subset _ _
  have hc {T : ℕ} {r : ZMod e} {w : ℤ}
      (hw : (w : ZMod e) = r ∧ (T : ℤ) - x < w ∧ w ≤ (T : ℤ) - x + e) :
      φ - (G w).card ≤ windowHoles S x e T r := by
    apply Nat.sub_le_sub_left ?_ _
    exact card_windowFiber_le he hex hw fun g hg hg' => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hg'⟩
  have hH : φ - (G w).card + (φ - (G v).card) ≤ D := (add_le_add (hc hw) (hc hv)).trans hholes
  refine ⟨w + v + e * D, ?_, ?_, ?_⟩
  · push_cast
    rw [hw.1, hv.1, ZMod.natCast_self, zero_mul, add_zero]
  · have he' : (0 : ℤ) ≤ e := by positivity
    nlinarith [hw.2.2, hv.2.2]
  · intro g hg
    obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := D + g) (hG w) (hG v)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨x', hx', hxe⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y', hy', hye⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨x' + y', S.add_mem hx' hy', ?_⟩
    have hsum : (i : ℤ) + j = (D : ℤ) + g := by exact_mod_cast hij
    push_cast
    linear_combination hxe + hye + (e : ℤ) * hsum

/-- The aggregate hole count is an upper bound for each occupied cross pair.
Strict excess over the tripled threshold makes it smaller than one fiber. -/
theorem tripled_pair_holes {S : AddSubmonoid ℕ} {x e T V k : ℕ} (hx : x ∈ S)
    (hx₀ : 0 < x) (he : 0 < e) (hex : e ∣ x) {rate : ℝ}
    (hrank : ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card +
      ((rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)).card = k)
    (hsmall : ((k : ℝ) - 1) ≤ rate * e)
    (hexcess : rate * x < ((rowResidues S x T).card : ℝ) + (rowResidues S x V).card) :
    ∃ D : ℕ, D < x / e ∧ (e : ℝ) * D < ((k : ℝ) - rate * e) * x ∧
      ∀ α ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e),
        ∀ β ∈ (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e),
          windowHoles S x e T α + windowHoles S x e V β ≤ D := by
  let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
  let D := (∑ α ∈ X, windowHoles S x e T α) + ∑ β ∈ Y, windowHoles S x e V β
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx₀
  have hφ : ((x / e : ℕ) : ℝ) = x / e := Nat.cast_div hex (by exact_mod_cast he.ne')
  have hD : (D : ℝ) = (k : ℝ) * ((x / e : ℕ) : ℝ) -
      ((rowResidues S x T).card + (rowResidues S x V).card) := by
    push_cast [D]
    rw [show X = (rowResidues S x T).image ZMod.cast from rfl,
      show Y = (rowResidues S x V).image ZMod.cast from rfl,
      sum_windowHoles hx hx₀ he hex, sum_windowHoles hx hx₀ he hex]
    have hr : (X.card : ℝ) + Y.card = k := by exact_mod_cast hrank
    rw [← hr]
    simp only [X, Y]
    ring
  have hem : (e : ℝ) * (x / (e : ℝ)) = x := mul_div_cancel₀ _ he'.ne'
  have hD' : (e : ℝ) * D < ((k : ℝ) - rate * e) * x := by
    have h := mul_lt_mul_of_pos_left hexcess he'
    rw [hD, hφ, mul_sub, mul_left_comm (e : ℝ), hem]
    nlinarith only [h]
  have hcap := mul_le_mul_of_nonneg_right (show (k : ℝ) - rate * e ≤ 1 by linarith) hx'.le
  have hDn : (D : ℝ) < ((x / e : ℕ) : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_left he').mp
    rw [hφ, hem]
    linarith only [hD', hcap]
  refine ⟨D, by exact_mod_cast hDn, hD', fun α hα β hβ => ?_⟩
  dsimp [D]
  exact add_le_add (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hβ)

/-- When the joined blocks cover a full period, a label of the repeated core
has every physical member above the shortened height. -/
theorem repeated_core_shortened_tail {S : AddSubmonoid ℕ} {x e T V D k : ℕ} (hx : x ∈ S)
    (he : 0 < e) (hex : e ∣ x) (hD : D < x / e) (hcover : x / e ≤ k * (2 * (x / e - D - 1)) + 1)
    {X Y : Finset (ZMod e)}
    (hholes : ∀ α ∈ X, ∀ β ∈ Y, windowHoles S x e T α + windowHoles S x e V β ≤ D)
    {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
    ∀ z : ℕ, (z : ZMod e) = r →
      (k : ℤ) * ((T : ℤ) + V - 2 * x + e * (D + 2)) ≤ z → z ∈ S := by
  classical
  let L := 2 * (x / e - D - 1)
  let B : ℤ := (T : ℤ) + V - 2 * x + e * (D + 2)
  have hrun (k : ℕ) (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ∃ W : ℤ, (W : ZMod e) = r ∧ W ≤ (k : ℤ) * B ∧ FilledRun S e W (k * L) := by
    induction k generalizing r with
    | zero =>
      have h : r = 0 := by simpa [sumFinset] using hr
      subst r
      exact ⟨0, by simp, by simp, fun g hg => ⟨0, S.zero_mem, by simp [show g = 0 by omega]⟩⟩
    | succ k ih =>
      have hsum : sumFinset (fun _ : Fin (k + 1) => X + Y) =
          X + Y + sumFinset (fun _ : Fin k => X + Y) := by
        change sumFinset (fun _ : Fin k => X + Y) + (X + Y) = _
        exact add_comm _ _
      rw [hsum] at hr
      obtain ⟨q, hq, p, hp, rfl⟩ := Finset.mem_add.mp hr
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hq
      obtain ⟨W, hW, hbound, hblock⟩ := pair_block_of_holes he hex hD (hholes α hα β hβ)
      obtain ⟨W', hW', hbound', hblock'⟩ := ih p hp
      refine ⟨W + W', by rw [Int.cast_add, hW, hW'], ?_, ?_⟩
      · push_cast
        linarith only [hbound, hbound']
      · rw [Nat.succ_mul, Nat.add_comm (k * L) L]
        exact FilledRun.add hblock hblock'
  obtain ⟨W, hW, hbound, hrun⟩ := hrun k r hr
  intro z hz hz'
  have hdiv : (e : ℤ) ∣ (z : ℤ) - W := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hz, hW]
  have hφ : 0 < x / e := by omega
  exact mem_of_run hx (Nat.mul_div_cancel' hex) hφ he
    (D := 0) (fun g hg => by simpa using hrun g (by dsimp [L]; omega))
    hdiv (by simpa using hbound.trans hz')


/-- Two occupied window fibers with fewer than one fiber of holes fill their
sum label at and above the sum of the two cutoffs. -/
theorem pair_tail_of_holes {S : AddSubmonoid ℕ} {x e T V : ℕ} (hx : x ∈ S)
    (he : 0 < e) (hex : e ∣ x) {α β : ZMod e}
    (hholes : windowHoles S x e T α + windowHoles S x e V β < x / e)
    {z : ℕ} (hz : (z : ZMod e) = α + β) (hle : T + V ≤ z) : z ∈ S := by
  classical
  obtain ⟨w, hw⟩ := exists_windowStart he T x α
  obtain ⟨v, hv⟩ := exists_windowStart he V x β
  let φ := x / e
  have hφ : 0 < φ := by omega
  have : NeZero φ := ⟨hφ.ne'⟩
  have hxf : (e : ℤ) * φ = x := by exact_mod_cast Nat.mul_div_cancel' hex
  have he' : (0 : ℤ) ≤ e := by positivity
  let G (w : ℤ) := (Finset.range φ).filter (fun g : ℕ => ∃ z ∈ S, (z : ℤ) = w + e * g)
  have hG (w : ℤ) : G w ⊆ Finset.range φ := Finset.filter_subset _ _
  have hc {T : ℕ} {r : ZMod e} {w : ℤ}
      (hw : (w : ZMod e) = r ∧ (T : ℤ) - x < w ∧ w ≤ (T : ℤ) - x + e) :
      φ - (G w).card ≤ windowHoles S x e T r := by
    apply Nat.sub_le_sub_left ?_ _
    exact card_windowFiber_le he hex hw fun g hg hg' => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hg'⟩
  have hc' (w : ℤ) : (G w).card ≤ φ := (Finset.card_le_card (hG w)).trans_eq (Finset.card_range φ)
  have hcard (w : ℤ) : ((G w).image (fun i : ℕ => (i : ZMod φ))).card = (G w).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    have h := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (hG w hi)),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (hG w hj))] at h
  have hd : (e : ℤ) ∣ (z : ℤ) - (w + v) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Int.cast_add, hz, hw.1, hv.1]
  obtain ⟨q, hq⟩ := hd
  have hp : Fintype.card (ZMod φ) <
      ((G w).image (fun i : ℕ => (i : ZMod φ))).card + ((G v).image (fun i : ℕ => (i : ZMod φ))).card := by
    rw [hcard, hcard, ZMod.card]
    have h := add_le_add (hc hw) (hc hv)
    omega
  obtain ⟨i', hi', j', hj', hsum⟩ := exists_add_eq_of_card_lt hp (q : ZMod φ)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hi'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
  obtain ⟨p, hpS, hpe⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨r, hrS, hre⟩ := (Finset.mem_filter.mp hj).2
  have hcut (w : ℤ) (g : ℕ) (hg : g ∈ G w) {T : ℕ} (hw : w ≤ (T : ℤ) - x + e) :
      w + e * g ≤ T := by
    have hg' : (g : ℤ) + 1 ≤ φ := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp (hG w hg))
    have h := mul_le_mul_of_nonneg_left hg' he'
    linarith only [hw, h, hxf]
  have hle' : p + r ≤ z := by
    have h₁ := hcut w i hi hw.2.2
    have h₂ := hcut v j hj hv.2.2
    have h := (show (T : ℤ) + V ≤ z by exact_mod_cast hle)
    have hpr : (p : ℤ) + r ≤ z := by linarith only [h₁, h₂, h, hpe, hre]
    exact_mod_cast hpr
  have hdiff : (φ : ℤ) ∣ q - ((i : ℤ) + j) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
    exact hsum
  obtain ⟨k, hk⟩ := hdiff
  have hmod : (z : ZMod x) = (p + r : ℕ) := by
    have hdiv : (x : ℤ) ∣ (z : ℤ) - ((p + r : ℕ) : ℤ) := by
      refine ⟨k, ?_⟩
      push_cast
      linear_combination hq - hpe - hre + (e : ℤ) * hk + k * hxf
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((p + r : ℕ) : ℤ) (z : ℤ) x).mpr hdiv
    simpa only [Int.cast_natCast] using h.symm
  exact padding S x (p + r) z hx (S.add_mem hpS hrS) hle' hmod

/-- Above the sum of the unshortened heights, every label of a repeated core
has a physical tail. The term `k*e` pays for choosing congruent endpoints. -/
theorem repeated_core_tail {S : AddSubmonoid ℕ} {x e T V k : ℕ} (hx : x ∈ S)
    (he : 0 < e) (hex : e ∣ x) (hk : 0 < k) {X Y : Finset (ZMod e)}
    (hholes : ∀ α ∈ X, ∀ β ∈ Y, windowHoles S x e T α + windowHoles S x e V β < x / e)
    {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
    ∀ z : ℕ, (z : ZMod e) = r → k * (T + V + e) ≤ z → z ∈ S := by
  classical
  have hpos : NeZero e := ⟨he.ne'⟩
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    have hsum : sumFinset (fun _ : Fin (k + 1) => X + Y) = X + Y + sumFinset (fun _ : Fin k => X + Y) := by
      change sumFinset (fun _ : Fin k => X + Y) + (X + Y) = _
      exact add_comm _ _
    rw [hsum] at hr
    obtain ⟨q, hq, p, hp, rfl⟩ := Finset.mem_add.mp hr
    obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hq
    intro z hz hle
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have hp' : p = 0 := by simpa [sumFinset] using hp
      subst p
      rw [add_zero] at hz
      exact pair_tail_of_holes hx he hex (hholes α hα β hβ) hz (by omega)
    · let z₀ := T + V + (α + β - ((T + V : ℕ) : ZMod e)).val
      have hz₀ : (z₀ : ZMod e) = α + β := by simp [z₀]
      have hz₀' : z₀ ≤ T + V + e := by
        have := (α + β - ((T + V : ℕ) : ZMod e)).val_lt
        dsimp [z₀]
        omega
      have hsplit : z₀ ≤ z := by
        rw [Nat.succ_mul] at hle
        omega
      have hz₁ : ((z - z₀ : ℕ) : ZMod e) = p := by rw [Nat.cast_sub hsplit, hz, hz₀, add_sub_cancel_left]
      have hpart : k * (T + V + e) ≤ z - z₀ := by
        rw [Nat.succ_mul] at hle
        omega
      have hsum' : z₀ + (z - z₀) = z := Nat.add_sub_of_le hsplit
      rw [← hsum']
      exact S.add_mem (pair_tail_of_holes hx he hex (hholes α hα β hβ) hz₀ (by dsimp [z₀]; omega))
        (ih hk' hp _ hz₁ hpart)

end Erdos361.A15
