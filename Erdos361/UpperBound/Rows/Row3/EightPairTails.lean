module

public import Erdos361.UpperBound.Rows.Row3.EightDense
public import Erdos361.UpperBound.Rows.Row20.ShortTripledEightTails
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the finite four-slot split at order eight -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row3

open Shared A15

private theorem pair_representative_of_holes {S : AddSubmonoid ℕ} {x e T V : ℕ}
    (he : 0 < e) (hex : e ∣ x) {α β : ZMod e}
    (hholes : windowHoles S x e T α + windowHoles S x e V β < x / e)
    {z : ℕ} (hz : (z : ZMod e) = α + β) :
    ∃ w ∈ S, w ≤ T + V ∧ (z : ZMod x) = (w : ZMod x) := by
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
  refine ⟨p + r, S.add_mem hpS hrS, ?_, hmod⟩
  have h₁ := hcut w i hi hw.2.2
  have h₂ := hcut v j hj hv.2.2
  exact_mod_cast (show (p : ℤ) + r ≤ (T : ℤ) + V by linarith only [h₁, h₂, hpe, hre])

private theorem orderEight_hole_budget {S : AddSubmonoid ℕ} {x T V : ℕ} (hx : x ∈ S) (hx₀ : 0 < x)
    (hdiv : 8 ∣ x) {Y : Finset (ZMod 8)}
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (500 : ℝ) * ((windowHoles S x 8 T 0 : ℝ) + (∑ r ∈ Y, windowHoles S x 8 V r : ℕ)) <
      (500 * (1 + (Y.card : ℝ)) - 1432) * ((x / 8 : ℕ) : ℝ) := by
  have hLeft := sum_windowHoles (T := T) hx hx₀ (by decide : 0 < 8) hdiv
  have hRight := sum_windowHoles (T := V) hx hx₀ (by decide : 0 < 8) hdiv
  rw [hX, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hLeft
  rw [hY] at hRight
  have hdiv' : (8 : ℝ) * ((x / 8 : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [Nat.cast_sum]
  nlinarith only [hLeft, hRight, hdiv', hex]

private theorem mixed_odd_forces_height {S : AddSubmonoid ℕ} {n x T V : ℕ} {r : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hb : (n : ZMod 8) = 4)
    (hr : r ∈ (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8)) (hword : (4 : ZMod 8) * r = 4)
    (hholes : windowHoles S x 8 T 0 + windowHoles S x 8 V r < x / 8) : n + x ≤ T + 4 * V := by
  by_contra! hle
  obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hr
  obtain ⟨z, hzS, hzV, rfl⟩ := Row20.exists_row_member hq
  rw [ZMod.cast_natCast hdiv] at hqr
  have : NeZero x := ⟨hx₀.ne'⟩
  let q : ZMod x := (n : ZMod x) - 3 * (z : ZMod x)
  have hq : (q.val : ZMod x) = q := ZMod.natCast_zmod_val q
  have hq8 : (q.val : ZMod 8) = (0 : ZMod 8) + r := by
    rw [← ZMod.cast_natCast hdiv, hq]
    change ZMod.castHom hdiv (ZMod 8) ((n : ZMod x) - (3 : ℕ) * (z : ZMod x)) = _
    simp only [map_sub, map_mul, map_natCast]
    rw [hb, hqr, ← hword]
    ring
  obtain ⟨w, hwS, hw, hqW⟩ := pair_representative_of_holes (by decide : 0 < 8) hdiv hholes hq8
  have hM : w + 3 * z ∈ S := S.add_mem hwS (by simpa [nsmul_eq_mul] using nsmul_mem hzS 3)
  have hres : ((w + 3 * z : ℕ) : ZMod x) = n := by
    push_cast
    rw [← hqW, hq]
    dsimp [q]
    ring
  have hle' : w + 3 * z ≤ n := by
    by_contra! hbad
    have hcast : ((w + 3 * z - n : ℕ) : ZMod x) = 0 := by rw [Nat.cast_sub hbad.le, hres, sub_self]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hpos : 0 < w + 3 * z - n := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  exact hom (padding S x (w + 3 * z) n hx hM hle' hres.symm)

/-- Four slots give a complete zero tail, a dense doubled support, or thin zero fibers.
In the last case the mixed word pays at least `n + x`. -/
theorem orderEight_four_slots_tails {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x)
    (hb : (n : ZMod 8) = 4) (hTV : T ≤ V)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = {0, r, s})
    (hne : r ≠ s) (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (∀ z : ℕ, T + V ≤ z → (z : ZMod 8) = 0 → z ∈ S) ∨
      (∀ z : ℕ, 2 * V ≤ z → (z : ZMod 8) ∈ ({0, r, s} : Finset (ZMod 8)) + {0, r, s} → z ∈ S) ∨
      Row20.EightThinZero S n x T V r s ∧ n + x ≤ T + 4 * V ∧
        x / 8 ≤ 2 * windowHoles S x 8 V 0 := by
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact (by decide : (0 : ZMod 8) ≠ 4) hr
  have hs₀ : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (by decide : (0 : ZMod 8) ≠ 4) hs
  let φ := x / 8
  let c := windowHoles S x 8 T 0
  let d := windowHoles S x 8 V 0
  let f := windowHoles S x 8 V r
  let g := windowHoles S x 8 V s
  have hcard : ({0, r, s} : Finset (ZMod 8)).card = 3 := by simp [Ne.symm hr₀, Ne.symm hs₀, hne]
  have hsum : (∑ q ∈ ({0, r, s} : Finset (ZMod 8)), windowHoles S x 8 V q) = d + f + g := by
    simp [d, f, g, Ne.symm hr₀, Ne.symm hs₀, hne, add_assoc]
  have hD := orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard, hsum] at hD
  norm_num at hD
  have hDN : 500 * (c + (d + f + g)) < 568 * φ := by exact_mod_cast hD
  have hD' : 500 * (c + d + f + g) < 568 * φ := by simpa only [add_assoc] using hDN
  by_cases hall : 2 * d < φ ∧ 2 * f < φ ∧ 2 * g < φ
  · refine Or.inr (Or.inl fun z hz hzr => eight_double_tail_of_dense hx hdiv ?_ hzr hz)
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  have hthin : φ ≤ 2 * d ∨ φ ≤ 2 * f ∨ φ ≤ 2 * g := by omega
  have hmix : c + f < φ ∨ c + g < φ := by omega
  have hcut : n + x ≤ T + 4 * V := by
    rcases hmix with h | h
    · exact mixed_odd_forces_height (T := T) hom hx hx₀ hdiv hb (by rw [hY]; simp) hr h
    · exact mixed_odd_forces_height (T := T) hom hx hx₀ hdiv hb (by rw [hY]; simp) hs h
  by_cases hc : c + c < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hc (by simpa using hzr) (by omega)
  by_cases hcd : c + d < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hcd (by simpa using hzr) (by omega)
  have hd : φ ≤ 2 * d := by omega
  have hcount := sum_card_windowFiber (T := T) hx hx₀ hdiv
  rw [hX, Finset.sum_singleton] at hcount
  have hcCount : c + (rowResidues S x T).card = φ := by
    have hle := card_windowFiber_le_div (S := S) (by decide : 0 < 8) hdiv T (0 : ZMod 8)
    dsimp [c, windowHoles, φ]
    omega
  exact Or.inr (Or.inr ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, hcut, hd⟩)

end Erdos361.Row3
