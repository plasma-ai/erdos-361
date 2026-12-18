module

public import Erdos361.Exact.ThirdJoinData
import Erdos361.UpperBound.Rows.Row16.G15RankLarge
import Erdos361.UpperBound.Rows.Row16.G15ShiftedLarge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Saturated orders at least eleven on the late order-seven interval -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row16
open Certificates.Row16R40Envelope (occupancy)

/-- Beyond seventeen, the two-label rank bound alone suffices after the early cap. -/
private theorem third_join_occupancy {e : ℕ} (he : 19 ≤ e) (ho : Odd e) :
    7 * occupancy e 60 ((e + 1) / 2) 2 ≤ 2 * e := by
  rcases le_or_gt 43 e with h | h
  · exact g15_rank_occupancy_large h ho
  obtain ⟨k, rfl⟩ := ho
  have hl : 9 ≤ k := by omega
  have hu : k ≤ 20 := by omega
  interval_cases k <;> decide

/-- The three-label bound handles orders eleven and seventeen. Thirteen
also needs the one- and two-label caps at the seventh and quarter cuts. -/
private theorem third_join_integral {e : ℕ} {a s ell L R H : ℝ} (he : 11 ≤ e) (ho : Odd e)
    (hen : ¬ e ∣ 60) (hs : 256 / 825 ≤ s)
    (hl : 2 * s - 3 * a / 4 ≤ ell) (hl' : 2 * s - 3 * (4 * s - 1) / 13 ≤ ell)
    (hu : ell ≤ 2 * s) (hL : a ≤ L) (ha : a ≤ R) (hR : 2 * ell - 1 ≤ R)
    (h₁₃ : e = 13 → ell / 7 ≤ L ∧ ell / 4 ≤ R)
    (hH : R ≤ H) (hH' : ell / 3 ≤ H) (hH'' : H ≤ ell / 2) :
    let k₁ := occupancy e 60 ((e + 1) / 2) 1
    let k₂ := occupancy e 60 ((e + 1) / 2) 2
    let k₃ := min k₂ (max 2 (occupancy e 60 ((e + 1) / 2) 3))
    L - a + 2 * (R - L) + k₃ * (H - R) + k₂ * (ell / 2 - H) +
      k₁ * (s - ell / 2) < (e : ℝ) * ((2 * s - 1 / 6) / 7) := by
  rcases show e = 11 ∨ e = 13 ∨ e = 17 ∨ 19 ≤ e by
      have hne : e ≠ 15 := fun h => hen (h ▸ (by decide : 15 ∣ 60))
      obtain ⟨w, hw⟩ := ho
      omega with rfl | rfl | rfl | he'
  · norm_num [show occupancy 11 60 6 1 = 6 by decide,
      show occupancy 11 60 6 2 = 3 by decide, show occupancy 11 60 6 3 = 2 by decide]
    linarith
  · obtain ⟨h₇, h₄⟩ := h₁₃ rfl
    norm_num [show occupancy 13 60 7 1 = 7 by decide,
      show occupancy 13 60 7 2 = 4 by decide, show occupancy 13 60 7 3 = 3 by decide]
    linarith
  · norm_num [show occupancy 17 60 9 1 = 9 by decide,
      show occupancy 17 60 9 2 = 5 by decide, show occupancy 17 60 9 3 = 3 by decide]
    linarith
  let k₁ := occupancy e 60 ((e + 1) / 2) 1
  let k₂ := occupancy e 60 ((e + 1) / 2) 2
  let k₃ := min k₂ (max 2 (occupancy e 60 ((e + 1) / 2) 3))
  have heR : (19 : ℝ) ≤ e := by exact_mod_cast he'
  have hk₀ : (2 : ℝ) ≤ (2 / 19) * e := by linarith
  have hk₁ : (k₁ : ℝ) ≤ (10 / 19) * e := by
    have h : 19 * k₁ ≤ 10 * e := by
      have := shifted_occupancy_one e
      dsimp only [k₁]
      omega
    have h' : (19 : ℝ) * k₁ ≤ 10 * e := by exact_mod_cast h
    linarith
  have hk₂ : (k₂ : ℝ) ≤ (2 / 7) * e := by
    have h : (7 : ℝ) * k₂ ≤ 2 * e := by exact_mod_cast third_join_occupancy he' ho
    linarith
  have hk₃ : (k₃ : ℝ) ≤ (2 / 7) * e := (Nat.cast_le.mpr (min_le_left _ _)).trans hk₂
  have h₀ := mul_le_mul_of_nonneg_right hk₀ (sub_nonneg.mpr ha)
  have h₁ := mul_le_mul_of_nonneg_right hk₁ (show 0 ≤ s - ell / 2 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hk₂ (sub_nonneg.mpr hH'')
  have h₃ := mul_le_mul_of_nonneg_right hk₃ (sub_nonneg.mpr hH)
  have hstrict : 2 / 19 * (R - a) + 2 / 7 * (ell / 2 - R) +
      10 / 19 * (s - ell / 2) < (2 * s - 1 / 6) / 7 := by linarith only [hl, hl', hs, hR]
  have h := mul_lt_mul_of_pos_left hstrict (show (0 : ℝ) < e by linarith)
  dsimp only
  nlinarith only [h₀, h₁, h₂, h₃, h, hL]

/-- The shifted tails of a saturated pair force mass strictly below the
order-seven bound for every odd quotient of order at least eleven. -/
theorem third_join_big {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} (D : SevenLateData U S P a s)
    (he : 11 ≤ e) (ho : Odd e) (hen : ¬ e ∣ 60) (hc : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (sevenLateHeight a s)) : False := by
  classical
  let ell := 1 - sevenLateHeight a s
  have hl : 2 * s - 3 * a / 4 ≤ ell := by
    unfold ell sevenLateHeight
    linarith only [min_le_left (3 * a / 4) (max 0 (4 * s - 1 - 5 * a / 2))]
  have hl' : 2 * s - 3 * (4 * s - 1) / 13 ≤ ell := by
    unfold ell sevenLateHeight
    have h : min (3 * a / 4) (max 0 (4 * s - 1 - 5 * a / 2)) ≤ 3 * (4 * s - 1) / 13 := by
      rcases le_total a (4 * (4 * s - 1) / 13) with h | h
      · exact min_le_of_left_le (by linarith)
      · exact min_le_of_right_le (max_le (by linarith [D.hl]) (by linarith))
    linarith only [h]
  have hu : ell ≤ 2 * s := by
    unfold ell sevenLateHeight
    have h : 0 ≤ min (3 * a / 4) (max 0 (4 * s - 1 - 5 * a / 2)) :=
      le_min (by linarith [D.ha]) (le_max_left _ _)
    linarith only [h]
  have ha : a < 2 * ell - 1 := by
    rcases le_total a (1 / 8) with h | h
    · linarith only [hl', D.hl, h]
    unfold ell sevenLateHeight
    rw [max_eq_left (by linarith only [D.hu, h]), min_eq_right (by linarith only [h])]
    linarith only [D.hl, D.hb]
  have htail' (c : ZMod e) (hc' : c ∈ C) : LabelTail U S e c (1 - ell) := by
    simpa only [ell, sub_sub_cancel] using htail c hc'
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ := g15_shifted_label_widths D.hP
    (D.hS.mono fun _ hn => hn.1) (by omega) (by linarith [D.hl] : 0 ≤ s)
    (by linarith only [hu, D.hu]) ha htgt hc hcard hmiss htail'
  let L := if e = 13 then max a (ell / 7) else a
  let R := if e = 13 then max (2 * ell - 1) (ell / 4) else 2 * ell - 1
  let H := max R (ell / 3)
  have hL : a ≤ L := by
    unfold L
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hR : 2 * ell - 1 ≤ R := by
    unfold R
    split
    · exact le_max_left _ _
    · exact le_rfl
  have h₁₃ (h : e = 13) : ell / 7 ≤ L ∧ ell / 4 ≤ R := by
    simp only [L, R, ite_eq_left h]
    exact ⟨le_max_right _ _, le_max_right _ _⟩
  have hLR : L ≤ R := by
    apply le_trans _ hR
    unfold L
    split
    · exact max_le ha.le (by linarith only [hl', D.hl])
    · exact ha.le
  have hH : R ≤ H := le_max_left _ _
  have hH' : ell / 3 ≤ H := le_max_right _ _
  have hH'' : H ≤ ell / 2 := by
    apply max_le _ (by linarith only [hl', D.hl])
    unfold R
    split
    · exact max_le (by linarith only [hu, D.hu]) (by linarith only [hl', D.hl])
    · linarith only [hu, D.hu]
  have hLcap : (V.filter fun r => z r < L).card ≤ 1 := by
    have h : (V.filter fun r => z r < a).card ≤ 1 := by
      rw [Finset.filter_eq_empty_iff.mpr fun r hr => (hz r hr).not_gt, Finset.card_empty]
      decide
    by_cases heq : e = 13
    · rw [show L = max a (ell / 7) from ite_eq_left heq]
      rcases le_total a (ell / 7) with hle | hle
      · rw [max_eq_right hle]
        exact (hcap 7 (ell / 7) (by decide) (by norm_num; linarith)).trans (by rw [heq]; decide)
      · rwa [max_eq_left hle]
    · rwa [show L = a from ite_eq_right heq]
  have hRcap : (V.filter fun r => z r < R).card ≤ 2 := by
    by_cases heq : e = 13
    · rw [show R = max (2 * ell - 1) (ell / 4) from ite_eq_left heq]
      rcases le_total (2 * ell - 1) (ell / 4) with hle | hle
      · rw [max_eq_right hle]
        exact (hcap 4 (ell / 4) (by decide) (by norm_num; linarith)).trans (by rw [heq]; decide)
      · rwa [max_eq_left hle]
    · rwa [show R = 2 * ell - 1 from ite_eq_right heq]
  let k₁ := occupancy e 60 ((e + 1) / 2) 1
  let k₂ := occupancy e 60 ((e + 1) / 2) 2
  let k₃ := min k₂ (max 2 (occupancy e 60 ((e + 1) / 2) 3))
  let w (r : ZMod e) := z r - a
  have hw (r : ZMod e) (hr : r ∈ V) : 0 ≤ w r := sub_nonneg.mpr (hz r hr)
  let cut : ℕ → ℝ
    | 0 => 0
    | 1 => L - a
    | 2 => R - a
    | 3 => H - a
    | 4 => ell / 2 - a
    | _ => s - a
  let cap : ℕ → ℕ
    | 0 => 1
    | 1 => 2
    | 2 => k₃
    | 3 => k₂
    | _ => k₁
  have hmono : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro j
    match j with
    | 0 => exact sub_nonneg.mpr hL
    | 1 => exact sub_le_sub_right hLR _
    | 2 => exact sub_le_sub_right hH _
    | 3 => exact sub_le_sub_right hH'' _
    | 4 => exact sub_le_sub_right (by linarith only [hu] : ell / 2 ≤ s) _
    | j + 5 => exact le_rfl
  have hshift (t : ℝ) : (V.filter fun r => w r < t - a) = V.filter (fun r => z r < t) := by
    ext r
    simp only [Finset.mem_filter, w, sub_lt_sub_iff_right]
  have hbound (j : ℕ) (hj : j < 5) : (V.filter fun r => w r < cut (j + 1)).card ≤ cap j := by
    interval_cases j
    · simpa only [cut, cap, hshift] using hLcap
    · simpa only [cut, cap, hshift] using hRcap
    · simp only [cut, cap, hshift]
      refine le_min (hcap 2 H (by decide) (by norm_num; linarith only [hH''])) ?_
      rcases le_total R (ell / 3) with h | h
      · rw [show H = ell / 3 from max_eq_right h]
        exact (hcap 3 (ell / 3) (by decide) (by norm_num; linarith)).trans (le_max_right _ _)
      · rw [show H = R from max_eq_left h]
        exact hRcap.trans (le_max_left _ _)
    · simp only [cut, cap, hshift]
      exact hcap 2 (ell / 2) (by decide) (by norm_num; linarith)
    · simp only [cut, cap, hshift]
      exact hcap 1 s (by decide) (by norm_num; linarith only [hl', D.hl])
  have hrect := width_le_cutoffRectangles V w cut 5 hmono rfl hw cap hbound
  have hEq : (∑ r ∈ V, max 0 (cut 5 - w r)) = ∑ r ∈ V, max 0 (s - z r) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [show cut 5 - w r = s - z r by
      change (s - a) - (z r - a) = s - z r
      ring]
  rw [hEq] at hrect
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cut, cap, zero_add, sub_zero,
    sub_sub_sub_cancel_right, Nat.cast_ofNat, Nat.cast_one, one_mul] at hrect
  rw [D.hm] at hmass
  exact (third_join_integral he ho hen D.hl hl hl' hu hL (ha.le.trans hR) hR h₁₃ hH hH'
    hH'').not_ge (hmass.trans hrect)

end Erdos361.Reciprocal
