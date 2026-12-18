module

public import Erdos361.UpperBound.General.HalfWord
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Paired-window rates for the R40 trim -/

@[expose] public section

open Filter Topology
open scoped BigOperators
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row16

/-- The numerator and denominator of the R40 paired rate. -/
def pairRateFraction (h : ℕ) : ℕ × ℕ :=
  match h with
  | 2 => (4, 7)
  | 3 => (1, 2)
  | 4 | 5 => (3, 7)
  | 6 | 7 => (1, 3)
  | 8 | 9 => (2, 7)
  | _ => (1, 1)

/-- The R40 bound for the mass of a pair, in units of one period. -/
noncomputable def pairRate (h : ℕ) : ℝ :=
  (pairRateFraction h).1 / ((pairRateFraction h).2 : ℝ)

private def pairSeats (e h : ℕ) : ℕ :=
  2 + (e - 2 - (if h % 2 = 0 then 1 else 0)) / h

private theorem pairSeatRatio {e h : ℕ} (he : 7 ≤ e) (hh₀ : 2 ≤ h) (hh₁ : h ≤ 9) :
    (pairSeats e h : ℝ) / e ≤ pairRate h := by
  have he' : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hden : (0 : ℝ) < (pairRateFraction h).2 := by
    interval_cases h <;> norm_num [pairRateFraction]
  have hnum : pairSeats e h * (pairRateFraction h).2 ≤ (pairRateFraction h).1 * e := by
    interval_cases h <;> norm_num [pairSeats, pairRateFraction] <;> omega
  exact (div_le_div_iff₀ he' hden).mpr (by exact_mod_cast hnum)

private theorem finite_pair_cap {S : AddSubmonoid ℕ} {n x U V h : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (h60 : 60 ∣ n)
    (hh : 2 ≤ h) (hh₁ : h ≤ 9) (hUV : U ≤ V)
    (hbudget : h * (U + V) + 1 ≤ n + x) :
    ((rowResidues S x U).card : ℝ) + ((rowResidues S x V).card : ℝ) ≤ pairRate h * x := by
  classical
  have hratio {e : ℕ} (he : 0 < e) (heN : ¬ e ∣ n) :
      (pairSeats e h : ℝ) / e ≤ pairRate h :=
    pairSeatRatio (A10.seven_le_of_not_dvd_sixty he fun hd => heN (hd.trans h60)) hh hh₁
  have hcountCap {e : ℕ} (he : 0 < e) (heN : ¬ e ∣ n)
      (hcount : ((rowResidues S x U).card + (rowResidues S x V).card) * e ≤ pairSeats e h * x) :
      ((rowResidues S x U).card : ℝ) + ((rowResidues S x V).card : ℝ) ≤ pairRate h * x := by
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
    have hcast : (((rowResidues S x U).card : ℝ) + ((rowResidues S x V).card : ℝ)) * e ≤
        (pairSeats e h : ℝ) * x := by exact_mod_cast hcount
    apply le_of_mul_le_mul_right _ he'
    exact hcast.trans (by
      rw [mul_assoc, mul_comm (x : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he').mp (hratio he heN)) (Nat.cast_nonneg _))
  by_cases hEven : h % 2 = 0
  · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hEven
    have hm₀ : 0 < m := by omega
    have hN := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans h60)
    obtain ⟨e, he, hex, heN, _, _, _, _, _, hR, hU, hV⟩ :=
      halfWordWindowCap hxS hx hn hm₀ hUV (by simpa only [← hm] using hbudget)
    have hfix : 1 ≤ halfWordFixedPointCorrection e n := by
      unfold halfWordFixedPointCorrection
      by_cases heOdd : Odd e <;> simp [heOdd, hN]
    have hR' : halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) ≤ pairSeats e h := by
      rw [← hm]
      unfold halfWordRankCap pairSeats
      rw [ite_eq_left hEven]
      exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
    apply hcountCap he heN
    have hUV' := Nat.add_le_add hU hV
    rw [← Nat.add_mul] at hUV'
    have h' := Nat.mul_le_mul_right e (hUV'.trans
      (Nat.mul_le_mul_right (x / e) (hR.trans hR')))
    rwa [Nat.mul_assoc, Nat.div_mul_cancel hex] at h'
  · let _ : NeZero x := ⟨hx.ne'⟩
    let t := Fin.append (fun _ : Fin h => U) (fun _ : Fin h => V)
    let F := fun i => rowResidues S x (t i)
    let i₀ : Fin h := ⟨0, by omega⟩
    let iu := Fin.castAdd h i₀
    let iv := Fin.natAdd h i₀
    have htotal : ∑ i, t i = h * (U + V) := by
      simp only [t, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.mul_add]
    have hmiss : (n : ZMod x) ∉ sumFinset F := Shared.wordOmission S n x _ t hn hxS hx
      (by rwa [htotal])
    obtain ⟨e, hex, he, hpre, _, _, hfull, hcard⟩ :=
      Shared.kneserZModQuotient x (h + h) F (by omega)
        (fun i => ⟨0, zero_mem_rowResidues S x (t i)⟩)
    let A := (rowResidues S x U).image (ZMod.cast : ZMod x → ZMod e)
    let B := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
    have heN : ¬ e ∣ n := by
      intro hd
      have hmod : ((n : ZMod x).cast : ZMod e) = 0 := by
        rw [ZMod.cast_natCast hex, (ZMod.natCast_eq_zero_iff n e).mpr hd]
      exact hmiss ((hpre _).mpr (hmod ▸ (mem_sumFinset_iff _ _).mpr
        ⟨fun _ => 0, fun i => by
          exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x (t i), ZMod.cast_zero⟩,
          by simp⟩))
    have hk : h * (A.card + B.card) + 2 ≤ e + (h + h) := by
      simpa only [A, B, t, F, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, ← Nat.mul_add] using
        hfull (n : ZMod x) hmiss
    have hR : A.card + B.card ≤ pairSeats e h := by
      by_cases hAB : A.card + B.card ≤ 2
      · exact hAB.trans (Nat.le_add_right _ _)
      unfold pairSeats
      rw [ite_eq_right hEven, Nat.sub_zero]
      have hR' : A.card + B.card - 2 ≤ (e - 2) / h := by
        apply (Nat.le_div_iff_mul_le (show 0 < h by omega)).mpr
        have hdiff : (A.card + B.card - 2) * h + (2 * h) = h * (A.card + B.card) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ A.card + B.card), Nat.mul_comm]
        omega
      omega
    have hU : (rowResidues S x U).card * e ≤ A.card * x := by
      simpa only [A, F, t, iu, Fin.append_left] using hcard iu
    have hV : (rowResidues S x V).card * e ≤ B.card * x := by
      simpa only [B, F, t, iv, Fin.append_right] using hcard iv
    apply hcountCap he heN
    rw [Nat.add_mul]
    exact (Nat.add_le_add hU hV).trans
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right x hR)

/-- Two windows whose repeated word fits the target budget obey the R40 paired rate.
The simultaneous trim covers budget equality and preserves the order of the windows. -/
theorem r40_pair_window {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v : ℝ} {y : ℕ → ℕ} {h : ℕ} (hP : StandingProfile l S P a)
    (hy : IsActualPeriod l S y Y) (h60 : ∀ᶠ n in l, 60 ∣ n)
    (hh₀ : 2 ≤ h) (hh₁ : h ≤ 9) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : (h : ℝ) * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ pairRate h * Y := by
  let t := Fin.append (fun _ : Fin h => u) (fun _ : Fin h => v)
  let i₀ : Fin h := ⟨0, by omega⟩
  let iu := Fin.castAdd h i₀
  let iv := Fin.natAdd h i₀
  have hiu : t iu = u := by simp only [t, iu, Fin.append_left]
  have hiv : t iv = v := by simp only [t, iv, Fin.append_right]
  have ht : ∀ i, 0 ≤ t i := fun i => by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simpa only [t, Fin.append_left] using hu
    · simpa only [t, Fin.append_right] using hu.trans huv
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have htot : ∑ i, t i = (h : ℝ) * (u + v) := by
    simp only [t, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  obtain ⟨T, _, _, hT, hmono, hmass⟩ := Shared.inwardTrim l S P y Y (fun n => n) 1 _ t
    hP.toIsProfile hy hone (add_pos zero_lt_one hy.pos) ht (htot ▸ hbudget)
  have hTeq {i j} (h : t i = t j) (n : ℕ) : T i n = T j n :=
    le_antisymm (hmono i j h.le n) (hmono j i h.ge n)
  have htop (n : ℕ) : (fun i => T i n) =
      Fin.append (fun _ : Fin h => T iu n) (fun _ : Fin h => T iv n) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j
    · rw [Fin.append_left]
      exact hTeq (by simp only [t, iu, Fin.append_left]) n
    · rw [Fin.append_right]
      exact hTeq (by simp only [t, iv, Fin.append_right]) n
  have hcalc : ∀ᶠ n in l,
      ((rowResidues (S n) (y n) (T iu n)).card : ℝ) / n +
      ((rowResidues (S n) (y n) (T iv n)).card : ℝ) / n ≤ pairRate h * ((y n : ℝ) / n) := by
    filter_upwards [hT, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hP.omits, h60] with n hn hnY hnPos hnO hn60
    have hyn : 0 < y n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hnPos
    have hUV := hmono iu iv (by rwa [hiu, hiv]) n
    have hword : h * (T iu n + T iv n) + 1 ≤ n + y n := by
      simpa only [htop n, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, ← Nat.mul_add] using hn
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (finite_pair_cap hnY hyn hnO hn60 hh₀ hh₁ hUV hword)
      (Nat.cast_nonneg n)
  have hlim := (hmass iu).add (hmass iv)
  rw [hiu, hiv] at hlim
  exact le_of_tendsto_of_tendsto hlim (hy.tendsto.const_mul (pairRate h)) hcalc

end Erdos361.Row16
