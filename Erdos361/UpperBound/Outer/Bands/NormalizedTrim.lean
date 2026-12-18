module

public import Erdos361.UpperBound.Outer.Bands.TrimArithmetic
public import Erdos361.UpperBound.Outer.Bands.TrimWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lev compression and the reserve alternative in bands 18 and above -/

@[expose] public section

namespace Erdos361

/-- Moving the normalized spread upwards cannot worsen the arity test on
the available interval of spreads. -/
theorem levTrim_arity_bound {a b s t v : ℝ} {κ : ℕ}
    (ha : 0 ≤ a) (hb : b ≤ s) (hv : 0 < v) (hvt : v ≤ t) (ht : t ≤ b-a)
    (hκ : (κ : ℝ)*t ≤ b-a) :
    2*((κ : ℝ)+1)*((a+b+t)/2) ≤ ((s+v)^2-a^2)/v := by
  have ht0 := hv.trans_le hvt
  have hbt : 0 ≤ b-a := by linarith
  have hst : 0 ≤ s-a := by linarith
  have hu : 0 ≤ a+b+t := by linarith
  have h₁ : ((κ : ℝ)+1)*(a+b+t) ≤ ((b+t)^2-a^2)/t := by
    rw [le_div_iff₀ ht0, mul_right_comm]
    have h := mul_le_mul_of_nonneg_right (show ((κ : ℝ)+1)*t ≤ b-a+t by linarith) hu
    nlinarith
  have hsq : (b+t)^2 ≤ (s+t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hm : ((s+t)^2-a^2)/t ≤ ((s+v)^2-a^2)/v := by
    rw [div_le_div_iff₀ ht0 hv]
    have hp : t*v ≤ (s-a)^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) hv.le hst
    have hfac : 0 ≤ s^2-a^2-t*v := by nlinarith [mul_nonneg ha hst]
    nlinarith [mul_nonneg (sub_nonneg.mpr hvt) hfac]
  have h₂ := div_le_div_of_nonneg_right (sub_le_sub_right hsq (a^2)) ht0.le
  linarith [h₁.trans (h₂.trans hm)]

/-- The ordinary compression allowance follows from the Lev parameter inequalities. -/
theorem levTrim_compression_allowance {a b t : ℝ} {κ : ℕ} (hκ : 1 ≤ κ)
    (hκhi : b-a ≤ ((κ : ℝ)+1)*t) :
    (κ : ℝ)*(2*(b-a)-((κ : ℝ)+1)*t) ≤ ((κ : ℝ)+1)*(b-a-t) := by
  have hk : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hκhi)]

/-- Given the refined quadratic inequality, a normalized Lev block either
strictly contains the target at a compatible arity or has an integer reserve
interval of width greater than the least element. -/
theorem levTrim_normalized {k d κ : ℕ} {a b m s : ℝ} (hk : 18 ≤ k)
    (hs : 1/((k : ℝ)+1) ≤ s) (hs' : s ≤ 1/(k : ℝ)) (ha : 0 ≤ a)
    (haB : bandBase k s ≤ a) (hm : bandBase k s < m) (hb : b ≤ s) (hd : 1 ≤ d)
    (hκ : 1 ≤ κ) (hκlo : (κ : ℝ)*((d : ℝ)*m) ≤ b-a) (hκhi : b-a ≤ ((κ : ℝ)+1)*(d*m))
    (htrim : let θ : ℝ := if k < 28 then 3/2 else 1
      s^2-(1+s)*bandBase k s+θ*a*bandBase k s ≤ a^2) (r : ℕ) :
    let Γ := (κ : ℝ)*(2*(b-a)-((κ : ℝ)+1)*(d*m))
    (∃ H : ℕ, 2*κ ≤ H ∧ H ≡ r [MOD d] ∧ (H : ℝ)*a+Γ < 1 ∧ 1 < (H : ℝ)*b-Γ) ∨
    (d = 1 ∧ ∃ H : ℕ, 2*κ ≤ H ∧ (H : ℝ)*a+Γ < 1 ∧ a < (H : ℝ)*(b-a)-2*Γ) := by
  intro Γ
  let B := bandBase k s
  let t := (d : ℝ)*m
  let u := (a+b+t)/2
  let l := (a+b-t)/2
  let θ : ℝ := if k < 28 then 3/2 else 1
  have hθ : 1 ≤ θ := by dsimp [θ]; split_ifs <;> norm_num
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs11 : s ≤ 1/11 := hs'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hB₀ : bandBaseline k ≤ B := le_max_left _ _
  have hB : 0 < B := (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le hB₀
  have hm0 : 0 < m := hB.trans hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκR : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht : t ≤ b-a := (le_mul_of_one_le_left ht0.le hκR).trans hκlo
  have htB : B ≤ t := hm.le.trans (le_mul_of_one_le_left hm0.le hdR)
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu : u ≤ s := by dsimp [u]; linarith
  have hw : (d : ℝ)*B < u-l := by
    have h := mul_lt_mul_of_pos_left hm (show (0 : ℝ) < d by positivity)
    dsimp [t, u, l]
    linarith
  have hcompress (harity : 2*((κ : ℝ)+1)*u ≤ 1) :
      2*(κ : ℝ)*u ≤ 1 ∧ 2*Γ*u ≤ b-a-t := by
    have hallow := levTrim_compression_allowance (a := a) (b := b) hκ hκhi
    have h₁ := mul_le_mul_of_nonneg_right hallow (show 0 ≤ 2*u by positivity)
    have h₂ := mul_le_mul_of_nonneg_right harity (sub_nonneg.mpr ht)
    exact ⟨by linarith, by nlinarith⟩
  have hwindow (hwin : 2*(κ : ℝ)*u ≤ 1 ∧ 2*Γ*u ≤ b-a-t) :
      ∃ H : ℕ, 2*κ ≤ H ∧ H ≡ r [MOD d] ∧ (H : ℝ)*a+Γ < 1 ∧ 1 < (H : ℝ)*b-Γ := by
    obtain ⟨H, _, hmod, hl, hr⟩ := exists_recip_in_compressedBandWindow (Nat.pos_of_ne_zero (by omega))
      hu0 hu hw r
    obtain ⟨hκH, hL, hU⟩ := lev_straddle_of_compressedWindow hu0 (sub_nonneg.mpr ht) hwin.1 hwin.2 hl hr
    exact ⟨H, hκH, hmod, hL, hU⟩
  by_cases harity : 2*((κ : ℝ)+1)*u ≤ 1
  · exact Or.inl (hwindow (hcompress harity))
  have hX : 1 < 2*((κ : ℝ)+1)*u := lt_of_not_ge harity
  have hold : a^2 < (s+B)^2-B := by
    by_contra! hl
    have hbound := levTrim_arity_bound ha hb hB htB ht hκlo
    have hq : ((s+B)^2-a^2)/B ≤ 1 := (div_le_iff₀ hB).2 (by linarith)
    exact harity (hbound.trans hq)
  have hratio := band_sq_div_base_le (by omega : 2 ≤ k) hs hs'
  have hratio₀ : s^2/B ≤ 49/39 := hratio.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((k : ℝ)-11)])
  have ht₂ : t < 2*B := by
    by_contra! h
    have hbound := levTrim_arity_bound ha hb (show 0 < 2*B by positivity) h ht hκlo
    have hBsq : B ≤ s^2 := bandBase_le_sq (by omega) hs hs'
    have hB₁ : B ≤ 1/121 := hBsq.trans
      (pow_le_pow_left₀ hs0.le hs11 2 |>.trans (by norm_num))
    have hrat : s^2/(2*B) ≤ (49/39)/2 := by
      rw [mul_comm (2 : ℝ) B, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hratio₀ (by norm_num)
    have hcalc : ((s+2*B)^2-a^2)/(2*B) ≤ s^2/(2*B)+2*s+2*B := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*B by positivity)
      field_simp
      nlinarith
    exact harity (hbound.trans (hcalc.trans (by linarith)))
  have hd₁ : d = 1 := by
    by_contra hd₁
    have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have := mul_le_mul_of_nonneg_right hd₂ hm0.le
    dsimp [t] at ht₂
    linarith
  rcases le_or_gt (b-a) a with hwidth | hwidth
  · have hnum := levTrim_smallWidth_numeric (by omega : 11 ≤ k) hs0.le hs' hB hratio
    exact Or.inl (hwindow (levTrim_smallWidth ha hb ht0 htB hB ht hwidth hκ hκlo hκhi hs0.le hs11 hnum))
  · refine Or.inr ⟨hd₁, ?_⟩
    have hcost := levTrim_reserve_cost hk (hB₀.trans hm.le) (hu.trans hs') hX
      (hold.le.trans (band_oldTrim_sq_le (by omega) hs hs'))
    have ht₁ : t = m := by simp [t, hd₁]
    change (κ : ℝ)*t ≤ b-a at hκlo
    change b-a ≤ ((κ : ℝ)+1)*t at hκhi
    rw [ht₁] at ht ht₂ hκlo hκhi
    change ∃ H : ℕ, 2*κ ≤ H ∧ (H : ℝ)*a+Γ < 1 ∧ a < (H : ℝ)*(b-a)-2*Γ
    simpa [Γ, hd₁] using
      levTrim_reserveInterval ha haB hB hm ht₂.le hb hwidth ht hθ hκlo hκhi hcost htrim

end Erdos361
