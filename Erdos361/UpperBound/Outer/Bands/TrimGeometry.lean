module

public import Erdos361.UpperBound.Outer.Bands.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized Lev trim geometry

A block of small diameter admits the compressed interval. In the large-width
case a Lev interval at one of two consecutive arities supplies a reserve
wider than the least element. -/

@[expose] public section

namespace Erdos361

/-- The numerical bound for the compressed interval of a block of small diameter,
uniform from reciprocal band eleven. -/
theorem levTrim_smallWidth_numeric {k : ℕ} {s B : ℝ} (hk : 11 ≤ k) (hs : 0 ≤ s)
    (hs' : s ≤ 1 / (k : ℝ)) (hB : 0 < B)
    (hratio : s ^ 2 / B ≤ ((k : ℝ) + 3)^2 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :
    3 * s ^ 2 / (4 * B) + s / 2 + 2 * s ^ 2 / (2 - 5*s) < 1 := by
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hs₁ : s ≤ 1 / 11 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hrat : ((k : ℝ) + 3)^2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 49 / 39 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((k : ℝ) - 11)]
  have hfrac : 2 * s ^ 2 / (2 - 5*s) ≤ 2 / 187 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_nonneg hs (show 0 ≤ 1/11-s by linarith)]
  have h := hratio.trans hrat
  rw [div_le_iff₀ hB] at h
  have hterm : 3 * s ^ 2 / (4 * B) ≤ (3 / 4) * (49 / 39) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The exact compression inequality for small diameter. A reciprocal in the
open compressed block has enough arity to reach the Lev interval. -/
theorem levTrim_smallWidth {a b t s B : ℝ} {κ : ℕ}
    (_ha : 0 ≤ a) (hb : b ≤ s) (ht : 0 < t) (hBt : B ≤ t) (hB : 0 < B)
    (htL : t ≤ b-a) (hLa : b-a ≤ a)
    (hκ : 1 ≤ κ) (hκlo : (κ : ℝ) * t ≤ b-a) (hκhi : b-a ≤ ((κ : ℝ)+1)*t)
    (hs : 0 ≤ s) (hs' : s ≤ 1/11)
    (hnum : 3*s^2/(4*B) + s/2 + 2*s^2/(2-5*s) < 1) :
    let u := (a+b+t)/2
    let Δ := b-a-t
    let Γ := (κ : ℝ)*(2*(b-a)-((κ : ℝ)+1)*t)
    2*(κ : ℝ)*u ≤ 1 ∧ 2*Γ*u ≤ Δ := by
  intro u Δ Γ
  let v := (b-a)/t
  have hv : 1 ≤ v := (le_div_iff₀ ht).2 (by linarith)
  have hklo : (κ : ℝ) ≤ v := (le_div_iff₀ ht).2 hκlo
  have hkhi : v ≤ (κ : ℝ)+1 := (div_le_iff₀ ht).2 hκhi
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hus : u ≤ s := by dsimp [u]; linarith
  have htv : t*v = b-a := by dsimp [v]; field_simp
  have hΔ : Δ = t*(v-1) := by dsimp [Δ]; nlinarith
  have hΓ : Γ = t*(v*(v-1)+(v-κ)*((κ : ℝ)+1-v)) := by
    dsimp [Γ]
    linear_combination -(2*(κ : ℝ))*htv
  rcases lt_or_ge v 2 with hv2 | hv2
  · have hnat : κ < 2 := by exact_mod_cast hklo.trans_lt hv2
    have hk1 : κ = 1 := by omega
    have hΓ₂ : Γ = 2 * Δ := by simp [Γ, Δ, hk1]; ring
    have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; linarith
    constructor
    · norm_num [hk1]
      linarith
    · rw [hΓ₂]
      nlinarith [mul_nonneg hΔ0 (show 0 ≤ 1 - 4*u by linarith)]
  have hv1 : 0 < v-1 := by linarith
  have hterm : (v-κ)*((κ : ℝ)+1-v) ≤ 1/4 := by
    nlinarith [sq_nonneg (v-(κ : ℝ)-1/2)]
  let c := 1 / (4*(v-1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c * (v-1) = 1/4 := by dsimp [c]; field_simp
  have hΓle : Γ ≤ Δ*(v+c) := by
    rw [hΓ, hΔ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    nlinarith
  suffices hub : 2*u*(v+c) ≤ 1 by
    have hκle : 2*u*(κ : ℝ) ≤ 2*u*(v+c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine ⟨by linarith, ?_⟩
    have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; linarith
    have h₁ := mul_le_mul_of_nonneg_left hΓle (show 0 ≤ 2*u by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hub hΔ0
    nlinarith
  by_cases hvsmall : 2*s*(v+1/4) ≤ 1
  · have hc₄ : c ≤ 1/4 := by
      dsimp [c]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc 2*u*(v+c) ≤ 2*s*(v+1/4) := by gcongr
         _ ≤ 1 := hvsmall
  · have hden : 0 < 2 - 5*s := by linarith
    have hcS : c ≤ s/(2-5*s) := by
      dsimp [c]
      rw [div_le_div_iff₀ (by positivity) hden]
      simp only [one_mul]
      linarith [lt_of_not_ge hvsmall]
    have hb0 : 0 ≤ b := by linarith
    have hb₂ : b/2 ≤ a := by linarith
    have hdiam : b-a ≤ s/2 := by linarith
    have hvprod : 2*u*v = (b^2-a^2)/t + (b-a) := by
      dsimp [u, v]
      field_simp
      ring
    have hsq : b^2-a^2 ≤ 3*s^2/4 := by
      have h₁ := pow_le_pow_left₀ (show 0 ≤ b/2 by positivity) hb₂ 2
      have h₂ := pow_le_pow_left₀ hb0 hb 2
      nlinarith
    have hratio : (b^2-a^2)/t ≤ 3*s^2/(4*B) := by
      calc (b^2-a^2)/t ≤ (3*s^2/4)/t := div_le_div_of_nonneg_right hsq ht.le
           _ ≤ (3*s^2/4)/B := div_le_div_of_nonneg_left (by positivity) hB hBt
           _ = _ := by ring
    have hcor : 2*u*c ≤ 2*s^2/(2-5*s) := by
      calc 2*u*c ≤ 2*s*(s/(2-5*s)) := by gcongr
           _ = _ := by ring
    linarith

/-- In the large-width case a Lev interval of arity (2κ) or (2κ+1)
has width strictly above the least element and starts below the target.
The cost hypothesis is the coefficient comparison for the selected trim. -/
theorem levTrim_reserveInterval {a b m s B θ : ℝ} {κ : ℕ}
    (ha : 0 ≤ a) (haB : B ≤ a) (hB : 0 < B) (hm : B < m) (hm₂ : m ≤ 2*B)
    (hb : b ≤ s) (hba : a < b-a) (_hmL : m ≤ b-a) (hθ : 1 ≤ θ)
    (hκlo : (κ : ℝ)*m ≤ b-a) (hκhi : b-a ≤ ((κ : ℝ)+1)*m)
    (hcost : 2*a+m ≤ θ*(2*(κ : ℝ)*m))
    (htrim : s^2 - (1+s)*B + θ*a*B ≤ a^2) :
    let Γ := (κ : ℝ)*(2*(b-a)-((κ : ℝ)+1)*m)
    ∃ H : ℕ, 2*κ ≤ H ∧ (H : ℝ)*a+Γ < 1 ∧ a < (H : ℝ)*(b-a)-2*Γ := by
  intro Γ
  let β := ((κ : ℝ)+1)*m-(b-a)
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hm0 : 0 < m := hB.trans hm
  have hk0 : 0 ≤ (κ : ℝ) := Nat.cast_nonneg _
  have hΓ : Γ = (κ : ℝ)*(b-a-β) := by dsimp [Γ, β]; ring
  have hab : a < b := by linarith
  have hnorm : (b^2-a^2)/m-b+θ*a < 1 := by
    have hpos : 0 < b+a := by linarith
    have h₀ : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) hpos]
    have h₁ : (b^2-a^2)/m < (b^2-a^2)/B := div_lt_div_of_pos_left h₀ hB hm
    have h₂ : (b^2-a^2)/B-b ≤ (s^2-a^2)/B-s := by
      apply le_of_mul_le_mul_right _ hB
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ s+b-B by linarith)]
    have h₃ : (s^2-a^2)/B-s+θ*a ≤ 1 := by
      apply le_of_mul_le_mul_right _ hB
      field_simp
      linarith
    linarith
  by_cases hwide : a < 2*(κ : ℝ)*β
  · refine ⟨2*κ, le_rfl, ?_, ?_⟩
    · let v := (b-a)/m
      have hv : (κ : ℝ) ≤ v := (le_div_iff₀ hm0).2 hκlo
      have hv' : v*m = b-a := by dsimp [v]; field_simp
      have hfac : 0 ≤ 2*b-((κ : ℝ)+v+1)*m := by nlinarith
      have hinc : (κ : ℝ)*(2*b-((κ : ℝ)+1)*m) ≤ v*(2*b-(v+1)*m) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hv) hfac]
      have hval : v*(2*b-(v+1)*m) = (b^2-a^2)/m-b+a := by
        dsimp [v]
        field_simp
        ring
      push_cast
      dsimp [Γ] at *
      nlinarith [mul_nonneg ha (show 0 ≤ θ-1 by linarith)]
    · push_cast
      nlinarith
  · refine ⟨2*κ+1, by omega, ?_, ?_⟩
    · have hβcost : (2*a+m)*β ≤ θ*a*m := by
        calc (2*a+m)*β ≤ θ*(2*(κ : ℝ)*m)*β := mul_le_mul_of_nonneg_right hcost hβ
          _ = (θ*m)*(2*(κ : ℝ)*β) := by ring
          _ ≤ (θ*m)*a := mul_le_mul_of_nonneg_left (le_of_not_gt hwide) (by positivity)
          _ = _ := by ring
      have hcor : ((2*a+m)*β-β^2)/m ≤ θ*a := by
        rw [div_le_iff₀ hm0]
        nlinarith
      have hval : ((2*(κ : ℝ)+1)*a+Γ) =
          (b^2-a^2)/m-b+((2*a+m)*β-β^2)/m := by
        dsimp [Γ, β]
        field_simp
        ring
      push_cast
      linarith
    · push_cast
      nlinarith [mul_nonneg (show 0 ≤ 2*(κ : ℝ) by positivity) hβ]

end Erdos361
