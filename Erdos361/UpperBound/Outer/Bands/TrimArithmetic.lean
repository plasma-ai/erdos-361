module

public import Erdos361.UpperBound.Outer.Bands.TrimGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform arithmetic for the normalized Lev trim -/

@[expose] public section

namespace Erdos361

/-- The squared cutoff divided by the base is largest at the join. -/
theorem band_sq_div_base_le {k : ℕ} {s : ℝ} (hk : 2 ≤ k)
    (hs : 1/((k : ℝ)+1) ≤ s) (hs' : s ≤ 1/(k : ℝ)) :
    s^2 / bandBase k s ≤ ((k : ℝ)+3)^2 / (((k : ℝ)+1)*((k : ℝ)+2)) := by
  let B := bandBaseline k
  let u := bandJoin k
  have hB : 0 < B := by dsimp [B, bandBaseline]; positivity
  have hu : 0 < u := by dsimp [u, bandJoin, bandBaseline]; positivity
  have hep : u^2/B = ((k : ℝ)+3)^2 / (((k : ℝ)+1)*((k : ℝ)+2)) := by
    dsimp [u, B, bandJoin, bandBaseline]
    field_simp
  rw [← hep, bandBase_eq_bandBaseline_add]
  rcases le_total s u with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), add_zero]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hs.trans' (by positivity)) h 2) hB.le
  · rw [max_eq_right (sub_nonneg.mpr h)]
    change s^2 / (B+(s-u)) ≤ u^2/B
    rw [div_le_div_iff₀ (by linarith) hB]
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hs1 : s ≤ 1 := hs'.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
    have hu1 : 1 ≤ ((k : ℝ)+2)*u := by
      dsimp [u, bandJoin, bandBaseline]
      field_simp
      linarith
    have heq : u = ((k : ℝ)+3)*B := rfl
    have hfac : 0 ≤ u^2-B*(s+u) := by
      nlinarith [mul_nonneg hB.le (show 0 ≤ ((k : ℝ)+2)*u-s by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hfac]

/-- The compression threshold is largest at the join. -/
theorem band_oldTrim_sq_le {k : ℕ} {s : ℝ} (hk : 10 ≤ k)
    (hs : 1/((k : ℝ)+1) ≤ s) (hs' : s ≤ 1/(k : ℝ)) :
    (s + bandBase k s)^2 - bandBase k s ≤ (5*(k : ℝ)+14)*(bandBaseline k)^2 := by
  let B := bandBaseline k
  let u := bandJoin k
  have hB : 0 < B := by dsimp [B, bandBaseline]; positivity
  have hs0 : 0 ≤ s := hs.trans' (by positivity)
  have hu0 : 0 ≤ u := by dsimp [u, bandJoin, bandBaseline]; positivity
  have heq : (u+B)^2-B = (5*(k : ℝ)+14)*B^2 := by
    dsimp [u, B, bandJoin, bandBaseline]
    field_simp
    ring
  rw [← heq, bandBase_eq_bandBaseline_add]
  rcases le_total s u with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), add_zero]
    exact sub_le_sub_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) _
  · rw [max_eq_right (sub_nonneg.mpr h)]
    change (s+(B+(s-u)))^2-(B+(s-u)) ≤ _
    have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
    have hs10 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
    have hB10 : B ≤ 1/100 := by
      have hsq := bandBase_le_sq (by omega : 1 ≤ k) hs hs'
      exact (le_max_left _ _).trans
        (hsq.trans (by nlinarith [mul_nonneg hs0 (show 0 ≤ 1/10-s by linarith)]))
    have hfac : 0 ≤ 1-4*(s+B) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hfac]

/-- Past the certified trim endpoint the translated quadratic remains nonnegative
throughout the original band. -/
theorem band_trim_quadratic_of_le {k : ℕ} {s A a θ : ℝ}
    (hs : 1/((k : ℝ)+1) ≤ s) (ha : A ≤ a)
    (hslope : 1/((k : ℝ)+1) + θ*A ≤ 1) (hincr : θ*bandBase k s ≤ 2*A)
    (hjoin : bandJoin k ^ 2 - (1+bandJoin k)*bandBaseline k +
       θ*A*bandBaseline k ≤ A^2) :
    s^2 - (1+s)*bandBase k s + θ*a*bandBase k s ≤ a^2 := by
  have h := (bandTrimQuadratic_le_at_join hs hslope).trans hjoin
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+A-θ*bandBase k s by linarith)]

/-- When compression fails, the trim bound gives the required reserve for a wide Lev block. Take
`θ = 3/2` for `18 ≤ k < 28` and `θ = 1` for `k ≥ 28`. -/
theorem levTrim_reserve_cost {k κ : ℕ} {a m u : ℝ} (hk : 18 ≤ k)
    (hm : bandBaseline k ≤ m) (hu : u ≤ 1 / (k : ℝ))
    (hfail : 1 < 2*((κ : ℝ)+1)*u) (hold : a^2 ≤ (5*(k : ℝ)+14)*(bandBaseline k)^2) :
    let θ : ℝ := if k < 28 then 3/2 else 1
    2*a+m ≤ θ*(2*(κ : ℝ)*m) := by
  intro θ
  let B := bandBaseline k
  let R := θ*((k : ℝ)-2)-1
  have hB : 0 < B := by dsimp [B, bandBaseline]; positivity
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ : (k : ℝ)-2 < 2*(κ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*((κ : ℝ)+1) by positivity)
    have h' : 1 < 2*((κ : ℝ)+1)/(k : ℝ) := by rw [div_eq_mul_one_div]; exact hfail.trans_le h
    rw [lt_div_iff₀ (by positivity)] at h'
    linarith
  have hθ : 1 ≤ θ := by dsimp [θ]; split_ifs <;> norm_num
  have hR : 0 ≤ R := by
    dsimp [R, θ]
    split_ifs <;> linarith
  have hsq : 4*(5*(k : ℝ)+14) ≤ R^2 := by
    dsimp [R, θ]
    split_ifs with h
    · norm_num
      nlinarith [sq_nonneg ((k : ℝ)-18)]
    · have hk28 : (28 : ℝ) ≤ k := by exact_mod_cast (show 28 ≤ k by omega)
      norm_num
      nlinarith [sq_nonneg ((k : ℝ)-28)]
  have hAb : 2*a ≤ R*B := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg B)
    change a^2 ≤ (5*(k : ℝ)+14)*B^2 at hold
    nlinarith
  calc 2*a+m ≤ R*B+m := by linarith
    _ ≤ R*m+m := by gcongr
    _ = θ*((k : ℝ)-2)*m := by dsimp [R]; ring
    _ = (θ*m)*((k : ℝ)-2) := by ring
    _ ≤ (θ*m)*(2*(κ : ℝ)) := mul_le_mul_of_nonneg_left hκ.le
      (mul_nonneg (by linarith) (hB.le.trans hm))
    _ = θ*(2*(κ : ℝ)*m) := by ring

end Erdos361
