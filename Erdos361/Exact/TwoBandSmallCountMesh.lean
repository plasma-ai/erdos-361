module

public import Erdos361.Certificates.Row20SmallMesh.Data
import all Erdos361.UpperBound.Rows.Row20.SmallMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict interpolation for the small order-eleven mesh -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row20 Certificates.Row20SmallMesh

/-- The 37 cells have a common saving in the two endpoint costs. -/
private def strictCosts (c : SmallMeshPiece) : Bool :=
  decide (c.lo.price + exactMeshRate c.windows * c.lo.scale + 4 / 3719 ≤
    3 / 56 - 1 / 10000000) &&
  decide (c.hi.price + exactMeshRate c.windows * c.hi.scale + 4 / 3719 ≤
    3 / 56 - 1 / 10000000)

private theorem strict_costs : pieces.all strictCosts = true := by
  decide +kernel

/-- Interpolate the trim and its price, keeping the same strict
saving at both ends of the cell. -/
private theorem strict_piece {c : SmallMeshPiece} (hc : c.Valid)
    (hscore : strictCosts c = true) {a : ℝ}
    (ha₀ : (c.lo.scale : ℝ) ≤ a) (ha₁ : a ≤ (c.hi.scale : ℝ)) :
    ∃ (k : ℕ) (d price : ℝ), 0 < k ∧ 0 ≤ d ∧ d ≤ anchor ∧
      3 * (2 * (anchor - d) - ((k : ℝ) - 1) * a) ≤ 1 + a ∧ SmallMeshTopPrice a d price ∧
      anchor - d - (k : ℝ) * a ≤ 1 / 30 ∧
      price + smallMeshRate k * a + sparseScore (1 / 30) ≤ benchmark - 1 / 10000000 := by
  obtain ⟨hends, hk, hlo, hhi⟩ := hc
  let lo := (c.lo.scale : ℝ)
  let hi := (c.hi.scale : ℝ)
  have hspan : 0 < hi - lo := by
    change 0 < (c.hi.scale : ℝ) - (c.lo.scale : ℝ)
    apply sub_pos.mpr
    exact_mod_cast hends
  let v := (a - lo) / (hi - lo)
  let u := 1 - v
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha₀) hspan.le
  have hv₁ : v ≤ 1 := (div_le_one hspan).mpr (by linarith)
  have hu : 0 ≤ u := sub_nonneg.mpr hv₁
  let mix (x y : ℝ) := u * x + v * y
  have hmono {x y z w : ℝ} (hl : x ≤ y) (hr : z ≤ w) : mix x z ≤ mix y w :=
    add_le_add (mul_le_mul_of_nonneg_left hl hu) (mul_le_mul_of_nonneg_left hr hv)
  have hconst (x : ℝ) : mix x x = x := by dsimp [mix, u]; ring
  have ha : mix lo hi = a := by
    have hvEq : v * (hi - lo) = a - lo := (div_mul_cancel₀ _ hspan.ne')
    calc
      mix lo hi = lo + v * (hi - lo) := by dsimp [mix, u]; ring
      _ = a := by rw [hvEq]; ring
  let d := mix c.lo.trim c.hi.trim
  let price := mix c.lo.price c.hi.price
  obtain ⟨hdLo, hdLoA, hbudLo, hcenterLo, hresLo, -⟩ := hlo
  obtain ⟨hdHi, hdHiA, hbudHi, hcenterHi, hresHi, -⟩ := hhi
  simp only [strictCosts, Bool.and_eq_true, decide_eq_true_eq] at hscore
  obtain ⟨hscoreLo, hscoreHi⟩ := hscore
  refine ⟨c.windows, d, price, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hconst 0]
    exact hmono (by exact_mod_cast hdLo) (by exact_mod_cast hdHi)
  · rw [← hconst anchor]
    have h₀ := (Rat.cast_le (K := ℝ)).mpr hdLoA
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hdHiA
    push_cast at h₀ h₁
    exact hmono (by simpa only [anchor] using h₀) (by simpa only [anchor] using h₁)
  · have h₀ : 3 * (2 * (anchor - (c.lo.trim : ℝ)) - ((c.windows : ℝ) - 1) * lo) ≤ 1 + lo := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hbudLo
      push_cast at hb
      simpa only [anchor, lo] using hb
    have h₁ : 3 * (2 * (anchor - (c.hi.trim : ℝ)) - ((c.windows : ℝ) - 1) * hi) ≤ 1 + hi := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hbudHi
      push_cast at hb
      simpa only [anchor, hi] using hb
    have hm := hmono h₀ h₁
    rw [← ha]
    dsimp [d, mix, u] at hm ⊢
    nlinarith only [hm]
  · cases hcenter : c.center with
    | none =>
      apply Or.inl
      simp only [SmallMeshEnd.centerOK, hcenter] at hcenterLo hcenterHi
      exact hmono (by exact_mod_cast hcenterLo) (by exact_mod_cast hcenterHi)
    | some pair =>
      obtain ⟨h, j⟩ := pair
      simp only [SmallMeshEnd.centerOK, hcenter] at hcenterLo hcenterHi
      obtain ⟨hh, hy₀, hyd₀, hyA₀, hyp₀, hdyp₀⟩ := hcenterLo
      obtain ⟨-, hy₁, hyd₁, hyA₁, hyp₁, hdyp₁⟩ := hcenterHi
      let y (t : ℝ) := anchor - (1 - (j : ℝ) * t) / (h : ℝ)
      refine Or.inr ⟨h, j, hh, ?_⟩
      have hyCast (e : SmallMeshEnd) : (exactMeshCenter e.scale h j : ℝ) = y e.scale := by
        dsimp [exactMeshCenter, anchor, y]
        push_cast
        ring
      have hyMix : y a = mix (y lo) (y hi) := by
        rw [← ha]
        dsimp [y, mix, u]
        ring
      change 0 ≤ y a ∧ y a ≤ d ∧ 2 * y a ≤ anchor ∧ y a ≤ price ∧ d - y a ≤ price
      rw [hyMix]
      have hy₀' : 0 ≤ y lo := by rw [← hyCast]; exact_mod_cast hy₀
      have hy₁' : 0 ≤ y hi := by rw [← hyCast]; exact_mod_cast hy₁
      have hyd₀' : y lo ≤ (c.lo.trim : ℝ) := by rw [← hyCast]; exact_mod_cast hyd₀
      have hyd₁' : y hi ≤ (c.hi.trim : ℝ) := by rw [← hyCast]; exact_mod_cast hyd₁
      have hyA₀' : 2 * y lo ≤ anchor := by
        rw [← hyCast]
        have hb := (Rat.cast_le (K := ℝ)).mpr hyA₀
        push_cast at hb
        simpa only [anchor] using hb
      have hyA₁' : 2 * y hi ≤ anchor := by
        rw [← hyCast]
        have hb := (Rat.cast_le (K := ℝ)).mpr hyA₁
        push_cast at hb
        simpa only [anchor] using hb
      have hyp₀' : y lo ≤ (c.lo.price : ℝ) := by rw [← hyCast]; exact_mod_cast hyp₀
      have hyp₁' : y hi ≤ (c.hi.price : ℝ) := by rw [← hyCast]; exact_mod_cast hyp₁
      have hdyp₀' : (c.lo.trim : ℝ) - y lo ≤ (c.lo.price : ℝ) := by rw [← hyCast]; exact_mod_cast hdyp₀
      have hdyp₁' : (c.hi.trim : ℝ) - y hi ≤ (c.hi.price : ℝ) := by rw [← hyCast]; exact_mod_cast hdyp₁
      refine ⟨?_, hmono hyd₀' hyd₁', ?_, hmono hyp₀' hyp₁', ?_⟩
      · rw [← hconst 0]
        exact hmono hy₀' hy₁'
      · have hm := hmono hyA₀' hyA₁'
        dsimp [mix, u] at hm ⊢
        nlinarith only [hm]
      · have hm := hmono hdyp₀' hdyp₁'
        dsimp [mix, d, price] at hm ⊢
        nlinarith only [hm]
  · have h₀ : anchor - (c.lo.trim : ℝ) - (c.windows : ℝ) * lo ≤ 1 / 30 := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hresLo
      push_cast at hb
      simpa only [anchor, lo] using hb
    have h₁ : anchor - (c.hi.trim : ℝ) - (c.windows : ℝ) * hi ≤ 1 / 30 := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hresHi
      push_cast at hb
      simpa only [anchor, hi] using hb
    have hm := hmono h₀ h₁
    rw [← ha]
    dsimp [d, mix, u] at hm ⊢
    nlinarith only [hm]
  · have h₀ : (c.lo.price : ℝ) + smallMeshRate c.windows * lo + sparseScore (1 / 30) ≤
        benchmark - 1 / 10000000 := by
      rw [← exactMeshRate_cast, smallMeshSparse_const]
      have hb := (Rat.cast_le (K := ℝ)).mpr hscoreLo
      push_cast at hb
      simpa only [benchmark, lo] using hb
    have h₁ : (c.hi.price : ℝ) + smallMeshRate c.windows * hi + sparseScore (1 / 30) ≤
        benchmark - 1 / 10000000 := by
      rw [← exactMeshRate_cast, smallMeshSparse_const]
      have hb := (Rat.cast_le (K := ℝ)).mpr hscoreHi
      push_cast at hb
      simpa only [benchmark, hi] using hb
    have hm := hmono h₀ h₁
    rw [← ha]
    dsimp [price, mix, u] at hm ⊢
    nlinarith only [hm]

/-- The strict cost comparison covers the closed second interval. -/
theorem two_band_mesh_cover {a : ℝ} (ha : 1 / 135 ≤ a) (hb : a ≤ shortStart) :
    ∃ (k : ℕ) (d price : ℝ), 0 < k ∧ 0 ≤ d ∧ d ≤ anchor ∧
      3 * (2 * (anchor - d) - ((k : ℝ) - 1) * a) ≤ 1 + a ∧ SmallMeshTopPrice a d price ∧
      anchor - d - (k : ℝ) * a ≤ 1 / 30 ∧
      price + smallMeshRate k * a + sparseScore (1 / 30) ≤ benchmark - 1 / 10000000 := by
  obtain ⟨c, hc, h₀, h₁⟩ := checkSmallMeshCover_sound pieces_cover
    (by norm_num; exact ha) (by norm_num [shortStart] at hb ⊢; exact hb)
  exact strict_piece (of_decide_eq_true (List.all_eq_true.mp pieces_valid c hc) : c.Valid)
    (List.all_eq_true.mp strict_costs c hc) h₀ h₁

end Erdos361.Reciprocal
