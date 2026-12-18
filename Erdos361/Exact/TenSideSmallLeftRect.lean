module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallLeftRectCheck
import Erdos361.Exact.TenSideSmallLeftRectRows
import Erdos361.Exact.TenSideSmallPowerEight
import Erdos361.Exact.TenSideSmallRated
import Erdos361.Exact.TenSideSmallRightRectShift
import Erdos361.Exact.TenSideSmallSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Closing the upper rectangles through seven twenty-thirds -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleUpper

theorem ten_side_left_rect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23)
    (ha : 7 / 250 ≤ a) (hb : a ≤ 39 / 1000) (hp : WindowPairCap P a) : False := by
  have hs₀ : ((NQ.ofFrac 133 440).val : ℝ) ≤ s := by simpa [NQ.val_ofFrac] using D.hl
  have hs₁ : s ≤ ((NQ.ofFrac 7 23).val : ℝ) := by simpa [NQ.val_ofFrac] using hs
  obtain ⟨cut, hcut, hc₀, hc₁⟩ := cutoffCover_sound hs₁ _ (NQ.ofFrac 133 440) hs₀
    (by norm_num [NQ.val_ofFrac]) cover_ok
  obtain ⟨slab, hslab, rfl⟩ := List.mem_map.mp hcut
  obtain ⟨hchecks, hcover⟩ := Bool.and_eq_true_iff.mp (slabs_ok slab hslab)
  have ha₀ : ((NQ.ofFrac 7 250).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using ha
  have ha₁ : a ≤ ((NQ.ofFrac 39 1000).val : ℝ) := by simpa [NQ.val_ofFrac] using hb
  obtain ⟨c, hcmem, hsl, hsr, hal, har⟩ := scaleCover_sound hc₀ hc₁ ha₁ _
    (NQ.ofFrac 7 250) ha₀ (by norm_num [NQ.val_ofFrac]) hcover
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hcmem
  have hw := List.all_eq_true.mp hchecks W hW
  have hc := List.all_eq_true.mp (List.all_eq_true.mp ten_side_left_upper_checked slab hslab) W hW
  change (W.box.s0.val : ℝ) ≤ s at hsl
  change s ≤ W.box.s1.val at hsr
  change (W.box.a0.val : ℝ) ≤ a at hal
  change a ≤ W.box.a1.val at har
  have hmax : a ≤ 1 / 25 := by linarith only [hb]
  have hg : ThirteenRatedGate P a s := by
    intro g t u
    exact ten_side_rated (g := g) D ha hmax
  cases hplan : W.plan with
  | shifted =>
    simp only [tenSideUpperOK, hplan] at hc
    have hlt := ten_side_shifted D (by norm_num) (by norm_num) (by linarith only [ha]) hmax
      hsl hsr hal har hc
    simp only [Rat.cast_div, Rat.cast_ofNat] at hlt
    exact hlt.not_ge (thirteen_rectangle_shifted D.hP D.hl D.hu.le ha hmax hg)
  | dual rows =>
    simp only [tenSideUpperOK, hplan] at hc
    simp only [UpperWitness.ok, hplan, Bool.and_eq_true] at hw
    refine ten_side_dual D (by linarith only [ha]) hc hsl hsr hal har ?_
    intro hreach r hr
    obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
    exact ten_side_left_rect_row D hs ha hp hg
      (fun _ ha₀ => ten_side_small_eight D ha₀ hmax)
      (fun {_} h => ten_side_seven_early D hs ha h)
      (fun {_} h => ten_side_seven_fourth D hs h hmax)
      hsl hsr hal har hreach (List.all_eq_true.mp hw.1 rw hrw)

end Erdos361.Reciprocal
