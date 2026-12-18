module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallRated
import Erdos361.Exact.TenSideSmallRightRectCert
import Erdos361.Exact.TenSideSmallRightRectShift
import Erdos361.Exact.ThirteenJoinRectanglesRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper rectangles for the order-thirteen ramp above 7/23

The strict comparison at 11/36 supplies the same power bounds as
at the transition. Each cell now has a strict dual certificate or
a shifted allocation with room to increase its rate.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleUpper
open Certificates.Row26Right.RectangleUpper

theorem ten_side_right_rect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideSmallData U S P a s) (hs : 7 / 23 < s)
    (ha : 7 / 250 ≤ a) (hb : a ≤ 1 / 25) (hp : WindowPairCap P a) : False := by
  have hg : ThirteenRatedGate P a s := by
    intro g t u
    exact ten_side_rated (g := g) D ha hb
  have hs₀ : ((NQ.ofFrac 7 23).val : ℝ) ≤ s := by simpa [NQ.val_ofFrac] using hs.le
  have hs₁ : s ≤ ((NQ.ofFrac 11 36).val : ℝ) := by simpa [NQ.val_ofFrac] using D.hu.le
  obtain ⟨cut, hcut, hc₀, hc₁⟩ := cutoffCover_sound hs₁ _ (NQ.ofFrac 7 23) hs₀
    (by norm_num [NQ.val_ofFrac]) rightCover_ok
  obtain ⟨slab, hslab, rfl⟩ := List.mem_map.mp hcut
  obtain ⟨hchecks, hcover⟩ := Bool.and_eq_true_iff.mp (rightSlabs_ok slab hslab)
  have ha₀ : ((NQ.ofFrac 7 250).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using ha
  have ha₁ : a ≤ ((NQ.ofFrac 1 25).val : ℝ) := by simpa [NQ.val_ofFrac] using hb
  obtain ⟨c, hcmem, hsl, hsr, hal, har⟩ := scaleCover_sound hc₀ hc₁ ha₁ _
    (NQ.ofFrac 7 250) ha₀ (by norm_num [NQ.val_ofFrac]) hcover
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hcmem
  have hw := List.all_eq_true.mp hchecks W hW
  have hc := List.all_eq_true.mp (List.all_eq_true.mp ten_side_right_checked slab hslab) W hW
  change (W.box.s0.val : ℝ) ≤ s at hsl
  change s ≤ W.box.s1.val at hsr
  change (W.box.a0.val : ℝ) ≤ a at hal
  change a ≤ W.box.a1.val at har
  cases hplan : W.plan with
  | shifted =>
    simp only [tenSideUpperOK, hplan] at hc
    have hlt := ten_side_shifted D (by norm_num) (by norm_num) (by linarith only [ha]) hb
      hsl hsr hal har hc
    have h := thirteen_rectangle_shifted D.hP D.hl D.hu.le ha hb hg
    simp only [Rat.cast_div, Rat.cast_ofNat] at hlt
    exact hlt.not_ge h
  | dual rows =>
    simp only [tenSideUpperOK, hplan] at hc
    simp only [rightWitnessOK, hplan, Bool.and_eq_true] at hw
    refine ten_side_dual D (by linarith only [ha]) hc hsl hsr hal har ?_
    intro hreach r hr
    obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
    exact thirteen_rectangle_row D.hP D.hS hs.le D.hu.le ha hb
      (fun u v hu _ hv _ => hp u v hu hv) hg (D.hR' hs)
      hsl hsr hal har hreach (List.all_eq_true.mp hw.1 rw hrw)

end Erdos361.Reciprocal
