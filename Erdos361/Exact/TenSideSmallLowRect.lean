module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallLowRectCheck
import Erdos361.Exact.TenSideSmallPowerEight
import Erdos361.Exact.TenSideSmallShift
import Erdos361.UpperBound.Rows.Row26.LeftRectangleLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The lower rectangle bands on both sides of seven twenty-thirds -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row26 Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleLow

theorem ten_side_low_rect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) (hb : a ≤ 7 / 250) (hp : WindowPairCap P a)
    (ht : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v < 48 / 133 * a) : False := by
  have ha₀ : 0 < a := by linarith
  have ha₁ : a ≤ 1 / 25 := by linarith
  have haL : ((NQ.ofFrac 133 5720).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using ha
  have haR : a ≤ ((NQ.ofFrac 7 250).val : ℝ) := by simpa [NQ.val_ofFrac] using hb
  have close {start finish : NQ} {bands : List Row26Left.RectangleLow.Slab}
      (hstart : (start.val : ℝ) ≤ s) (hfinish : s ≤ finish.val)
      (hcutoff : (start.val : ℝ) < finish.val)
      (hok : ∀ slab ∈ bands, slab.ok = true)
      (hcover : cutoffCover finish (bands.map fun B => (B.lo, B.hi)) start = true)
      (hstrict : bands.all (fun B => B.cells.all tenLowOK) = true) : False := by
    obtain ⟨cut, hcut, hlo, hhi⟩ := cutoffCover_sound hfinish _ start hstart hcutoff hcover
    obtain ⟨slab, hslab, rfl⟩ := List.mem_map.mp hcut
    obtain ⟨hchecks, hscale⟩ := Bool.and_eq_true_iff.mp (hok slab hslab)
    obtain ⟨c, hc, hsl, hsr, hal, har⟩ := scaleCover_sound hlo hhi haR _
      (NQ.ofFrac 133 5720) haL (by norm_num [NQ.val_ofFrac]) hscale
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hc
    have hw := List.all_eq_true.mp hchecks W hW
    change (W.box.s0.val : ℝ) ≤ s at hsl
    change s ≤ W.box.s1.val at hsr
    change (W.box.a0.val : ℝ) ≤ a at hal
    change a ≤ W.box.a1.val at har
    cases hplan : W.plan with
    | shifted =>
      have hbound := rectangle_shifted_wide (θ := 24 / 133) (by norm_num) (by norm_num)
        D.hl D.hu.le ha ha₁ hsl hsr hal har (by simpa only [Witness.ok, hplan] using hw)
      simp only [Rat.cast_div, Rat.cast_ofNat] at hbound
      exact ((ten_side_low_shift D ha₀ hb ht).trans_le hbound).ne D.hm
    | dual rows =>
      have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hstrict slab hslab) W hW
      simp only [tenLowOK, hplan] at hcheck
      simp only [Witness.ok, hplan, Bool.and_eq_true] at hw
      refine ten_side_dual D ha₀ hcheck hsl hsr hal har ?_
      intro hreach r hr
      obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
      exact rectangle_base_row_of_gates D.hP D.hS D.hl D.hu.le ha
        (fun u v hu _ hv _ => hp u v hu hv)
        (fun u v hu hus hv hvs hbud => (ht u v hu hus hv hvs hbud).le)
        (fun _ h => ten_side_small_eight D h ha₁)
        hsl hsr hal har hreach (List.all_eq_true.mp hw.1 rw hrw)
  rcases le_total s (7 / 23) with hs | hs
  · exact close (start := NQ.ofFrac 133 440) (finish := NQ.ofFrac 7 23)
      (by simpa [NQ.val_ofFrac] using D.hl) (by simpa [NQ.val_ofFrac] using hs)
      (by norm_num [NQ.val_ofFrac]) slabs_ok cover_ok ten_lower_left_checked
  · exact close (start := NQ.ofFrac 7 23) (finish := NQ.ofFrac 11 36)
      (by simpa [NQ.val_ofFrac] using hs) (by simpa [NQ.val_ofFrac] using D.hu.le)
      (by norm_num [NQ.val_ofFrac]) Row26Left.RectangleRightLow.slabs_ok
      Row26Left.RectangleRightLow.cover_ok ten_lower_right_checked

end Erdos361.Reciprocal
