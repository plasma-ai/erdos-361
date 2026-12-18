module

public import Erdos361.UpperBound.Anchors.A15.PureWidths
import all Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith

/-!
# Strict pure-power scores at a shorter cutoff

Keep the actual masses of the nonzero labels. At zero, the packing
width at the larger cutoff exceeds the actual mass at the shorter one.
No symmetric row uses this label because the target is nonzero.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared T6 A15 Certificates Certificates.A15Powers

/-- The physical rows at the larger cutoff allow a strictly larger total. -/
theorem strict_pure_widthRows_of_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {g : Gate} {u : ℕ} {core : List ℕ}
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod g.order))
    (hlo : (g.scaleLo.val : ℝ) ≤ a) {s : ℝ} (ha : a ≤ s) (hs : s < (g.cutoff.val : ℝ))
    (hb₀ : 0 < g.target) (hb' : g.target < g.order)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod g.order) * (n : ZMod g.order) = g.target)
    (htail : ∀ h, 2 ≤ h → h ≤ g.tailLimit → ∀ r ∈ power g.order core h,
      ProfileTail U S (u : ZMod g.order) (r : ZMod g.order) (height g h).val) :
    ∃ w, WidthRows g core w ∧ (g.order : ℝ) * P s < ((List.range g.order).map w).sum := by
  have hd : 0 < g.order := by omega
  have hA : (0 : ℝ) ≤ g.scaleLo.val := by exact_mod_cast NQ.val_nonneg _
  have hs₀ := hA.trans (hlo.trans ha)
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs₀ hd hu
  let w (r : ℕ) := if r = 0 then (g.cutoff.val : ℝ) - a else if r ∈ E then D.mass r else 0
  refine ⟨w, ?_, ?_⟩
  · have hfloor {r : ℕ} (hr : r ∈ E) {f : ℝ} (hf : Floor g core r f) : f ≤ D.height r := by
      cases hf with
      | scale => exact hlo.trans (first_height_ge_minimum D hP hr)
      | tail hh hh' hm _hm' hreach =>
        rename_i h m
        have H₀ : (0 : ℝ) ≤ (height g h).val := by exact_mod_cast NQ.val_nonneg _
        have Hfirst : 1 - (height g h).val ≤ (m : ℝ) * D.height r := by
          have h := first_word_ge_of_tail D hP hu H₀ (htail h hh hh' _ hreach) hb
            (fun _ : Fin m => r) (fun _ => hr) (by
              simpa [Finset.sum_const, nsmul_eq_mul] using complement_add hb' m r)
          simpa [Finset.sum_const, nsmul_eq_mul] using h
        rw [floorValue_cast]
        exact (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
          (max_le (by simpa only [mul_comm] using Hfirst)
            (mul_nonneg (D.height_mem r hr).1 (Nat.cast_nonneg m)))
    have hfloor₀ {f : ℝ} (hf : Floor g core 0 f) : f ≤ a := by
      cases hf with
      | scale => exact hlo
      | tail hh hh' _hm _hm' hreach =>
        rename_i h m
        have htarget := complement_add hb' m 0
        simp only [Nat.cast_zero, mul_zero, zero_add] at htarget
        have Htail := htail h hh hh' _ hreach
        rw [htarget] at Htail
        have Hone := A15.tail_at_target_ge_one hP hb Htail
        rw [floorValue_cast, max_eq_right (sub_nonpos.mpr Hone), zero_div]
        exact hA.trans hlo
    constructor
    · intro r _ f hf
      by_cases hr₀ : r = 0
      · subst r
        simp only [w, ite_true]
        exact le_max_of_le_left (sub_le_sub_left (hfloor₀ hf) _)
      by_cases hr : r ∈ E
      · simp only [w, hr₀, hr, ite_false, ite_true]
        exact le_max_of_le_left ((D.packing r hr).trans (sub_le_sub hs.le (hfloor hr hf)))
      · simp only [w, hr₀, hr, ite_false]
        exact le_max_right _ _
    · intro r _ f hf k hk _ hmod
      have hr₀ : r ≠ 0 := by
        rintro rfl
        simp at hmod
        omega
      by_cases hr : r ∈ E
      · simp only [w, hr₀, hr, ite_false, ite_true]
        have hres : (k : ZMod g.order) * (r : ZMod g.order) = (g.target : ZMod g.order) := by
          rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod]
        exact le_max_of_le_left ((width_le_symmetric D hP hs₀ hd hk hu hb hr (hfloor hr hf) hres).trans
          (max_le_max (sub_le_sub hs.le le_rfl) le_rfl))
      · simp only [w, hr₀, hr, ite_false]
        exact le_max_right _ _
  · have hsub : insert 0 E ⊆ Finset.range g.order := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.mem_range.mpr hd
      · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
    have hzero : D.mass 0 < w 0 := by
      simp only [w, ite_true]
      exact D.zero_mass.trans_lt (by rw [min_eq_left ha]; exact sub_lt_sub_right hs _)
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, D.total]
    refine lt_of_lt_of_eq (Finset.sum_lt_sum ?_ ⟨0, Finset.mem_insert_self 0 E, hzero⟩)
      (Finset.sum_subset hsub ?_)
    · intro r hr
      by_cases hz : r = 0
      · exact hz ▸ hzero.le
      · simp only [w, hz, (Finset.mem_insert.mp hr).resolve_left hz, ite_false, ite_true, le_refl]
    · intro r _ hr
      have h := not_or.mp (mt Finset.mem_insert.mpr hr)
      simp [w, h.1, h.2]

end Erdos361.Reciprocal
