module

public import Erdos361.UpperBound.Rows.Row10.ShortResidues
import Erdos361.UpperBound.Rows.Row10.ConductorRows
import Mathlib.Tactic.Linarith

/-! # Short-prefix residue bounds with positive zero-class mass -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row10

/-- A word of positive-mass labels has representatives whose limiting
scale is the sum of the least scales of its letters. -/
private theorem order_five_short_word {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {c : ℝ} {d : ℕ} {u z : ZMod d → ℝ} (hL : LabelProfile U S c d u z)
    (rs : List (ZMod d)) (hr : ∀ r ∈ rs, 0 < u r) :
    ∃ W : ℕ → ℕ, (∀ᶠ n in U, W n ∈ S n ∧ (W n : ZMod d) = rs.sum) ∧
      Tendsto (fun n => (W n : ℝ) / n) U (𝓝 (rs.map z).sum) := by
  induction rs with
  | nil => exact ⟨fun _ => 0, Eventually.of_forall fun n => by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨W, hW, hlim⟩ := ih fun t ht => hr t (List.mem_cons_of_mem r ht)
    obtain ⟨m, hm, hscale⟩ := hL.least r (hr r (by simp))
    refine ⟨fun n => m n + W n, ?_, ?_⟩
    · filter_upwards [hm, hW] with n hn hw
      obtain ⟨_, _, hs, hmod⟩ := mem_labelMembers.mp hn.1
      exact ⟨(S n).add_mem hs hw.1, by rw [Nat.cast_add, hmod, hw.2, List.sum_cons]⟩
    · simpa only [List.map_cons, List.sum_cons, Nat.cast_add, add_div] using hscale.add hlim

/-- A conductor strictly below the cutoff gives positive mass to label zero. -/
theorem order_five_short_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c C : ℝ} {d : ℕ} [NeZero d] {b : ZMod d}
    (hP : StandingProfile U S P a) (htarget : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (hC0 : 0 ≤ C) (hCc : C < c) (hC2c : 2 * c + C ≤ 1) (hC : HasConductor U S d C) :
    ∃ u z, ShortResidueData d c C (P c) b u z ∧ 0 < u 0 := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc := hC0.trans hCc.le
  obtain ⟨u, lam, hL⟩ := exists_labelProfile (S := S) U hc d
  have hzero := labelTail_lowerWidth hP.le_atTop hL hd hC0 hC.labelTail
  have hrow := conductorProfileRows hd hP hL hc hC0 hCc.le (by linarith) htarget hC.labelTail
  let z (r : ZMod d) := if 0 < u r then lam r else 0
  refine ⟨u, z, ⟨hrow.nonneg, ?_, ?_, (sum_labelMass hP.toIsProfile hL).symm,
    hrow.absent, ?_, ?_⟩, (lt_max_of_lt_right (sub_pos.mpr hCc)).trans_le hzero⟩
  · intro r
    unfold z
    split
    · rename_i hr
      obtain ⟨_, _, hlim⟩ := hL.least r hr
      exact ge_of_tendsto' hlim fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro r
    unfold z
    split
    · rename_i hr
      rw [add_comm]
      exact (labelPacking hd hP hc hL hr).1
    · simpa using hrow.site r
  · intro r s hr hs hrs
    have h := (hrow.word [r, s] (by simp [hr, hs]) (by simpa using hrs)).1
    simp at h
    linarith
  · intro rs hr hsum
    obtain ⟨W, hW, hlim⟩ := order_five_short_word hL rs hr
    rw [show rs.map z = rs.map lam from List.map_congr_left fun r h => ite_eq_left (hr r h)]
    exact shortWord_bounds hd hC0 hCc.le (sub_nonneg.mpr (hrow.site 0)) hP.le_atTop hP.omits hC
      ((hW.and htarget).mono fun _ hn => ⟨hn.1.1, hn.1.2.trans (hsum.trans hn.2.symm)⟩)
      hlim (by simpa using hL.mass 0)

end Erdos361.Reciprocal
