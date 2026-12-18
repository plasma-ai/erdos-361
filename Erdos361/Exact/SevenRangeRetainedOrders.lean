module

public import Erdos361.UpperBound.Rows.Row16.FloorRetainedConductor
import all Erdos361.UpperBound.Rows.Row16.FloorRetainedOrders
import Erdos361.UpperBound.Rows.Row16.G15RetainedNine
import Erdos361.UpperBound.General.LabelRows
import Erdos361.Certificates.Row17DenseNormalize.Cover
import Erdos361.Exact.SevenRangeRetainedCap
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Normalized supports at the five remaining retained-prefix orders

Normalize the target by a unit and charge the least positive scale
of each occupied label. At order fourteen a cheap label seven instead
gives the order-seven tail directly.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row16 Certificates.Row16FloorRetained

/-- The retained orders other than seven fall strictly below the ramp
unless contraction gives a tail of multiples of seven. -/
theorem seven_range_retained_orders {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d : ℕ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hdCases : d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 14)
    (htail : LabelTail U S d 0 (3 / (5 * (d : ℝ)))) :
    P s < (2 * s - 1 / 6) / 7 ∨ d = 14 ∧ LabelTail U S 7 0 (4 / 35) := by
  classical
  have hd : 0 < d := by omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have hs : 0 ≤ s := by linarith only [hs₀]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  let H := 3 / (5 * (d : ℝ))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHsize : H ≤ 3 / 40 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have h : (8 : ℝ) ≤ d := by exact_mod_cast (show 8 ≤ d by omega)
    linarith only [h]
  obtain ⟨b₀, hb₀⟩ := eventually_targetLabel U d
  have hb_ne : b₀ ≠ 0 := fun h => by
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 := by simpa only [h] using hb₀
    linarith only [one_le_of_labelTail_target hP hb htail, hHsize]
  let b := d.gcd b₀.val
  have hbg : 0 < b := Nat.gcd_pos_of_pos_left _ hd
  have hbdiv : b ∣ d := Nat.gcd_dvd_left _ _
  have hblt : b < d := (Nat.le_of_dvd hd hbdiv).lt_of_ne (fun h => by
    have hf : b ∣ b₀.val := Nat.gcd_dvd_right d b₀.val
    rw [h] at hf
    exact hb_ne ((ZMod.val_eq_zero b₀).mp (Nat.eq_zero_of_dvd_of_lt hf (ZMod.val_lt b₀))))
  have hgcd : d.gcd 60 ∣ b := by
    obtain ⟨n, h60n, hbn⟩ := (h60.and hb₀).exists
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 60)).mpr ((Nat.gcd_dvd_right d 60).trans h60n)
  have hTarget := late_target hdCases hbg hblt hbdiv hgcd
  obtain ⟨u, hu⟩ := Certificates.Row17DenseNormalize.exists_unit (by omega : 7 ≤ d)
    (by omega : d ≤ 20) b₀ hb_ne
  let raw (r : ℕ) : ZMod d := (↑u⁻¹ : ZMod d) * (r : ZMod d)
  have hraw₀ : raw 0 = 0 := by simp [raw]
  have hraw_b : raw b = b₀ := by
    change (↑u⁻¹ : ZMod d) * (b : ZMod d) = b₀
    change (u : ZMod d) * b₀ = (b : ZMod d) at hu
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have hraw_val (r : ZMod d) : raw ((u : ZMod d) * r).val = r := by
    change (↑u⁻¹ : ZMod d) * (((u : ZMod d) * r).val : ZMod d) = r
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul]
  have hraw_nat {r : ℕ} (hr : r < d) : ((u : ZMod d) * raw r).val = r := by
    change ((u : ZMod d) * ((↑u⁻¹ : ZMod d) * (r : ZMod d))).val = r
    rw [← mul_assoc, Units.mul_inv, one_mul, ZMod.val_natCast_of_lt hr]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs d
  let E := (Finset.Ioo 0 d).filter fun r => 0 < μ (raw r)
  let w (r : ℕ) := lam (raw r)
  have hE : E ⊆ Finset.Ioo 0 d := Finset.filter_subset _ _
  have hPck (r : ℕ) (hr : r ∈ E) : w r + μ (raw r) ≤ s ∧ a ≤ w r :=
    labelPacking hd hP hs hL (Finset.mem_filter.mp hr).2
  have hcost (r : ℕ) (hr : r ∈ E) : LabelCost U S d (raw r) (w r) :=
    labelCost_of_leastScale hP.le_atTop hL (Finset.mem_filter.mp hr).2
  have hrNe (r : ℕ) (hr : r ∈ E) : raw r ≠ 0 := by
    intro h
    have hr' := Finset.mem_Ioo.mp (hE hr)
    have hEq := hraw_nat hr'.2
    rw [h, mul_zero, ZMod.val_zero] at hEq
    omega
  have hinj : Set.InjOn raw ↑E := fun x hx y hy heq => by
    have h₁ := hraw_nat (Finset.mem_Ioo.mp (hE hx)).2
    have h₂ := hraw_nat (Finset.mem_Ioo.mp (hE hy)).2
    rw [heq, h₂] at h₁
    exact h₁.symm
  have hsum : (d : ℝ) * P s = μ 0 + ∑ r ∈ E, μ (raw r) := by
    rw [← sum_labelMass hP.toIsProfile hL]
    let F := E.image raw
    have h₀ : 0 ∉ F := by
      rintro hf
      obtain ⟨r, hr, hz⟩ := Finset.mem_image.mp hf
      exact hrNe r hr hz
    calc
      _ = ∑ r ∈ insert 0 F, μ r := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr
        have hr₀ : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
        apply le_antisymm _ (labelMass_nonneg hL r)
        by_contra! hpos
        let j := ((u : ZMod d) * r).val
        have hjp : 0 < j := Nat.pos_of_ne_zero fun heq => by
          have heq' : raw j = r := hraw_val r
          rw [heq, hraw₀] at heq'
          exact hr₀ heq'.symm
        have hjE : j ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨hjp, ZMod.val_lt _⟩, (hraw_val r).symm ▸ hpos⟩
        exact hr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjE, hraw_val r⟩))
      _ = _ := by rw [Finset.sum_insert h₀, show F = E.image raw from rfl, Finset.sum_image hinj]
  have hzero := (labelMass_le_width hd hP hs hL 0).trans (max_le hs (sub_le_self s ha))
  have hwidth : (d : ℝ) * P s ≤ ((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r := by
    have hsum' := Finset.sum_le_sum (s := E) (f := fun r => μ (raw r)) (g := fun r => s - w r)
      (fun r hr => by linarith only [(hPck r hr).1])
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum'
    linarith only [hsum, hsum', hzero]
  have word_cost (word : List ℕ) (cost : ℕ → ℝ)
      (hcost : ∀ r ∈ word, LabelCost U S d (raw r) (cost r)) (hHit : word.sum % d = b) :
      1 - H ≤ (word.map cost).sum := by
    let r (i : Fin word.length) := raw word[i]
    let κ (i : Fin word.length) := cost word[i]
    have hsumWord : ∑ i, r i = b₀ := calc
      _ = raw word.sum := by
        have hget : (∑ i : Fin word.length, word[i]) = word.sum := by
          change (∑ i : Fin word.length, word.get i) = word.sum
          rw [← List.sum_ofFn, List.ofFn_get]
        simp only [r, raw, ← Finset.mul_sum, ← Nat.cast_sum, hget]
      _ = b₀ := by
        rw [show raw word.sum = raw b by
          simp only [raw, ← ZMod.natCast_mod word.sum d, hHit], hraw_b]
    have hsumCost : (∑ i, κ i) = (word.map cost).sum := by
      rw [← List.sum_ofFn, show List.ofFn κ = word.map cost from List.ofFn_getElem_eq_map word cost]
    exact (g15_word_budget hP hb₀ hH htail r κ
      (fun i => hcost word[i] (List.getElem_mem i.isLt)) hsumWord).trans_eq hsumCost
  let w' (r : ℕ) := if r = 0 then 0 else w r
  have hslot (r : ℕ) (hr : r ∈ insert 0 E) : w' r ≤ s ∧ LabelCost U S d (raw r) (w' r) := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa only [w', ite_true, hraw₀] using And.intro hs (labelCost_zero d (l := U) (S := S))
    · have hr' := (Finset.mem_Ioo.mp (hE hr)).1.ne'
      rw [show w' r = w r from ite_eq_right hr']
      exact ⟨by linarith only [(hPck r hr).1, labelMass_nonneg hL (raw r)], hcost r hr⟩
  have hpair : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, (x + y) % d ≠ b := by
    intro x hx y hy hHit
    have hB := word_cost [x, y] w' (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (hslot _ hx).2
      · rw [List.mem_singleton.mp hr]
        exact (hslot y hy).2) (by simpa using hHit)
    simp at hB
    linarith only [hB, (hslot x hx).1, (hslot y hy).1, hHsize, hs₁]
  have htriple : tripleRequired d = true →
      ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, ∀ z ∈ insert 0 E, (x + y + z) % d ≠ b := by
    intro hd' x hx y hy z hz hHit
    have hd₁ : d = 13 ∨ d = 14 := by simpa [tripleRequired] using hd'
    have hH' : H ≤ 3 / 65 := by rcases hd₁ with rfl | rfl <;> norm_num [H]
    have hB := word_cost [x, y, z] w' (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hslot _ hx).2
      · exact (hslot _ hy).2
      · exact (hslot _ hz).2) (by simpa [add_assoc] using hHit)
    simp at hB
    linarith only [hB, (hslot x hx).1, (hslot y hy).1, (hslot z hz).1, hH', hs₁]
  by_cases hearly : d = 14 ∧ 7 ∈ E ∧ w 7 ≤ 1 / 14
  · obtain ⟨rfl, h7, hw⟩ := hearly
    have h7raw : raw 7 = (7 : ZMod 14) := unit_mul_seven u⁻¹
    have h7cost := hcost 7 h7
    rw [h7raw] at h7cost
    exact Or.inr ⟨rfl, late_contracted_tail hw (by norm_num at htail ⊢; exact htail) h7cost⟩
  have hcert := retained_strict hTarget hE hpair htriple hs₀ hs₁
    (fun r hr => ha.trans (hPck r hr).2) (fun word hL hHit => word_cost word w
      (fun r hr => hcost r (hL r hr)) hHit)
    (fun hd7 h7 => le_of_lt (lt_of_not_ge fun h => hearly ⟨hd7, h7, h⟩))
  exact Or.inl (lt_of_mul_lt_mul_left (hwidth.trans_lt hcert) (Nat.cast_nonneg d))

end Erdos361.Reciprocal
