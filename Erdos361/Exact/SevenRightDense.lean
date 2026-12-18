module

public import Erdos361.Exact.SevenRightData
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.Exact.SevenRightSlope
import Erdos361.Exact.SevenRightCost
import Erdos361.Exact.SevenRightPair
import Erdos361.Exact.SevenRightWord
import all Erdos361.UpperBound.Rows.Row17.Dense
import Erdos361.Certificates.Row17DenseNormalize.Cover
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality with a dense shorter prefix on the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row17 Certificates.Row17Dense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- In the exceptional support two four-term words leave at most
half the zero-class deficit for the first site of label seven. -/
private theorem seven_right_contract {w : ℕ → ℝ} {z : ℝ}
    (hw : (14 : ℝ) * ((3 * s - 1 / 2) / 7) ≤ 6 * s - z / 2 -
      (w 3 + w 5 + w 7 + w 10 + w 12))
    (hc : ∀ word : List ℕ, (∀ r ∈ word, r ∈ ({3, 5, 7, 10, 12} : Finset ℕ)) →
      word.sum % 14 = 2 → 1 - z ≤ (word.map w).sum) : w 7 ≤ z / 2 := by
  have h₁ := hc [5, 5, 10, 10] (by simp) (by decide)
  have h₂ := hc [3, 3, 12, 12] (by simp) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h₁ h₂
  linarith

/-- Keep the individual packing inequalities in the Row 17 conductor
argument. At equality each active class fills its entire width. -/
private theorem seven_right_conductor {d : ℕ} (D : SevenRightData U S P a s)
    (hd₀ : 7 ≤ d) (hd₁ : d ≤ 20) (hdno : ¬ d ∣ 60)
    (hTail : LabelTail U S d 0 (ceiling d)) :
    SevenRightShape U S P s ∨ d = 14 ∧ LabelTail U S 7 0 (ceiling 7) := by
  classical
  have hP := D.hP
  have h60 := D.hS.mono (fun _ h => h.1)
  have hs₀ := D.hl
  have hs₁ := D.hu.le
  have hm := D.hm
  have hd : 0 < d := by omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hdC := ceiling_lt_fifth hd₀ hd₁
  obtain ⟨b₀, hb₀⟩ := eventually_targetLabel U d
  have hb_ne : b₀ ≠ 0 := fun h => by
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 := by simpa only [h] using hb₀
    linarith only [one_le_of_labelTail_target hP hb hTail, hdC]
  let b := d.gcd b₀.val
  have hbg : 0 < b := Nat.gcd_pos_of_pos_left _ hd
  have hbdiv : b ∣ d := Nat.gcd_dvd_left _ _
  have hblt : b < d := (Nat.le_of_dvd hd hbdiv).lt_of_ne (fun h => by
    have hf : b ∣ b₀.val := Nat.gcd_dvd_right d b₀.val
    rw [h] at hf
    exact hb_ne ((ZMod.val_eq_zero b₀).mp
      ((Nat.eq_zero_of_dvd_of_lt hf (ZMod.val_lt b₀)))))
  have hgcd : d.gcd 60 ∣ b := by
    obtain ⟨n, h60n, hbn⟩ := (h60.and hb₀).exists
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 60)).mpr ((Nat.gcd_dvd_right d 60).trans h60n)
  obtain ⟨u, hu⟩ := Certificates.Row17DenseNormalize.exists_unit hd₀ hd₁ b₀ hb_ne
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
  obtain ⟨z, hz₀, hzC, hzero, hZ⟩ := exists_denseZeroWidth hP hL hd (ceiling_nonneg hd hd₁)
    (by linarith only [hdC, hs₀]) (by linarith only [hdC]) hTail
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
    have heq := hraw_nat hr'.2
    rw [h, mul_zero, ZMod.val_zero] at heq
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
        have hr₀ : r ≠ 0 := fun h => hr (Finset.mem_insert.mpr (Or.inl h))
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
  have hwidth : (d : ℝ) * P s ≤ ((E.card : ℝ) + 1) * s - z / 2 - ∑ r ∈ E, w r := by
    have hsum' := Finset.sum_le_sum (s := E) (f := fun r => μ (raw r)) (g := fun r => s - w r)
      (fun r hr => by linarith only [(hPck r hr).1])
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum'
    linarith only [hsum, hsum', hzero]
  have hmiss : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, (x + y) % d ≠ b := by
    let w' (r : ℕ) := if r = 0 then 0 else w r
    have hslot (r : ℕ) (hr : r ∈ insert 0 E) :
        w' r ≤ s ∧ LabelCost U S d (raw r) (w' r) := by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · simpa only [w', ite_true, hraw₀] using And.intro hs (labelCost_zero d (l := U) (S := S))
      · have hr' := (Finset.mem_Ioo.mp (hE hr)).1.ne'
        rw [show w' r = w r from ite_eq_right hr']
        exact ⟨by linarith only [(hPck r hr).1, labelMass_nonneg hL (raw r)], hcost r hr⟩
    intro x hx y hy hxy
    have hxy' : raw x + raw y = b₀ := by
      change (↑u⁻¹ : ZMod d) * (x : ZMod d) + (↑u⁻¹ : ZMod d) * (y : ZMod d) = b₀
      rw [← mul_add, ← Nat.cast_add, ← ZMod.natCast_mod (x + y) d, hxy]
      exact hraw_b
    have hword := dense_word_cost (r := ![raw x, raw y]) (w := ![w' x, w' y]) hP hz₀ hb₀ hZ
      (fun i => by
        fin_cases i
        · exact (hslot x hx).2
        · exact (hslot y hy).2)
      (by simpa [Fin.sum_univ_two] using hxy')
    simp [Fin.sum_univ_two] at hword
    linarith only [hword, (hslot x hx).1, (hslot y hy).1, hs₁, hzC, hdC]
  have hword (word : List ℕ) (hwordE : ∀ r ∈ word, r ∈ E) (hHit : word.sum % d = b) :
      1 - z ≤ (word.map w).sum := by
    let r (i : Fin word.length) := raw word[i]
    let κ (i : Fin word.length) := w word[i]
    have hsumWord : ∑ i, r i = b₀ := calc
      _ = raw word.sum := by
        have hget : (∑ i : Fin word.length, word[i]) = word.sum := by
          change (∑ i : Fin word.length, word.get i) = word.sum
          rw [← List.sum_ofFn, List.ofFn_get]
        simp only [r, raw, ← Finset.mul_sum, ← Nat.cast_sum, hget]
      _ = b₀ := by
        rw [show raw word.sum = raw b by simp only [raw, ← ZMod.natCast_mod word.sum d, hHit], hraw_b]
    have hsumCost : (∑ i, κ i) = (word.map w).sum := by
      rw [← List.sum_ofFn, show List.ofFn κ = word.map w from List.ofFn_getElem_eq_map word w]
    exact (dense_word_cost hP hz₀ hb₀ hZ
      (fun i : Fin word.length => hcost word[i] (hwordE _ (List.getElem_mem i.isLt))) hsumWord).trans_eq hsumCost

  rw [hm] at hwidth
  by_cases hx : Exceptional d b E
  · obtain ⟨rfl, hb, hE₁₄⟩ := hx
    have h7 : 7 ∈ E := by rw [hE₁₄]; simp
    have hw7 : w 7 ≤ ceiling 14 / 2 := by
      rw [hE₁₄] at hwidth hword
      rw [hb] at hword
      norm_num [Finset.sum_insert] at hwidth
      have hw := seven_right_contract (s := s) (z := z) (by linarith only [hwidth]) hword
      linarith only [hw, hzC]
    have h7raw : raw 7 = (7 : ZMod 14) := unit_mul_seven u⁻¹
    have h7cost := hcost 7 h7
    rw [h7raw] at h7cost
    exact Or.inr ⟨rfl, contracted_tail hw7 hTail h7cost⟩
  have hc : Cap d b E := densePrefix_cap hd₀ hd₁ hdno hbg hblt hbdiv hgcd hE hmiss
  have hn (r : ℕ) (hr : r ∈ E) := D.ha.trans (hPck r hr).2
  have hcap := (hc hs₀ hs₁ hz₀ hzC hn hword).resolve_right (fun h => hx h.1)
  have heq := le_antisymm hcap hwidth
  have hfill : ∀ r ∈ E, w r + μ (raw r) = s := by
    intro r hr
    by_contra h
    have hlt := Finset.sum_lt_sum (s := E) (f := fun i => μ (raw i)) (g := fun i => s - w i)
      (fun i hi => by linarith only [(hPck i hi).1])
      ⟨r, hr, by linarith only [lt_of_le_of_ne (hPck r hr).1 h]⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
    rw [hm] at hsum
    linarith only [hsum, heq, hlt, hzero]
  have hstrong (l : List ℕ) (hl : ∀ r ∈ l, r ∈ E) (hb : l.sum % d = b) :
      1 ≤ (l.map w).sum := by
    have hk : 3 ≤ l.length := by
      match l with
      | [] => simp at hb; omega
      | [i] => exact (hmiss i (Finset.mem_insert_of_mem (hl i (by simp))) 0
          (Finset.mem_insert_self _ _) (by simpa using hb)).elim
      | [i, j] => exact (hmiss i (Finset.mem_insert_of_mem (hl i (by simp))) j
          (Finset.mem_insert_of_mem (hl j (by simp))) (by simpa using hb)).elim
      | _ :: _ :: _ :: _ => simp
    have ht : (l.map raw).sum = b₀ := by
      have hraw : (l.map raw).sum = raw l.sum := by
        clear hb hl hk
        induction l with
        | nil => simp [hraw₀]
        | cons i t ih => simp only [List.map_cons, List.sum_cons, ih, raw, Nat.cast_add, mul_add]
      rw [hraw, show raw l.sum = raw b by simp only [raw, ← ZMod.natCast_mod l.sum d, hb], hraw_b]
    have hfull : ∀ r ∈ l.map raw, 0 < μ r ∧ lam r + μ r = s := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact ⟨(Finset.mem_filter.mp (hl i hi)).2, hfill i (hl i hi)⟩
    have ht' := seven_right_word hP hL hb₀ hs₀ (l.map raw) (by simpa using hk) ht hfull
    rw [List.map_map] at ht'
    exact ht'
  have hc₀ := (hc hs₀ hs₁ le_rfl (hz₀.trans hzC) hn
    (fun l hmem hb => by simpa using hstrong l hmem hb)).resolve_right (fun h => hx h.1)
  have he : ((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r = (d : ℝ) * ((3 * s - 1 / 2) / 7) :=
    by linarith only [hc₀, heq, hz₀]
  have hle := seven_right_sum hd₀ hd₁ hs₀ hs₁ hc hx hn hstrong he
  have hseven : d = 7 := by
    rcases hs₀.eq_or_lt with he' | hl
    · apply seven_right_cost hd₀ hd₁ hdno hbg hblt hbdiv hgcd hE hmiss hn hstrong _ _ hle
      · intro x hx y hy hxy
        have hzero' : μ (raw x + raw y) = 0 := by
          have hraw : raw x + raw y = raw ((x + y) % d) := by
            simp only [raw, ZMod.natCast_mod, Nat.cast_add, mul_add]
          rw [hraw]
          apply le_antisymm _ (labelMass_nonneg hL _)
          by_contra! hpos
          have hne : (x + y) % d ≠ 0 := fun h => hxy (Finset.mem_insert.mpr (Or.inl h))
          exact hxy (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hne, Nat.mod_lt _ hd⟩, hpos⟩))
        exact hs₀.trans (seven_right_pair hP hL hd _ _
          (Finset.mem_filter.mp hx).2 (hfill y hy) hzero')
      · rw [← he'] at he
        linarith only [he]
    · exact seven_right_slope hd₀ hl hc hx hn hstrong (hz₀.trans hzC) he hle
  have hzero' : μ 0 = s := by
    have hsum' := Finset.sum_congr (s₁ := E) (s₂ := E) rfl
      (f := fun r => μ (raw r)) (g := fun r => s - w r)
      (fun r hr => by linarith only [hfill r hr])
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum'
    rw [hm] at hsum
    linarith only [he, hsum, hsum']
  subst d
  exact Or.inl (Or.inr ⟨μ, lam, hL, hzero'⟩)

/-- A dense prefix forces the zero class modulo seven to be full. -/
theorem seven_right_dense (D : SevenRightData U S P a s) (hs : ¬ SparsePrefix P s) :
    SevenRightShape U S P s := by
  unfold SparsePrefix at hs
  push Not at hs
  obtain ⟨A, hA₀, hAs, hA⟩ := hs
  obtain ⟨d, hd₀, hd₁, hno, htail⟩ := densePrefix_tail D.hP
    (D.hS.mono fun _ h => h.1) hA₀ (hAs.trans D.hu.le) hA
  rcases seven_right_conductor D hd₀ hd₁ hno htail with h | ⟨_, h7⟩
  · exact h
  exact (seven_right_conductor D (by decide) (by decide) (by decide) h7).resolve_right
    (fun h => by have := h.1; omega)

end Erdos361.Reciprocal
