module

public import Erdos361.UpperBound.Rows.Row17.Conductor
public import Erdos361.UpperBound.Rows.Row17.DensePhysical
import Erdos361.Certificates.Row17Dense.Cover
import Erdos361.Certificates.Row17DenseNormalize.Cover
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Eliminate dense retained prefixes with the finite support cap -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361.Row17

open Certificates.Row17Dense

private theorem ceiling_nonneg {d : ℕ} (hd : 0 < d) (hd₁ : d ≤ 20) :
    0 ≤ ceiling d := by
  have h : (1679 : ℝ) / (1600 * 20) ≤ 1679 / (1600 * (d : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd₁) (by norm_num))
  unfold ceiling
  linarith only [h, show (0 : ℝ) ≤ d / 1679 by positivity]

private theorem unit_mul_seven (u : (ZMod 14)ˣ) : (u : ZMod 14) * 7 = 7 := by
  let m := (u : ZMod 14).val
  have hm : (m : ZMod 14) = (u : ZMod 14) := ZMod.natCast_zmod_val _
  have hcop : m.Coprime 14 :=
    (ZMod.isUnit_iff_coprime m 14).mp (hm.symm ▸ u.isUnit)
  have hodd : m % 2 = 1 := by
    by_contra h
    have hm₂ : 2 ∣ m := by omega
    have hdiv := Nat.dvd_gcd hm₂ (by decide : 2 ∣ 14)
    rw [show m.gcd 14 = 1 from hcop] at hdiv
    exact (by decide : ¬ 2 ∣ 1) hdiv
  have hmod : (m * 7) % 14 = 7 := by omega
  rw [← hm, ← show ((7 : ℕ) : ZMod 14) = 7 from rfl, ← Nat.cast_mul,
    ← ZMod.natCast_mod (m * 7) 14, hmod]

private theorem contracted_tail {U : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {w : ℝ}
    (hw : w ≤ ceiling 14 / 2) (h0 : LabelTail U S 14 0 (ceiling 14))
    (h7 : LabelCost U S 14 7 w) : LabelTail U S 7 0 (ceiling 7) := by
  have h0C := ceiling_nonneg (d := 14) (by decide) (by decide)
  have h7' : LabelTail U S 14 7 (ceiling 14 + w) := by
    simpa only [zero_add] using labelTail_add_labelCost h0C h0 h7
  intro ε hε
  filter_upwards [h0 ε hε, h7' ε hε] with n hn₀ hn₇
  intro x hx hbound
  have hx₇ := (ZMod.natCast_eq_zero_iff x 7).mp hx
  have hmod : x % 14 = 0 ∨ x % 14 = 7 := by omega
  rcases hmod with hm | hm
  · have hc : ceiling 14 + ε ≤ ceiling 7 + ε := by
      linarith only [h0C, contraction_ceiling]
    exact hn₀ x (by rw [← ZMod.natCast_mod x 14, hm, Nat.cast_zero])
      ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans hbound)
  · have hc : ceiling 14 + w + ε ≤ ceiling 7 + ε := by
      linarith only [hw, contraction_ceiling]
    exact hn₇ x (by rw [← ZMod.natCast_mod x 14, hm]; rfl)
      ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)).trans hbound)

/-- Apply the exact dense-prefix packing to a physical zero tail. The only possible
exception produces an order-seven zero tail. -/
theorem dense_conductor_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d : ℕ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (ha : 0 ≤ a) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hd₀ : 7 ≤ d) (hd₁ : d ≤ 20) (hdno : ¬ d ∣ 60)
    (hTail : LabelTail U S d 0 (ceiling d)) :
    P s ≤ bound s ∨ d = 14 ∧ LabelTail U S 7 0 (ceiling 7) := by
  classical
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
  have hcert := densePrefix_cap hd₀ hd₁ hdno hbg hblt hbdiv hgcd hE hmiss hs₀ hs₁ hz₀ hzC
    (fun r hr => ha.trans (hPck r hr).2) hword
  rcases hcert with h | ⟨hExceptional, h⟩
  · exact Or.inl (le_of_mul_le_mul_left (hwidth.trans h) (Nat.cast_pos.mpr hd))
  by_cases hB : P s ≤ bound s
  · exact Or.inl hB
  obtain ⟨rfl, _, hE₁₄⟩ := hExceptional
  have h7 : 7 ∈ E := by rw [hE₁₄]; simp
  have hw7 : w 7 ≤ ceiling 14 / 2 := by
    unfold bound at hB
    push Not at hB
    norm_num only [Nat.cast_ofNat] at hwidth
    linarith only [hB, hwidth, h, hzC]
  have h7raw : raw 7 = (7 : ZMod 14) := unit_mul_seven u⁻¹
  have h7cost := hcost 7 h7
  rw [h7raw] at h7cost
  exact Or.inr ⟨rfl, contracted_tail hw7 hTail h7cost⟩

/-- Under Row 17 cutoff excess, every retained prefix satisfies the sparse cap. -/
theorem sparse_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (ha : 0 ≤ a) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hex : bound s < P s) : SparsePrefix P s := by
  intro A hA₀ hAs
  by_contra! hA
  obtain ⟨d, hd₀, hd₁, hno, htail⟩ := densePrefix_tail hP h60 hA₀ (hAs.trans hs₁) hA
  rcases dense_conductor_cap hP h60 ha hs₀ hs₁ hd₀ hd₁ hno htail with h | ⟨_, h7⟩
  · exact hex.not_ge h
  rcases dense_conductor_cap hP h60 ha hs₀ hs₁ (by decide) (by decide) (by decide) h7 with h | ⟨he, _⟩
  · exact hex.not_ge h
  · omega

end Erdos361.Row17
