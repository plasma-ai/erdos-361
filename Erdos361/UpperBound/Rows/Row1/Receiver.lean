module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Receiver exclusions for the step-three donor of Row 1 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row1

open Shared

private theorem receiver_hole {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a L R lo hi : ℝ} {D : ℕ → ℕ} {E : ℕ → ℝ} {r c : ZMod 3} {j : ℕ}
    (hP : StandingProfile U S P a) (ht : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0)
    (hD : Tendsto (fun n => (D n : ℝ) / n) U (𝓝 L))
    (hE : Tendsto (fun n => E n / n) U (𝓝 R))
    (hfill : ∀ᶠ n in U, ∀ w : ℕ, (w : ZMod 3) = r → D n ≤ w → (w : ℝ) ≤ E n → w ∈ S n)
    (hclass : r + j * c = 0) (hlo : 1 - R < j * lo) (hhi : j * hi < 1 - L) :
    ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 3) = c → ¬ (lo * n ≤ z ∧ (z : ℝ) ≤ hi * n) := by
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hDL := hD.eventually (gt_mem_nhds (show L < 1 - j * hi by linarith))
  have hER := hE.eventually (lt_mem_nhds (show 1 - j * lo < R by linarith))
  filter_upwards [ht, hfill, hDL, hER, hpos, hP.omits] with n hn hfill hD hE hn0 hno
  rintro z hzS hzc ⟨hzlo, hzhi⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hleft := (div_lt_iff₀ hn').mp hD
  have hright := (lt_div_iff₀ hn').mp hE
  have hl : (D n : ℝ) + (j : ℝ) * z ≤ n := by
    nlinarith only [hleft, mul_le_mul_of_nonneg_left hzhi (Nat.cast_nonneg j)]
  have hle : D n + j * z ≤ n := by exact_mod_cast hl
  have hjz : j * z ≤ n := by omega
  have hclass' : ((n - j * z : ℕ) : ZMod 3) = r := by
    rw [Nat.cast_sub hjz, Nat.cast_mul, hn, hzc, sub_eq_iff_eq_add, hclass]
  have hr : ((n - j * z : ℕ) : ℝ) ≤ E n := by
    rw [Nat.cast_sub hjz, Nat.cast_mul]
    nlinarith only [hright, mul_le_mul_of_nonneg_left hzlo (Nat.cast_nonneg j)]
  have hw := hfill (n - j * z) hclass' (by omega) hr
  have hsum : n - j * z + j * z ∈ S n :=
    (S n).add_mem hw (by simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem hzS j)
  rw [Nat.sub_add_cancel hjz] at hsum
  exact hno hsum

private theorem receiver_card {n : ℕ} {lo hi : ℝ} (hle : lo ≤ hi) (A : Finset ℕ) (r : ZMod 3)
    (hA : ∀ z ∈ A, lo * n ≤ (z : ℝ) ∧ (z : ℝ) ≤ hi * n ∧ (z : ZMod 3) = r) :
    (3 : ℝ) * A.card ≤ (hi - lo) * n + 3 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith [mul_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg n)]
  let l := ⌈lo * n⌉₊
  let u := ⌊hi * n⌋₊
  have hu0 : 0 ≤ hi * n := by
    obtain ⟨z, hz⟩ := hne
    exact (Nat.cast_nonneg z).trans (hA z hz).2.1
  have hmem (z : ℕ) (hz : z ∈ A) : l ≤ z ∧ z ≤ u ∧ (z : ZMod 3) = r :=
    ⟨Nat.ceil_le.mpr (hA z hz).1, Nat.le_floor (hA z hz).2.1, (hA z hz).2.2⟩
  have hlu : l ≤ u := by
    obtain ⟨z, hz⟩ := hne
    exact (hmem z hz).1.trans (hmem z hz).2.1
  have hcount : (3 : ℝ) * A.card ≤ (↑(u - l : ℕ) : ℝ) + 3 := by
    exact_mod_cast card_mul_le_of_same_label (by decide : 0 < (3 : ℕ)) A r hmem
  rw [Nat.cast_sub hlu] at hcount
  linarith [Nat.le_ceil (lo * n), Nat.floor_le hu0]

/-- With step three and parameter one, the donor intervals exclude enough receivers even when
the least element has a nonzero class modulo three. -/
theorem stepThree_receivers {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b : ℝ} {r : ZMod 3} {D : ℕ → ℕ → ℕ} {E : ℕ → ℕ → ℝ}
    (hP : StandingProfile U S P a) (ht : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 0)
    (ha : 33 / 400 ≤ a) (ha' : a ≤ 67 / 770) (hr : r ≠ 0)
    (hbl : a + 3 * (1 / 20 - a / 2) ≤ b)
    (hbu : a + b ≤ 4 * (79 / 280 - a - 1 / 20) / 3)
    (hm : 1 / 20 - a / 2 < P (79 / 280 - 2 * a))
    (hD : ∀ h : ℕ, Tendsto (fun n => (D h n : ℝ) / n) U
      (𝓝 (((h : ℝ) - 2) * a + 2 * b - 6 * P (79 / 280 - 2 * a))))
    (hE : ∀ h : ℕ, Tendsto (fun n => E h n / n) U
      (𝓝 (((h : ℝ) - 2) * b + 2 * a + 6 * P (79 / 280 - 2 * a))))
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ w : ℕ,
      (w : ZMod 3) = h * r → D h n ≤ w → (w : ℝ) ≤ E h n → w ∈ S n)
    (hpure : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → (z : ℝ) ≤ (27 / 250 : ℝ) * n →
      (z : ZMod 3) = r) :
    P (79 / 280) ≤ 1 / 20 := by
  classical
  have hole (h j : ℕ) (hh : 2 ≤ h) (c : ZMod 3) (hc : h * r + j * c = 0)
      (lo hi : ℝ)
      (hl : 1 - (((h : ℝ) - 2) * b + 2 * a + 6 * P (79 / 280 - 2 * a)) < j * lo)
      (hu : j * hi < 1 - (((h : ℝ) - 2) * a + 2 * b - 6 * P (79 / 280 - 2 * a))) :=
    receiver_hole hP ht (hD h) (hE h) (hfill h hh) hc hl hu
  have mul_class (h j : ℕ) (c : ZMod 3) (hc : (h : ZMod 3) + j * c = 0) :
      h * r + j * (c * r) = 0 := by
    rw [← mul_assoc, ← add_mul, hc, zero_mul]
  have h1 := hole 5 4 (by decide) r (by simpa using mul_class 5 4 1 (by decide))
    (117 / 1000) (13 / 100) (by norm_num; linarith) (by norm_num; linarith)
  have h2 := hole 6 3 (by decide) r (by simpa using mul_class 6 3 1 (by decide))
    (13 / 100) (3 / 20) (by norm_num; linarith) (by norm_num; linarith)
  have h3 := hole 7 2 (by decide) r (by simpa using mul_class 7 2 1 (by decide))
    (3 / 20) (19 / 100) (by norm_num; linarith) (by norm_num; linarith)
  have h4 := hole 8 1 (by decide) r (by simpa using mul_class 8 1 1 (by decide))
    (19 / 100) (79 / 280) (by norm_num; linarith) (by norm_num; linarith)
  have h5 := hole 9 1 (by decide) 0 (by simpa using mul_class 9 1 0 (by decide))
    (27 / 250) (21 / 100) (by norm_num; linarith) (by norm_num; linarith)
  have h6 := hole 6 2 (by decide) 0 (by simpa using mul_class 6 2 0 (by decide))
    (21 / 100) (47 / 200) (by norm_num; linarith) (by norm_num; linarith)
  have h7 := hole 3 3 (by decide) 0 (by simpa using mul_class 3 3 0 (by decide))
    (47 / 200) (49 / 200) (by norm_num; linarith) (by norm_num; linarith)
  have h8 := hole 8 2 (by decide) (2 * r) (mul_class 8 2 2 (by decide))
    (27 / 250) (7 / 50) (by norm_num; linarith) (by norm_num; linarith)
  have h9 := hole 6 3 (by decide) (2 * r) (mul_class 6 3 2 (by decide))
    (7 / 50) (3 / 20) (by norm_num; linarith) (by norm_num; linarith)
  have h10 := hole 4 4 (by decide) (2 * r) (mul_class 4 4 2 (by decide))
    (3 / 20) (81 / 500) (by norm_num; linarith) (by norm_num; linarith)
  have h11 := hole 5 2 (by decide) (2 * r) (mul_class 5 2 2 (by decide))
    (47 / 200) (79 / 280) (by norm_num; linarith) (by norm_num; linarith)
  have hlimits := (hP.tendsto (79 / 280)).const_mul (3 : ℝ)
  have herror := (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)).mono_left hP.le_atTop
  have hbound : (3 : ℝ) * P (79 / 280) ≤ 29 / 200 := by
    apply le_of_tendsto_of_tendsto hlimits (show Tendsto (fun n : ℕ => (29 / 200 : ℝ) + 9 / n) U
      (𝓝 (29 / 200)) from by simpa only [add_zero] using tendsto_const_nhds.add herror)
    have hmin := hP.scale.eventually (lt_mem_nhds (show (103 / 1250 : ℝ) < a by linarith))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hpure, hmin,
      hP.le_atTop (eventually_gt_atTop 0)] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hpure hmin hn
    let A := (Finset.Icc 1 ⌊(79 / 280 : ℝ) * n⌋₊).filter (· ∈ S n)
    let B := A.filter fun z : ℕ => (z : ZMod 3) = r
    let C := A.filter fun z : ℕ => (z : ZMod 3) = 0
    let F := A.filter fun z : ℕ => (z : ZMod 3) = 2 * r
    have hA (z : ℕ) (hz : z ∈ A) : 0 < z ∧ z ∈ S n ∧ (z : ℝ) ≤ (79 / 280 : ℝ) * n := by
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨(Finset.mem_Icc.mp hzI).1, hzS, (Nat.cast_le.mpr (Finset.mem_Icc.mp hzI).2).trans
        (Nat.floor_le (by positivity))⟩
    -- The holes leave one enclosing interval for each of the three classes.
    have hB := receiver_card (n := n) (by norm_num : (103 / 1250 : ℝ) ≤ 117 / 1000) B r (by
      intro z hz
      obtain ⟨hzA, hzr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz0, hzS, hzhi⟩ := hA z hzA
      have hzlo : (leastPositive (S n) : ℝ) ≤ z := Nat.cast_le.mpr (Nat.sInf_le ⟨hz0, hzS⟩)
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmin' := (lt_div_iff₀ hn').mp hmin
      refine ⟨by linarith only [hmin', hzlo], ?_, hzr⟩
      have hx1 := h1 z hzS hzr
      have hx2 := h2 z hzS hzr
      have hx3 := h3 z hzS hzr
      have hx4 := h4 z hzS hzr
      simp only [not_and_or, not_le] at hx1 hx2 hx3 hx4
      rcases hx1 with h | h <;> rcases hx2 with h' | h' <;>
        rcases hx3 with h'' | h'' <;> rcases hx4 with h''' | h''' <;> linarith)
    have hC := receiver_card (n := n) (by norm_num : (49 / 200 : ℝ) ≤ 79 / 280) C 0 (by
      intro z hz
      obtain ⟨hzA, hzr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz0, hzS, hzhi⟩ := hA z hzA
      have hlow : (27 / 250 : ℝ) * n < z := by
        by_contra! hz
        exact hr ((hpure z hzS hz0 hz).symm.trans hzr)
      refine ⟨?_, hzhi, hzr⟩
      have hx5 := h5 z hzS hzr
      have hx6 := h6 z hzS hzr
      have hx7 := h7 z hzS hzr
      simp only [not_and_or, not_le] at hx5 hx6 hx7
      rcases hx5 with h | h <;> rcases hx6 with h' | h' <;>
        rcases hx7 with h'' | h'' <;> linarith)
    have hF := receiver_card (n := n) (by norm_num : (81 / 500 : ℝ) ≤ 47 / 200) F (2 * r) (by
      intro z hz
      obtain ⟨hzA, hzr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz0, hzS, hzhi⟩ := hA z hzA
      have hlow : (27 / 250 : ℝ) * n < z := by
        by_contra! hz
        apply hr
        have heq : 2 * r = r := hzr.symm.trans (hpure z hzS hz0 hz)
        exact add_left_cancel (show r + r = r + 0 by simpa only [two_mul, add_zero] using heq)
      refine ⟨?_, ?_, hzr⟩
      · have hx8 := h8 z hzS hzr
        have hx9 := h9 z hzS hzr
        have hx10 := h10 z hzS hzr
        simp only [not_and_or, not_le] at hx8 hx9 hx10
        rcases hx8 with h | h <;> rcases hx9 with h' | h' <;>
          rcases hx10 with h'' | h'' <;> linarith
      · have hx11 := h11 z hzS hzr
        simp only [not_and_or, not_le] at hx11
        rcases hx11 with h | h <;> linarith)
    have hclasses : ∀ r w : ZMod 3, r ≠ 0 → w = r ∨ w = 0 ∨ w = 2 * r := by decide +kernel
    have hcover : A ⊆ B ∪ C ∪ F := by
      intro z hz
      simpa only [B, C, F, Finset.mem_union, Finset.mem_filter, hz, true_and, or_assoc] using
        hclasses r (z : ZMod 3) hr
    have hcard : A.card ≤ B.card + C.card + F.card := calc
      A.card ≤ (B ∪ C ∪ F).card := Finset.card_le_card hcover
      _ ≤ (B ∪ C).card + F.card := Finset.card_union_le _ _
      _ ≤ B.card + C.card + F.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcard' : (A.card : ℝ) ≤ B.card + C.card + F.card := by exact_mod_cast hcard
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change 3 * ((A.card : ℝ) / n) ≤ (29 / 200 : ℝ) + 9 / n
    calc
      3 * ((A.card : ℝ) / n) = (3 * (A.card : ℝ)) / n := by rw [mul_div_assoc]
      _ ≤ ((29 / 200 : ℝ) * n + 9) / n := by
        apply (div_le_div_iff_of_pos_right hn').mpr
        linarith only [hB, hC, hF, hcard', hn']
      _ = (29 / 200 : ℝ) + 9 / n := by rw [add_div, mul_div_cancel_right₀ _ hn'.ne']
  linarith

end Erdos361.Row1
