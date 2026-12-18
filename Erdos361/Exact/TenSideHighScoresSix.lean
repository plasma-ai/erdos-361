module

public import Erdos361.Exact.TenSideHighData
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sixfold window at equality on the order-ten plateau

The target is divisible by eleven, so this quotient cannot occur.
For the three remaining ranges of orders, the sixfold and fivefold
tails leave strictly less than the prescribed mass.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open A1 Shared

theorem ten_side_high_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TenSideHighData U S P a) (ha' : a ≤ 4 / 55) :
    windowMass P a (67 / 220 - 2 * a) ≤ a / 6 := by
  have hP := D.hP
  have ha := D.ha
  have hH := D.hm
  have h420 : ∀ᶠ n in U, 420 ∣ n := D.hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  by_contra! hviol
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  obtain ⟨e, T, b, w, B, he, he420, hlo6, hhi6, heven, h0B, hwB, hbB, hgrow, hT, hz, hfix⟩ :=
    exists_sixfoldIndex hP (leastPositive_actualPeriod hP ha0) h420 (by linarith) (by linarith)
      hviol
  have : NeZero e := ⟨he.ne'⟩
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hfix.mono fun _ h => h.1
  have hfix4 : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧
      e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B :=
    hfix.mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hfix5 := hfix.mono fun _ h => h.2
  have hlab : ∀ᶠ n : ℕ in U, ∀ y ∈ S n, y ≤ T n → (y : ZMod e) ∈ B := by
    filter_upwards [hfix4] with n hn y hy hyT
    obtain ⟨-, -, hdvd, hBn⟩ := hn
    rw [← hBn]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hy hyT, ZMod.cast_natCast hdvd y⟩
  -- The deficit `s = |B| a - e Z(t)` is below `(6|B| - e) a / 6`.
  have hs6 : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) <
      (6 * (B.card : ℝ) - e) * a := by
    have := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he)
    linarith
  have hd (d : ℕ) (hk : 6 * B.card = e + d) : 6 * (B.card : ℝ) - e = d := by
    have : ((6 * B.card : ℕ) : ℝ) = (e + d : ℕ) := by rw [hk]
    push_cast at this
    linarith
  rcases sixfold_orders he420 hlo6 hhi6 heven with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨hk, he17⟩ |
    ⟨hk, he16⟩ | ⟨hk, he27⟩
  · -- `e = 9`.
    obtain ⟨r, hr, rfl⟩ := exists_pair_zero h0B hk
    obtain ⟨n, hbn, hn⟩ := (hb.and h420).exists
    have h3 : ((3 * n : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ 9).mpr (by omega)
    push_cast at h3
    exact hbB (nine r b hr (by rw [← hbn]; exact h3))
  · -- `e = 11`.
    obtain ⟨n, hbn, hn⟩ := (hb.and D.hS).exists
    apply hbB
    rw [← hbn, (ZMod.natCast_eq_zero_iff n 11).mpr ((by decide : 11 ∣ 4620).trans hn.1)]
    simpa using Finset.nsmul_mem_nsmul (n := 6) h0B
  · -- `6|B| = e + 1`, `e ≥ 17`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) < a := by
      have := hd 1 hk
      push_cast at this
      rw [this, one_mul] at hs6
      exact hs6
    have h6 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 6 • B →
        (1 - 15649 / 55000 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 0)
        (H₀ := 1 - 15649 / 55000) (by push_cast; linarith)
        (by push_cast; linarith)
    have h5 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 5 • B →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 2) (q := 1)
        (H₀ := 1 - 67 / 220) (by push_cast; linarith)
        (by push_cast; linarith)
    have hcap := prefix_le_window hP hT hlab ha0.le (y := 7 / 44) (by linarith) (by linarith)
    have hL6 := layer_le_card hP hb h6 (l := 7 / 44) (m := 15649 / 55000) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5 (l := 15649 / 55000) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hL6 hL5
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hcap (α := 1 / 6) (β := 1 / 6) (e₀ := 17)
      (by have : ((6 * B.card : ℕ) : ℝ) = (e + 1 : ℕ) := by rw [hk]
          push_cast at this; linarith) (by norm_num) he17 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL6 (α := 0) (β := 4) (e₀ := 17)
      (by have : e - (6 • B).card ≤ 4 := by omega
          have h' : ((e - (6 • B).card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
          linarith) (by norm_num) he17 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 19 / 6) (e₀ := 17)
      (by have : 6 * (e - (5 • B).card) ≤ e + 19 := by omega
          have h' : ((6 * (e - (5 • B).card) : ℕ) : ℝ) ≤ (e + 19 : ℕ) := by exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he17 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3
    linarith
  · -- `6|B| = e + 2`, `e ≥ 16`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) < 2 * a := by
      have := hd 2 hk
      push_cast at this
      rw [this] at hs6
      exact hs6
    have h6 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 6 • B →
        (1 - 3013 / 13750 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 3) (q := 0)
        (H₀ := 1 - 3013 / 13750) (by push_cast; linarith)
        (by push_cast; linarith)
    have h6' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (6 • B).erase (6 • w) →
        (1 - 13251 / 55000 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 6)
        (H₀ := 1 - 13251 / 55000) (by norm_num)
        (by push_cast; linarith)
    have h5 : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ 5 • B →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      pair_tail he hl hT hP.scale hz hfix4 (m := 2) (q := 1)
        (H₀ := 1 - 67 / 220) (by push_cast; linarith)
        (by push_cast; linarith)
    have hcap := prefix_le_window hP hT hlab ha0.le (y := 7 / 44) (by linarith) (by linarith)
    have hL6 := layer_le_card hP hb h6 (l := 7 / 44) (m := 3013 / 13750) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL6' := layer_le_card hP hb h6' (l := 3013 / 13750) (m := 13251 / 55000) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5 (l := 13251 / 55000) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hL6 hL6' hL5
    rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)] at hL6'
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hcap (α := 1 / 6) (β := 1 / 3) (e₀ := 16)
      (by have : ((6 * B.card : ℕ) : ℝ) = (e + 2 : ℕ) := by rw [hk]
          push_cast at this; linarith) (by norm_num) he16 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL6 (α := 0) (β := 3) (e₀ := 16)
      (by have : e - (6 • B).card ≤ 3 := by omega
          have h' : ((e - (6 • B).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
          linarith) (by norm_num) he16 (by norm_num) (by norm_num)
    have c3 := le_of_mul_card_le hL6' (α := 0) (β := 4) (e₀ := 16)
      (by have : e - ((6 • B).card - 1) ≤ 4 := by omega
          have h' : ((e - ((6 • B).card - 1) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast this
          linarith) (by norm_num) he16 (by norm_num) (by norm_num)
    have c4 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 14 / 6) (e₀ := 16)
      (by have : 6 * (e - (5 • B).card) ≤ e + 14 := by omega
          have h' : ((6 * (e - (5 • B).card) : ℕ) : ℝ) ≤ (e + 14 : ℕ) := by exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he16 (by norm_num) (by norm_num)
    push_cast at c1 c2 c3 c4
    linarith
  · -- `6|B| = e + 3`, `e ≥ 27`.
    have hs : 6 * ((B.card : ℝ) * a - e * windowMass P a (67 / 220 - 2 * a)) < 3 * a := by
      have := hd 3 hk
      push_cast at this
      rw [this] at hs6
      exact hs6
    have h6' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (6 • B).erase (6 • w) →
        (1 - 20507 / 110000 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 6)
        (H₀ := 1 - 20507 / 110000) (by norm_num)
        (by push_cast; linarith)
    have h5' : ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ (5 • B).erase (5 • w) →
        (1 - 67 / 220 : ℝ) * n ≤ y → y ∈ S n :=
      worst_tail he hl hwB hT hP.scale hz hfix5 (by linarith) (h := 5)
        (H₀ := 1 - 67 / 220) (by norm_num)
        (by push_cast; linarith)
    have hP6 := prefix_le_card hP hb h6' ha0.le (m := 20507 / 110000) (by linarith)
      (by norm_num) le_rfl
    have hL5 := layer_le_card hP hb h5' (l := 20507 / 110000) (m := 67 / 220) (by norm_num)
      (by norm_num) (by norm_num) le_rfl
    rw [card_filter_sub_notMem] at hP6 hL5
    rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)] at hP6 hL5
    have hg6 := hgrow 6 le_rfl (by norm_num)
    have hg5 := hgrow 5 (by norm_num) (by norm_num)
    have c1 := le_of_mul_card_le hP6 (α := 0) (β := 3) (e₀ := 27)
      (by have : e - ((6 • B).card - 1) ≤ 3 := by omega
          have h' : ((e - ((6 • B).card - 1) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
          linarith) (by norm_num) he27 (by norm_num) (by linarith)
    have c2 := le_of_mul_card_le hL5 (α := 1 / 6) (β := 15 / 6) (e₀ := 27)
      (by have : 6 * (e - ((5 • B).card - 1)) ≤ e + 15 := by omega
          have h' : ((6 * (e - ((5 • B).card - 1)) : ℕ) : ℝ) ≤ (e + 15 : ℕ) := by
            exact_mod_cast this
          push_cast at h'; linarith) (by norm_num) he27 (by norm_num) (by norm_num)
    push_cast at c1 c2
    linarith

end Erdos361.Reciprocal
