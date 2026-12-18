module

public import Erdos361.Certificates.Row25High.Pure
public import Erdos361.UpperBound.Rows.Row25.HighPure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Soundness of the checked High pure rows -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared
open Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The clipped maximum scale bounds the scale of a member of the cell. -/
theorem high_scale_le {c : Cell} (hc : c.Contains s a) (hs : 0 ≤ (c.zHi : ℝ)) :
    a ≤ (c.scaleHi : ℝ) := by
  rw [Cell.scaleHi, Rat.cast_min, Rat.cast_mul]
  exact le_min (by simpa using hc.2.2.2.2)
    (hc.2.2.2.1.trans (mul_le_mul_of_nonneg_left hc.2.1 hs))

/-- The host bound uses the clipped width for the last window. -/
theorem high_host_le {c : Cell} (hc : c.Contains s a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) (i : ℕ) :
    min a (s - (i : ℝ) * a - a) ≤ (c.hostBound i : ℝ) := by
  unfold Cell.hostBound
  split
  · exact (min_le_left _ _).trans (high_scale_le hc hz₁.le)
  · have h := Cell.le_maxAt (f := ⟨1, -((i : ℚ) + 1), 0⟩) hc hz₀ hz₁
    push_cast [Affine.val] at h
    exact (min_le_right _ _).trans (by linarith)

private theorem HighPureBounds.credit {t m : ℝ} {h e r : ℕ}
    (H : HighPureBounds a t m h e r) :
    h * (r - 1) + 2 + (if h % 2 = 0 then 2 - e % 2 else 0) ≤ e := by
  split
  · exact H.rank_even (Nat.even_iff.mpr ‹h % 2 = 0›)
  · simpa using H.rank_le

/-- At large order, the rank per quotient class satisfies the tail rate
used by the checker. -/
private theorem HighPureBounds.tail_rate {t m : ℝ} {h e r : ℕ}
    (H : HighPureBounds a t m h e r) (hh : 6 ≤ h) (he : 80 ≤ e) :
    (r : ℝ) ≤ (e : ℝ) * ((1 + (pureExtra h : ℝ) / 80) / h) := by
  have hmul : h * (r - 1) + h = h * r := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel H.rank_pos]
  have hcredit := H.credit
  have hmod : e % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbound : h * r ≤ e + pureExtra h := by
    unfold pureExtra
    split_ifs at hcredit ⊢ <;> omega
  have hboundR : (h : ℝ) * r ≤ e + pureExtra h := by exact_mod_cast hbound
  have heR : (80 : ℝ) ≤ e := by exact_mod_cast he
  have hmul' := mul_le_mul_of_nonneg_right heR
    (show 0 ≤ (pureExtra h : ℝ) / 80 by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (show (0 : ℝ) < h by exact_mod_cast (by omega : 0 < h))]
  nlinarith only [hboundR, hmul']

/-- A checked pure row bounds its window, including the charge for its
fixed trim. -/
theorem high_pure_row {c : Cell} {i h : ℕ} {δ B : ℚ} (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha : 0 < a) (hc : c.Contains s a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) (hcheck : pureOK c i h δ B = true) :
    windowMass P a (s - (i : ℝ) * a) ≤ (B : ℝ) := by
  let t := s - (i : ℝ) * a - (δ : ℝ)
  let C : ℝ := (B : ℝ) - (δ : ℝ)
  simp only [pureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨-, hh, hδ⟩, hstart⟩, hword⟩, hcap⟩, hsmall⟩ := hcheck
  have ht : a ≤ t := by
    have ht' := Cell.affine_le hstart hc hz₀ hz₁
    push_cast [Affine.val] at ht'
    dsimp [t]
    linarith
  have hbudget : (h : ℝ) * t ≤ 1 + a := by
    have hb := Cell.affine_le hword hc hz₀ hz₁
    push_cast [Affine.val] at hb
    dsimp [t]
    linarith only [hb]
  have hha : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have haHi := high_scale_le hc hz₁.le
  have hW : min a (t - a) ≤ (c.hostBound i : ℝ) := by
    have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
    exact (min_le_min le_rfl (show t - a ≤ s - (i : ℝ) * a - a by dsimp [t]; linarith)).trans
      (high_host_le hc hz₀ hz₁ i)
  have hGrow := Rat.cast_le (K := ℝ).mpr hcap.1
  have hTail := Rat.cast_le (K := ℝ).mpr hcap.2
  push_cast at hGrow hTail
  have htrim : windowMass P a t ≤ C := by
    by_contra! hfail
    have hbase : a / (h : ℝ) ≤ C :=
      (div_le_div_of_nonneg_right haHi hha.le).trans hGrow
    obtain ⟨e, r, H⟩ := high_pureBounds hP h4620 ha ht (by omega) hbudget (hbase.trans_lt hfail)
    have heR : (0 : ℝ) < e := by exact_mod_cast H.order_pos
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast H.rank_pos
    have hbad := mul_lt_mul_of_pos_right hfail heR
    have hpack := H.packing.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg r))
    rcases lt_or_ge e 80 with he | he
    swap
    · let f := (1 + (pureExtra h : ℝ) / 80) / (h : ℝ)
      have hW0 : 0 ≤ (c.hostBound i : ℝ) := (le_min ha.le (by linarith)).trans hW
      have hrate := mul_le_mul_of_nonneg_right (H.tail_rate hh he) hW0
      have htail : f * (c.hostBound i : ℝ) ≤ C := by
        dsimp only [f, C]
        rw [mul_comm, ← mul_div_assoc]
        exact hTail
      nlinarith only [hpack, hbad, hrate, mul_le_mul_of_nonneg_left htail heR.le]
    have hr : r < 80 := by
      have hmul := Nat.le_mul_of_pos_left (r - 1) (show 0 < h by omega)
      have := H.rank_le
      omega
    have hR : pureRankOK h e r = true := by
      simp only [pureRankOK, decide_eq_true_eq]
      exact ⟨H.order_pos, H.order_omits, H.rank_pos, H.credit, fun he' => H.low_rank he' hh⟩
    have hcase := hsmall e (List.mem_range.mpr he) r (List.mem_range.mpr hr)
    simp only [hR, Bool.not_true, Bool.false_or] at hcase
    simp only [pureOrderOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcase
    rcases hcase with hpack' | ⟨hholes, H', -, hforce, honset⟩
    · have hpackR := Rat.cast_le (K := ℝ).mpr hpack'
      push_cast at hpackR
      linarith only [hpack, hpackR, hbad]
    · simp only [pureForceOK, decide_eq_true_eq] at hforce
      have hcost := Cell.affine_le honset hc hz₀ hz₁
      push_cast [Affine.val] at hcost
      have hholesR := Rat.cast_le (K := ℝ).mpr hholes
      push_cast at hholesR
      have hh' : (r : ℝ) * a - (e : ℝ) * windowMass P a t < a / 2 := by
        linarith only [hholesR, hbad, mul_le_mul_of_nonneg_left haHi
          (show 0 ≤ (r : ℝ) - 1 / 2 by linarith)]
      have hforce' : e < H' * (r - 1) + 2 ∨ Even H' ∧
          e < H' * (r - 1) + 2 + high_fixedPoints e := by
        simpa only [Nat.even_iff, high_fixedPoints] using hforce.2.2
      have hhit := H.forced H' hforce.1 hforce.2.1 hforce' hh'
      have hH' : (0 : ℝ) < H' := by exact_mod_cast (by have := hforce.1; omega : 0 < H')
      dsimp [t] at hhit hbad
      nlinarith only [hhit, hcost, mul_lt_mul_of_pos_left hbad hH']
  have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hl := high_block_le_of_trim hP (t := s - (i : ℝ) * a) (C := C) hδR 1
    (by simpa [t] using htrim)
  simpa only [Nat.cast_one, one_mul, C, sub_add_cancel] using hl

end Erdos361.Row25
