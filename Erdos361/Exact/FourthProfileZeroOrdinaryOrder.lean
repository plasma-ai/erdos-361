module

public import Erdos361.Exact.FourthProfileZeroOrdinaryOrderCheck
public import Erdos361.UpperBound.Rows.Row0.PureWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soundness of the individual quotient tests

Each rank bound applies on a closed interval of scales. Packing and
the charged zero class give direct inequalities. The other two tests
use the affine endpoint costs of the paired and forced words.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fourth_affine {l u x A B c d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : A + c * l ≤ B + d * l) (h₂ : A + c * u ≤ B + d * u) :
    A + c * x ≤ B + d * x := by
  rcases le_total c d with h | h
  · linarith only [h₁, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  · linarith only [h₂, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

variable {lo hi i h B e r f : ℕ} {a t y z : ℝ}

private theorem fourth_pair_bound (hl : (lo : ℝ) ≤ 9000000 * a) (hu : 9000000 * a ≤ hi)
    (htop : t ≤ 7 / 30 - i * a) (hh : 1 ≤ h) (hr : 1 ≤ r)
    (hcap : (r - 1) * hi ≤ B)
    (h₁ : fourthPairTest i h r B lo = true) (h₂ : fourthPairTest i h r B hi = true)
    (hpair : r * a - y < a → 1 ≤ ((h : ℝ) + 1) * (t - a) + h * (r * a - y)) :
    9000000 * y ≤ B := by
  rcases lt_or_ge (r * a - y) a with hy | hy
  · have hend (x : ℕ) (hx : fourthPairTest i h r B x = true) :
        ((h : ℝ) + 1) * 2100000 + (h : ℝ) * r * x ≤
          9000000 + h * (B : ℝ) + ((h : ℝ) + 1) * (i + 1 : ℝ) * x := by
      unfold fourthPairTest at hx
      exact_mod_cast (Nat.ble_eq.mp hx)
    have hbound := fourth_affine hl hu (hend lo h₁) (hend hi h₂)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < h by exact_mod_cast (show 0 < h from hh))
    linarith only [hbound, hpair hy, mul_le_mul_of_nonneg_left htop
      (show 0 ≤ (h : ℝ) + 1 by positivity)]
  · have hcost := Nat.cast_le (α := ℝ) |>.mpr hcap
    rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one] at hcost
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hy, hcost, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr')]

private theorem fourth_fee_bound (hu : 9000000 * a ≤ hi) (hr : 1 + f ≤ 2 * r)
    (hcap : (2 * r - 1 - f) * hi ≤ 2 * B)
    (hy : (1 + (f : ℝ)) * a ≤ 2 * (r * a - y)) :
    9000000 * y ≤ B := by
  have hcost := Nat.cast_le (α := ℝ) |>.mpr hcap
  rw [Nat.cast_mul, Nat.cast_sub (by omega : f ≤ 2 * r - 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hcost
  push_cast at hcost
  have hr' : 1 + (f : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hr
  linarith only [hy, hcost, mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 2 * (r : ℝ) - 1 - f by linarith only [hr'])]

private theorem fourth_force_bound {H : ℕ}
    (hl : (lo : ℝ) ≤ 9000000 * a) (hu : 9000000 * a ≤ hi)
    (htop : t ≤ 7 / 30 - i * a) (hH : 0 < H) (hr : 1 + f ≤ 2 * r)
    (hcap : (2 * r - 1 - f) * hi ≤ 2 * B)
    (h₁ : fourthForceTest i H r B f lo = true) (h₂ : fourthForceTest i H r B f hi = true)
    (hforce : 2 * (r * a - y) < (1 + (f : ℝ)) * a →
      1 ≤ H * (t - a + (r * a - y) - f * a / 2)) :
    9000000 * y ≤ B := by
  rcases lt_or_ge (2 * (r * a - y)) ((1 + (f : ℝ)) * a) with hy | hy
  · have hend (x : ℕ) (hx : fourthForceTest i H r B f x = true) :
        (H : ℝ) * 4200000 + H * (2 * (r : ℝ)) * x ≤
          18000000 + H * (2 * (B : ℝ)) + H * (2 * ((i : ℝ) + 1) + f) * x := by
      have htest : (H : ℝ) * (4200000 + 2 * (r : ℝ) * x) ≤
          18000000 + H * (2 * (B : ℝ) + (2 * ((i : ℝ) + 1) + f) * x) := by
        unfold fourthForceTest at hx
        exact_mod_cast (Nat.ble_eq.mp hx)
      linarith only [htest]
    have hbound := fourth_affine hl hu (hend lo h₁) (hend hi h₂)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hH)
    linarith only [hbound, hforce hy, mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg (α := ℝ) H)]
  · exact fourth_fee_bound hu hr hcap hy

private theorem fourth_word_bound
    (hl : (lo : ℝ) ≤ 9000000 * a) (hu : 9000000 * a ≤ hi)
    (htop : t ≤ 7 / 30 - i * a) (hs : Row0.PureWindowBounds a t z h e r (Row0.windowCharge h))
    (hf : f = 0 ∨ f = 1 ∧ Row0.windowCharge h e)
    (hc : fourthWordTest lo hi i h B e r f = true) :
    9000000 * (e * z) ≤ B := by
  let H := (e - 2) / (r - 1) + 1
  have hfee : 1 + f ≤ 2 * r := by have := hs.rank_pos; omega
  simp only [fourthWordTest, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at hc
  rcases hc with ((⟨hf₁, hc⟩ | ⟨⟨⟨⟨he, hh⟩, hc⟩, h₁⟩, h₂⟩) |
    ⟨⟨⟨⟨⟨hr, hH₀⟩, hH₁⟩, hc⟩, h₁⟩, h₂⟩)
  · have hmark := (hf.resolve_left (by omega)).2
    apply fourth_fee_bound (f := 0) (r := r) hu (by omega) hc
    simp only [Nat.cast_zero, add_zero, one_mul]
    linarith only [hs.half_zero hmark]
  · exact fourth_pair_bound hl hu htop hh hs.rank_pos hc h₁ h₂ (hs.paired he)
  · change h < H at hH₀
    change H ≤ 2 * h at hH₁
    have hsum : h + (H - h) = H := by omega
    have hmiss : e < 2 + (h + (H - h)) * (r - 1) := by
      have hlt : e - 2 < (r - 1) * H :=
        Nat.lt_mul_div_succ (e - 2) (by omega : 0 < r - 1)
      rw [hsum, Nat.mul_comm]
      omega
    apply fourth_force_bound (H := H) hl hu htop (by omega) hfee hc h₁ h₂
    intro hgap
    rcases hf with rfl | ⟨rfl, hmark⟩
    · have hforce := hs.forced h (H - h) (by omega) le_rfl (by omega) (by omega) hmiss
        (by simpa using hgap)
      simpa only [hsum, Nat.cast_zero, zero_mul, zero_div, sub_zero] using hforce
    · simp only [Nat.cast_one] at hgap ⊢
      have hforce := hs.forced_zero hmark h (H - h) (by omega) le_rfl (by omega) (by omega)
        hmiss (by linarith only [hgap])
      simpa only [hsum, one_mul] using hforce

/-- Every successful integer test bounds the window mass before restoring trimmed sites. -/
theorem fourth_zero_order {b : ℕ}
    (hl : (lo : ℝ) ≤ 9000000 * a) (hu : 9000000 * a ≤ hi)
    (htop : t ≤ 7 / 30 - i * a) (hr : r = e / h + 1)
    (hs : Row0.PureWindowBounds a t z h e r (Row0.windowCharge h))
    (hc : fourthOrderCheck lo hi i h b e = true) : 9000000 * z ≤ b := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hs.order_pos)
  rw [mul_left_comm, ← Nat.cast_mul]
  simp only [fourthOrderCheck, ← hr, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at hc
  rcases hc with ((((hc | hc) | ⟨hh, hc⟩) | hc) | hc) | hc
  · have hp := hs.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
    have hcost : (r : ℝ) * hi ≤ ((e * b : ℕ) : ℝ) := by exact_mod_cast hc
    linarith only [hp, hcost, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r)]
  · exact (hc.not_ge hs.rank_le).elim
  · have := hs.rank_even (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hh))
    omega
  · exact (hs.order_omits (Nat.dvd_of_mod_eq_zero hc)).elim
  · have hp := hs.packing.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg r))
    have hcost : (r : ℝ) * 2100000 ≤ ((e * b : ℕ) : ℝ) + r * ((i : ℝ) + 1) * lo := by
      exact_mod_cast hc
    linarith only [hp, hcost, mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ (r : ℝ) * ((i : ℝ) + 1) by positivity)]
  · refine fourth_word_bound hl hu htop hs ?_ hc
    split
    · exact Or.inr ⟨rfl, by assumption⟩
    · exact Or.inl rfl

end Erdos361.Reciprocal
