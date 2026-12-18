module

public import Erdos361.UpperBound.Rows.Row3.EightZero
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: three dense larger slots at order eight -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A15

private theorem orderEight_double_labels (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ∀ z : ZMod 8, (4 - z ∉ ({0, r, s} : Finset (ZMod 8)) + {0, r, s}) ↔ z ∈ ({0, r, s} : Finset (ZMod 8)) := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ∀ z : ZMod 8, (4 - z ∉ ({0, r, s} : Finset (ZMod 8)) + {0, r, s}) ↔
        z ∈ ({0, r, s} : Finset (ZMod 8)) := by decide +kernel
  exact h r s hr hs hne hcomp

/-- Doubled tails through the row cutoff exclude all other classes. Each surviving odd class
has the reflected width `c - 1/4`, while the zero class has width at most `c`. -/
theorem profile_le_of_eight_double_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    {r s : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4)
    (hne : r ≠ s) (hcomp : r + s ≠ 4) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 8) ∈ ({0, r, s} : Finset (ZMod 8)) + {0, r, s} →
      (67 / 110 : ℝ) * n ≤ z → z ∈ S n) :
    P (67 / 220) ≤ 91 / 1760 := by
  let Y : Finset (ZMod 8) := {0, r, s}
  have hu : IsUnit ((1 : ℕ) : ZMod 8) := by simpa only [Nat.cast_one] using isUnit_one
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) hP (by norm_num) (by norm_num) hu
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 8) * (n : ZMod 8) = 4 := by
    simpa only [Nat.cast_one, one_mul] using hb
  have htail' {j : ZMod 8} (hj : j ∈ Y + Y) :
      ProfileTail U S ((1 : ℕ) : ZMod 8) j (67 / 110) := by
    intro ε hε
    filter_upwards [htail] with n hn z hz hheight
    rw [Nat.cast_one, one_mul] at hz
    exact hn z (hz.symm ▸ hj) ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
      (Nat.cast_nonneg n)).trans hheight)
  have hfloor {k q : ℕ} (hk : k ∈ E) (hq : (4 : ZMod 8) - q • (k : ZMod 8) ∈ Y + Y) :
      1 - 67 / 110 ≤ q * D.height k := by
    have h := first_word_ge_of_tail D hP hu (by norm_num) (htail' hq) hb' (fun _ : Fin q => k)
      (fun _ => hk) (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel])
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hres (k : ℕ) (hk : k ∈ E) : (k : ZMod 8) = r ∨ (k : ZMod 8) = s := by
    have hY : (k : ZMod 8) ∈ Y := (orderEight_double_labels r s hr hs hne hcomp _).mp (by
      intro h
      have h₁ := hfloor (q := 1) hk (by simpa only [one_nsmul] using h)
      norm_num at h₁
      linarith [(D.height_mem k hk).2])
    have h0 : (k : ZMod 8) ≠ 0 := by
      obtain ⟨hk₀, hk₈⟩ := Finset.mem_Ioo.mp (hE hk)
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff k 8).mp hz
      omega
    simpa only [Y, Finset.mem_insert, Finset.mem_singleton, h0, false_or] using hY
  have hcard : E.card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (t := ({r, s} : Finset (ZMod 8))) (fun k : ℕ => (k : ZMod 8))
      (fun k hk => by simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hres k hk)
      (fun k hk l hl heq => by
        have hk₈ := (Finset.mem_Ioo.mp (hE hk)).2
        have hl₈ := (Finset.mem_Ioo.mp (hE hl)).2
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hk₈, Nat.mod_eq_of_lt hl₈] using congrArg ZMod.val heq)
    simpa [hne] using h
  have hwidth (k : ℕ) (hk : k ∈ E) : D.mass k ≤ 67 / 220 - 1 / 4 := by
    have h₄ : (4 : ZMod 8) * (k : ZMod 8) = 4 := by
      rcases hres k hk with h | h
      · rwa [h]
      · rwa [h]
    have hmem : (k : ZMod 8) ∈ Y := by rcases hres k hk with h | h <;> simp [Y, h]
    have hq : (4 : ZMod 8) - (2 : ℕ) • (k : ZMod 8) ∈ Y + Y := by
      refine Finset.mem_add.mpr ⟨_, hmem, _, hmem, ?_⟩
      rw [← h₄, nsmul_eq_mul]
      push_cast
      ring
    have hf := hfloor hk hq
    have hf' : (1 / 2 - 67 / 220 : ℝ) ≤ D.height k := by norm_num at hf; linarith
    exact (width_le_symmetric (h := 4) D hP (by norm_num) (by norm_num) (by norm_num) hu hb'
      hk hf' (by exact h₄)).trans (max_le (le_refl _) (by norm_num))
  have hsum := Finset.sum_le_card_nsmul _ _ _ hwidth
  rw [nsmul_eq_mul] at hsum
  have hc : (E.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have ht := D.total
  rw [Finset.sum_insert (fun h => lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1)] at ht
  norm_num at ht
  linarith [D.zero_mass, le_min ha (by norm_num : (0 : ℝ) ≤ 67 / 220),
    hsum.trans (mul_le_mul_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 67 / 220 - 1 / 4))]

/-- Two dense larger fibers fill their sum label at twice the larger cutoff. -/
theorem eight_double_tail_of_dense {S : AddSubmonoid ℕ} {x V : ℕ} (hx : x ∈ S) (hdiv : 8 ∣ x)
    {Y : Finset (ZMod 8)} (hdense : ∀ q ∈ Y, 2 * windowHoles S x 8 V q < x / 8)
    {z : ℕ} (hz : (z : ZMod 8) ∈ Y + Y) (hheight : 2 * V ≤ z) : z ∈ S := by
  obtain ⟨q, hq, v, hv, hqv⟩ := Finset.mem_add.mp hz
  exact pair_tail_of_holes (T := V) (V := V) hx (by decide : 0 < 8) hdiv
    (by have := hdense q hq; have := hdense v hv; omega) hqv.symm (by omega)

end Erdos361.Row3
