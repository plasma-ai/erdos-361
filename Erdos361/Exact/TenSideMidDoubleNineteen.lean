module

public import Erdos361.Exact.TenSideMidData
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# The three-label quotient modulo nineteen

Nine copies of the support fill the quotient. Hence some label
cannot occur before the last 1/25 of the sample, since eight
copies would complete such a member to the omitted target.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

theorem ten_side_double_nineteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a q : ℝ} {B : Finset (ZMod 19)} (D : TenSideMidSwitch U S P a)
    (hq : a ≤ q) (hqa : 9 * q - a < 1 + 1 / 25) (hB : B.card = 3) (h0B : 0 ∈ B)
    (htail : ∀ H, 2 * q - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 19) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ℝ) ≤ q * n → (z : ZMod 19) ∈ B)
    (hrep : ∀ᶠ n : ℕ in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ q * n ∧ (z : ZMod 19) = r) :
    19 * P q ≤ 2 * (q - a) + 1 / 25 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have ha := D.ha
  have hq₀ : 0 ≤ q := by linarith
  have h8 := Row3.nsmul_tail (by linarith) (by linarith) htail hrep 6 (1 - (q - 1 / 25))
    (by push_cast; linarith)
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod 19))
  have hfull : 9 • B = Finset.univ := by
    have hcd := cauchyDavenportMulti 19 9 (fun _ => B) (by norm_num) fun _ => ⟨0, h0B⟩
    rw [A1.sumFinset_const] at hcd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hB, smul_eq_mul] at hcd
    have hle := Finset.card_le_univ (9 • B)
    rw [ZMod.card] at hle
    exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  obtain ⟨s, hs, r₀, hr₀, hsr⟩ := Finset.mem_add.mp
    (show b ∈ 8 • B + B by rw [← succ_nsmul, hfull]; exact Finset.mem_univ b)
  have hlow : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → (z : ZMod 19) = r₀ →
      (q - 1 / 25) * n ≤ z := by
    filter_upwards [h8, hb, D.hP.omits] with n hn hbn hnS z hz _ hzr
    by_contra! hlt
    have hzn : z ≤ n := by
      have : (z : ℝ) ≤ n := hlt.le.trans (by
        simpa using mul_le_mul_of_nonneg_right (show q - 1 / 25 ≤ 1 by linarith)
          (Nat.cast_nonneg (α := ℝ) n))
      exact_mod_cast this
    have hmem := hn (n - z)
      (by rw [Nat.cast_sub hzn, hbn, hzr, ← hsr, add_sub_cancel_right,
        show (6 : ℕ) + 2 = 8 from rfl]; exact hs)
      (by rw [Nat.cast_sub hzn]; linarith)
    exact hnS (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hmem hz)
  have hc := A1.prefix_le_of_labels D.hP (fun n => ⌊q * n⌋₊)
    (tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hq₀))) B
    (by
      filter_upwards [hlab] with n hn z hz _ hzE
      exact hn z hz ((Nat.cast_le.mpr hzE).trans (Nat.floor_le (by positivity))))
    (fun r n => if r = r₀ then (q - 1 / 25) * n else leastPositive (S n))
    (fun r => if r = r₀ then q - 1 / 25 else a)
    (fun r => by
      by_cases hr : r = r₀
      · simp only [hr, ↓reduceIte]
        exact tendsto_div_of_abs_sub_le (K := 0) D.hP.le_atTop (Eventually.of_forall fun n => by simp)
      · simp only [hr, ↓reduceIte]
        exact D.hP.scale)
    (fun r => by
      by_cases hr : r = r₀
      · simp only [hr, ↓reduceIte]
        exact hlow
      · simp only [hr, ↓reduceIte]
        exact Eventually.of_forall fun n z hz h₁ _ => by
          exact_mod_cast (Nat.sInf_le ⟨h₁, hz⟩ : leastPositive (S n) ≤ z))
  rw [← Finset.add_sum_erase B _ hr₀, ite_eq_left rfl,
    Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (Finset.ne_of_mem_erase hr)],
    Finset.sum_const, Finset.card_erase_of_mem hr₀, hB, max_eq_right (sub_nonneg.mpr hq),
    show q - (q - 1 / 25) = 1 / 25 by ring, nsmul_eq_mul] at hc
  norm_num at hc
  linarith only [hc]

end Erdos361.Reciprocal
