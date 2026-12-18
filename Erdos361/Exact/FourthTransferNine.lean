module

public import Erdos361.Exact.FifthNine
public import Erdos361.Exact.FifthStableLabel
import Erdos361.Exact.FinalTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transferring the order-nine tie at seven thirtieths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The two full labels leave few missing multiples and at least six
sites of the second class immediately above its threshold. -/
theorem fourth_transfer_nine {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m : ℝ} {f : ℕ → ℝ}
    (hP : StandingProfile U S P a) (hm : P (7 / 30) = m)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (7 / 30)))
    (hf : Tendsto f U (𝓝 m)) (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Icc 1 (M n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    {μ lam : ZMod 9 → ℝ} {r : ZMod 9}
    (hL : LabelProfile U S (7 / 30) 9 μ lam) (hz : μ 0 = 7 / 30) (hr : IsUnit r)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) (he : μ r = 7 / 30 - 1 / 6) (ht : lam r = 1 / 6) :
    ∀ᶠ n in U, FifthNineDense (A n) (M n) n := by
  have h₀ := final_label_transfer hP hm (by norm_num) hM hf hsize hA hB hloss hL hz
  have hq : Tendsto (fun n : ℕ => ((n / 6 : ℕ) : ℝ) / n) U (𝓝 (1 / 6)) := by
    simpa using (final_ratio_limit (i := 1) (j := 6) (by decide)).mono_left hP.le_atTop
  let X (n : ℕ) := (range (n / 100000)).image fun i => 9 * (n / 54 + 1 + i) + r.val
  have hX : ∀ᶠ n in U, ∀ x ∈ X n,
      n / 6 ≤ x ∧ x ≤ n / 6 + n / 10000 ∧ x ≤ M n ∧ (x : ZMod 9) = r := by
    filter_upwards [hP.le_atTop (eventually_ge_atTop 2000000),
      hM.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 5 < 7 / 30))] with n hn h
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcut : n ≤ 5 * M n := by
      have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hn').mp h
      exact_mod_cast (show (n : ℝ) ≤ 5 * M n by linarith)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    have := r.val_lt
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  have h₁ := fifth_label_transfer (X := X) hP hm (by norm_num) hM hf hsize hA hB hloss hq hL
    (by norm_num) he ht.ge (hX.mono fun _ h x hx =>
      ⟨(h x hx).1, (h x hx).2.2⟩)
  filter_upwards [hn, hX, eventual_linear_bound one_pos hP.le_atTop h₀ 100000000 100000000,
    eventual_linear_bound (by decide : 0 < 100000) hP.le_atTop h₁ 1 6] with n hnr hx h₀' h₁'
  refine ⟨?_, by omega, r.val, ?_, ?_⟩
  · intro hd
    have hzero := (ZMod.natCast_eq_zero_iff n 9).mpr hd
    exact (by decide : (6 : ZMod 9) ≠ 0) (hr.mul_right_cancel (by rw [← hnr, hzero, zero_mul]))
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hnr]
  · have hsub : X n ∩ A n ⊆ (A n).filter (fun x => x ≡ r.val [MOD 9] ∧ x ≤ n / 6 + n / 10000) := by
      intro x h
      obtain ⟨hxi, hxa⟩ := mem_inter.mp h
      obtain ⟨_, hu, _, heq⟩ := hx x hxi
      exact mem_filter.mpr ⟨hxa, (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (heq.trans (ZMod.natCast_zmod_val r).symm), hu⟩
    have hcard : (X n).card = n / 100000 := by
      have hinj : Function.Injective (fun i : ℕ => 9 * (n / 54 + 1 + i) + r.val) := by
        intro i j hij
        dsimp at hij
        omega
      unfold X
      rw [card_image_of_injective _ hinj, card_range]
    have := card_sdiff_add_card_inter (X n) (A n)
    exact (show 6 ≤ (X n ∩ A n).card by omega).trans (card_le_card hsub)

end Erdos361.Reciprocal
