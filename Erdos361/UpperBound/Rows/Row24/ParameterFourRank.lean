module

public import Erdos361.UpperBound.Rows.Row24.DonorThreeRank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Row 24: quotient ranks for the parameter-four donor

The only surviving quotient ranks have exact density one fifth.
They have full ninefold quotient support.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row24

open Certificates.Row24Signed

private theorem order_nine_hits :
    ∀ C ∈ (Finset.univ : Finset (ZMod 9)).powersetCard 2, (0 : ZMod 9) ∈ C →
      (∃ z ∈ C, (z.cast : ZMod 3) ≠ 0) →
      (3 : ZMod 9) ∈ (7 : ℕ) • C ∧ (6 : ZMod 9) ∈ (7 : ℕ) • C := by
  decide +kernel

private theorem hits_order_nine (C : Finset (ZMod 9)) (h0 : 0 ∈ C) (hcard : C.card = 2)
    (hgen : ∀ K : AddSubgroup (ZMod 9), K ≠ ⊤ → ∃ x ∈ C, x ∉ K) {n : ℕ} (hn : 420 ∣ n)
    (hn₀ : (n : ZMod 9) ≠ 0) : (n : ZMod 9) ∈ (7 : ℕ) • C := by
  let φ := (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)).toAddMonoidHom
  have hφ : φ.ker ≠ ⊤ := by
    intro h
    have h1 : (1 : ZMod 9) ∈ φ.ker := by rw [h]; exact AddSubgroup.mem_top _
    have hcast : φ 1 = (1 : ZMod 3) := by simp [φ]
    change φ 1 = 0 at h1
    rw [hcast] at h1
    exact one_ne_zero h1
  obtain ⟨z, hz, hzK⟩ := hgen φ.ker hφ
  have hC : C ∈ (Finset.univ : Finset (ZMod 9)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  obtain ⟨h3, h6⟩ := order_nine_hits C hC h0 ⟨z, hz, hzK⟩
  have hdiv : 3 ∣ n := (by norm_num : 3 ∣ 420).trans hn
  have hv₃ : 3 ∣ (n : ZMod 9).val := by
    rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (by norm_num : 3 ∣ 9)).mpr hdiv
  have hv₀ : (n : ZMod 9).val ≠ 0 := by
    intro h
    apply hn₀
    rw [← ZMod.natCast_zmod_val (n : ZMod 9), h, Nat.cast_zero]
  have hcases : (n : ZMod 9).val = 3 ∨ (n : ZMod 9).val = 6 := by
    have := ZMod.val_lt (n : ZMod 9)
    omega
  have hlabel {j : ℕ} (h : (n : ZMod 9).val = j) : (n : ZMod 9) = (j : ZMod 9) := by
    rw [← h, ZMod.natCast_zmod_val]
  rcases hcases with h | h
  · simpa only [hlabel h, Nat.cast_ofNat] using h3
  · simpa only [hlabel h, Nat.cast_ofNat] using h6

/-- All parameter-four copy shapes have only the exact one-fifth rank and
the order-nine exception on the target class. -/
private theorem fourWord_rank_or_nine {e n : ℕ} [NeZero e] (shape : FourWord) (C : Finset (ZMod e))
    (h0 : 0 ∈ C) (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ z ∈ C, z ∉ K)
    (he : 8 ≤ e) (hn : 420 ∣ n) (hb : (n : ZMod e) ≠ 0) (hc : e ≤ 5 * C.card)
    (hrank : (shape.copies.map fun h => (h • C).card).sum + 2 ≤ e + shape.copies.length)
    (hmiss : (n : ZMod e) ∉ shape.copies.sum • C) :
    e = 5 * C.card ∨ e = 9 ∧ C.card = 2 := by
  have hsum : 7 ≤ shape.copies.sum := by cases shape <;> decide
  have hproper {j : ℕ} (hj : j ≤ shape.copies.sum) : j • C ≠ Finset.univ := by
    intro h
    exact hmiss (Row6.label_power_mono h0 hj (by simp [h]))
  have hdouble := Row6.k3_label_growth C h0 hgen
    (by simpa only [two_nsmul] using hproper (j := 2) (by omega))
  rw [← two_nsmul] at hdouble
  obtain ⟨htriple, hstab⟩ := donor_label_triple_rank C h0 hgen (hproper (j := 3) (by omega))
  have hnd : ¬ e ∣ 420 := fun hd => hb ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn))
  have hlarge (hR : 5 * C.card ≤ e + 1)
      (hE : 5 * C.card = e + 1 → ((3 : ℕ) • C).card = 2 * C.card) :
      e = 5 * C.card ∨ e = 9 ∧ C.card = 2 := by
    rcases hc.eq_or_lt with heq | hlt
    · exact Or.inl heq
    have heq : 5 * C.card = e + 1 := by omega
    obtain ⟨d, hd, heD⟩ := hstab (hE heq)
    have hd' : d ∣ e + 1 := by rw [← heq, heD]; exact ⟨10, by omega⟩
    have hd₁ : d ∣ 1 := by simpa using Nat.dvd_sub hd' hd
    have hd₀ := Nat.dvd_one.mp hd₁
    right
    omega
  cases shape with
  | singleTripleTriple =>
    simp [FourWord.copies] at hrank
    exact hlarge (by omega) (fun h => by omega)
  | doubleDoubleTriple =>
    simp [FourWord.copies] at hrank
    exact hlarge (by omega) (fun h => by omega)
  | singleDoubleDoubleDouble =>
    simp [FourWord.copies] at hrank
    have he₀ : e ≤ 20 := by omega
    interval_cases e <;> norm_num at hnd
    all_goals omega
  | singleSingleDoubleTriple =>
    simp [FourWord.copies] at hrank
    have he₀ : e ≤ 20 := by omega
    interval_cases e <;> norm_num at hnd
    all_goals omega
  | doubleTripleTriple =>
    simp [FourWord.copies] at hrank
    have he₀ : e ≤ 10 := by omega
    interval_cases e <;> norm_num at hnd
    all_goals omega
  | singleSingleTripleTriple =>
    simp [FourWord.copies] at hrank
    have he₀ : e ≤ 10 := by omega
    interval_cases e <;> norm_num at hnd
    all_goals omega

/-- Order nine with two generating labels already hits the target in seven copies.
Thus each copy word forces exact one-fifth support density. -/
theorem fourWord_rank {e n : ℕ} [NeZero e] (shape : FourWord) (C : Finset (ZMod e))
    (h0 : 0 ∈ C) (hgen : ∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ z ∈ C, z ∉ K)
    (he : 8 ≤ e) (hn : 420 ∣ n) (hb : (n : ZMod e) ≠ 0) (hc : e ≤ 5 * C.card)
    (hrank : (shape.copies.map fun h => (h • C).card).sum + 2 ≤ e + shape.copies.length)
    (hmiss : (n : ZMod e) ∉ shape.copies.sum • C) : e = 5 * C.card := by
  rcases fourWord_rank_or_nine shape C h0 hgen he hn hb hc hrank hmiss with h | ⟨rfl, h₂⟩
  · exact h
  have hsum : 7 ≤ shape.copies.sum := by cases shape <;> decide
  exact (hmiss (Row6.label_power_mono h0 hsum (hits_order_nine C h0 h₂ hgen hn hb))).elim

end Erdos361.Row24
