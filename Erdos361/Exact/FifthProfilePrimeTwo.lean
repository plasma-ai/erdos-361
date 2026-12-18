module

public import Erdos361.Exact.FifthProfileData
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Packing
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # Equality for two labels at the exceptional primes on band five -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The target is reached in at most ten copies of the nonzero label.
Equality forces all ten copies and full mass in the zero label. -/
private theorem fifth_two_eleven_rows {A : Finset (ZMod 11)} {r b : ZMod 11}
    {μ : ZMod 11 → ℝ} (hl : 1 / 6 < s) (hrows : PackingRows 11 A b s μ)
    (hA : A ⊆ {0, r}) (hr : r ≠ 0) (hm : 2 * s - 1 / 10 ≤ μ 0 + μ r) :
    μ 0 = s ∧ μ r = s - 1 / 10 ∧ 10 • r = b := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hzero := hrows.le 0
  have hsparse := two_mul_le_of_twoLabels (by decide : 3 ≤ 11) hrows hA hr
  have hdense : s < 2 * μ 0 := by linarith
  have hrA : r ∈ A := by
    by_contra h
    linarith [hrows.zero_of_notMem r h]
  let m := (b * r⁻¹).val
  have hmb : (m : ZMod 11) * r = b := by
    unfold m
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  have hrow := hrows.zero hdense (List.replicate m r) (fun c hc => by
    rw [List.eq_of_mem_replicate hc]
    exact hrA) (by rw [List.sum_replicate, nsmul_eq_mul, hmb])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hrow
  have hm10 : (m : ℝ) ≤ 10 := by
    exact_mod_cast (show m ≤ 10 from Nat.le_of_lt_succ (ZMod.val_lt _))
  have h10 : 2 * μ 0 + 10 * μ r + 1 ≤ 12 * s := by
    linarith [mul_le_mul_of_nonneg_right hm10 (sub_nonneg.mpr (hrows.le r))]
  have h0 : μ 0 = s := by linarith
  have h1 : μ r = s - 1 / 10 := by linarith
  have hm' : m = 10 := by
    rw [h0, h1] at hrow
    exact_mod_cast (show (m : ℝ) = 10 by linarith)
  exact ⟨h0, h1, by rw [← hm', nsmul_eq_mul, hmb]⟩

/-- A full zero label gives a tail at every positive height. The
least scale of the other label must therefore be at least one tenth. -/
private theorem fifth_two_eleven (D : FifthProfileData U S P a s)
    (hd : ∀ᶠ n in U, 11 ∣ leastPositive (S n)) (hn : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n)
    (htwo : ∀ᶠ n : ℕ in U, (rowResidues (S n) 11 ⌊s * n⌋₊).card ≤ 2) :
    FifthProfileShape U S P s := by
  classical
  have hs : 0 ≤ s := by linarith [D.hl]
  obtain ⟨A, hA⟩ := exists_eventually_eq_of_finite U fun n => rowResidues (S n) 11 ⌊s * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 11
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs 11
  have hrows := packingRows_of_profile D.hP (by decide : 0 < 11) hs D.hs hd hL hA hb
  obtain ⟨n, hcard, hAn⟩ := (htwo.and hA).exists
  have h0 : (0 : ZMod 11) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  rw [hAn] at hcard
  obtain ⟨r, hsub, hr⟩ : ∃ r : ZMod 11, A ⊆ {0, r} ∧ r ≠ 0 := by
    by_cases hex : ∃ r ∈ A, r ≠ 0
    · obtain ⟨r, hrA, hr⟩ := hex
      have heq : ({0, r} : Finset (ZMod 11)) = A := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hrA))
        (by rw [Finset.card_pair (Ne.symm hr)]; exact hcard)
      exact ⟨r, heq.ge, hr⟩
    · push Not at hex
      exact ⟨1, fun c hc => by simp [hex c hc], (by decide : (1 : ZMod 11) ≠ 0)⟩
  have hsum := sum_labelMass D.hP.toIsProfile hL
  rw [sum_eq_of_twoLabels hrows hsub hr] at hsum
  push_cast at hsum
  obtain ⟨hμ0, hμr, hit⟩ :=
    fifth_two_eleven_rows D.hl hrows hsub hr (by linarith [D.h11 hn])
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, hn, r, μ, lam, ?_, hL, hμ0, hμr, ?_⟩)))
  · filter_upwards [hb] with n hbn
    rw [hbn, ← hit]
    exact (by decide : ∀ c : ZMod 11, 10 • c + c = 0) r
  · by_contra! h
    have hδ : 0 < (1 - 10 * lam r) / 2 := by linarith
    have htail := zero_labelTail D.hP (by decide : 0 < 11) hs D.hs hd hL
      (by linarith [D.hl]) hδ
    have hrow := labelLeastRow (k := 10) (C := 2 * (s - μ 0) + (1 - 10 * lam r) / 2)
      D.hP hL hb (show 0 < μ r by linarith [D.hl]) (by linarith)
      (by rw [hit, sub_self]; exact htail)
    push_cast at hrow
    linarith

/-- At eleven the two labels determine the first ramp. At thirteen
their mass is strictly smaller than that of the second ramp. -/
theorem fifth_profile_prime_two {p : ℕ} {r : ZMod p} (D : FifthProfileData U S P a s)
    (hp : p = 11 ∨ p = 13)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card)
    (htwo : ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2) :
    FifthProfileShape U S P s := by
  rcases hp with rfl | rfl
  · exact fifth_two_eleven D (hfib.mono fun _ h => h.2.1) (hfib.mono fun _ h => h.2.2.1) htwo
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    have h13 := D.h13 (hfib.mono fun _ h => h.2.2.1)
    have hle := profile_le_twoClass D.hP D.hs (by decide : 3 ≤ 13)
      (by push_cast; linarith [D.hl])
      ((hfib.and htwo).mono fun _ h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)
    norm_num at hle
    linarith [D.hl]

end Erdos361.Reciprocal
