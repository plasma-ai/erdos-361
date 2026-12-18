module

public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.SevenEndZeroMass
import Erdos361.Exact.SevenEndZeroRank
import Erdos361.Exact.SevenEndZeroWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rigidity of a saturated pair at eleven twenty-fourths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The nonzero labels pay the rank cost, and the exceptional label
uses at most half the missing zero mass. Only order seven with a full
zero class can meet the endpoint score. -/
theorem seven_end_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (ha : 0 ≤ a)
    (hm : 1 / 8 ≤ P (11 / 24)) (he : e = 7 ∨ e = 9 ∨ e = 11)
    (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24)) :
    a = 0 ∧ ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (11 / 24) 7 μ lam ∧ μ 0 = 11 / 24 := by
  classical
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U (by norm_num : (0 : ℝ) ≤ 11 / 24) e
  have hwidth (r : ZMod e) : μ r ≤ 11 / 24 :=
    (labelMass_le_width he₀ hP (by norm_num) hL r).trans (max_le (by norm_num) (by linarith))
  let δ (r : ZMod e) := if r = 0 then (0 : ℝ) else 11 / 24 - μ r
  have hδ (r : ZMod e) : 0 ≤ δ r := by
    unfold δ
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (hwidth r)
  have hrank := seven_end_rank he (h30.and htgt).exists hc hcard δ hδ (by simp [δ])
    (seven_end_word hP ha hL hc hmiss htgt htail)
  have hsum : ∑ q ∈ C.erase 0, δ q = ∑ q ∈ C.erase 0, (11 / 24 - μ q) :=
    Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.mem_erase.mp hq).1
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hrank
  have hmass := seven_end_mass hP hL hc hcard hmiss htgt htail
  have hsize : 2 * ((C.erase 0).card : ℝ) + 3 = e := by
    exact_mod_cast (show 2 * (C.erase 0).card + 3 = e by
      rw [Finset.card_erase_of_mem hc]
      omega)
  have hscore := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)
  have he₁ : (7 : ℝ) ≤ e := by exact_mod_cast (show 7 ≤ e by omega)
  have hfull : μ 0 = 11 / 24 := by linarith [hwidth 0]
  have hseven : e = 7 := by exact_mod_cast (show (e : ℝ) = 7 by linarith)
  have hpack := labelPacking he₀ hP (by norm_num) hL (show 0 < μ 0 by linarith)
  refine ⟨by linarith [hpack.1, hpack.2], ?_⟩
  subst e
  exact ⟨μ, lam, hL, hfull⟩

end Erdos361.Reciprocal
