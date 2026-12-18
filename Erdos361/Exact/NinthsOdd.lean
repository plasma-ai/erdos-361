module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.NinthsBig
import Erdos361.Exact.NinthsCost
import Erdos361.Exact.NinthsWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The odd quotient at four ninths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Reflection bounds the total vacancy of the nonzero labels.
The rank costs meet this bound only at order eleven, and then the
zero class has no loss. -/
theorem ninths_odd {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : NinthsData U S P a) : NinthsOdd U S a := by
  classical
  intro e b C _ hc hcard hmiss htgt htail
  have he : 0 < e := by omega
  let _ : NeZero e := ⟨he.ne'⟩
  have hb := ((D.hS.mono fun _ h => h.1).and htgt).exists
  have hne : b ≠ 0 := by
    rintro rfl
    exact hmiss (by simpa using Finset.add_mem_add hc hc)
  have hdiv : ∀ᶠ n in U, ¬ e ∣ n :=
    htgt.mono fun n hn hd => hne (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr hd))
  have h210 : ¬ e ∣ 210 := by
    intro h
    obtain ⟨n, hn, hn'⟩ := (D.hS.and hdiv).exists
    exact hn' (h.trans hn.1)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U (by norm_num : (0 : ℝ) ≤ 4 / 9) e
  have hwidth (r : ZMod e) : μ r ≤ 4 / 9 :=
    (labelMass_le_width he D.hP (by norm_num) hL r).trans
      (max_le (by norm_num) (by linarith [D.ha]))
  let δ (r : ZMod e) := if r = 0 then (0 : ℝ) else 4 / 9 - μ r
  have hδ (r : ZMod e) : 0 ≤ δ r := by
    unfold δ
    split
    · exact le_rfl
    · exact sub_nonneg.mpr (hwidth r)
  have hu (r : ZMod e) : δ r ≤ 4 / 9 := by
    unfold δ
    split
    · norm_num
    · exact sub_le_self _ (labelMass_nonneg hL r)
  have hm := ninths_mass D.hP hL hc hcard hmiss htgt htail
  rw [D.hm] at hm
  have hsize : 2 * ((C.erase 0).card : ℝ) + 3 = e := by
    exact_mod_cast (show 2 * (C.erase 0).card + 3 = e by
      have := Finset.card_pos.mpr ⟨_, hc⟩
      rw [Finset.card_erase_of_mem hc]
      omega)
  have hsum : ∑ q ∈ C.erase 0, δ q ≤ ((e : ℝ) - 4) / 9 + μ 0 / 2 := by
    have h : ∑ q ∈ C.erase 0, δ q = ∑ q ∈ C.erase 0, (4 / 9 - μ q) :=
      Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.mem_erase.mp hq).1
    rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcost : ∀ w : Fin 6 → ZMod e, (∀ i, w i ∈ C) → ∑ i, w i = b → 1 ≤ ∑ i, δ (w i) :=
    ninths_word D.hP D.ha hL hc hmiss htgt htail
  have hsmall : e < 19 := by
    by_contra! h
    have hr := ninths_big h hb hc hcard δ hδ (by simp [δ]) hu hcost
    linarith [hwidth 0]
  have hcases : e = 9 ∨ e = 11 ∨ e = 13 ∨ e = 17 := by
    have h : e ≠ 1 ∧ e ≠ 3 ∧ e ≠ 5 ∧ e ≠ 7 ∧ e ≠ 15 := by
      repeat' first | constructor | rintro rfl; exact h210 (by decide)
    omega
  rcases ninths_cost hcases hb hc hcard hmiss δ hδ (by simp [δ]) hu hcost with
    ⟨heq, hr⟩ | ⟨hne₉, hr⟩
  · linarith [hwidth 0]
  have hl : (11 : ℝ) ≤ e := by exact_mod_cast (show 11 ≤ e by omega)
  have hfull : μ 0 = 4 / 9 := by linarith [hwidth 0]
  have heq : e = 11 := by exact_mod_cast (show (e : ℝ) = 11 by linarith)
  have hp := labelPacking he D.hP (by norm_num) hL (show 0 < μ 0 by linarith)
  subst e
  exact ⟨by linarith [hp.1, hp.2, D.ha], hdiv, μ, lam, hL, hfull⟩

end Erdos361.Reciprocal
