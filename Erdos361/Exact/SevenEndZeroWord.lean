module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Vacancy costs on a saturated set of labels

Count through scale one so every tail label has positive mass. The
receiver bound there has no endpoint loss. The filled interval above
the original cutoff transfers the bound back to the prefix.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
  {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)} {μ lam ν ρ : ZMod e → ℝ}

private theorem seven_end_lift {s : ℝ} {r : ZMod e} (hl : (U : Filter ℕ) ≤ atTop)
    (hL : LabelProfile U S s e μ lam) (hR : LabelProfile U S 1 e ν ρ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (htail : LabelTail U S e r s) :
    1 - ν r ≤ s - μ r := by
  classical
  have he := NeZero.pos e
  apply le_of_forall_sub_le
  intro ε hε
  have herr : Tendsto (fun n : ℕ => 2 * (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hl
  suffices μ r + (1 - s - ε) ≤ ν r + 0 by linarith
  apply le_of_tendsto_of_tendsto ((hL.mass r).add_const _) ((hR.mass r).add herr)
  filter_upwards [htail ε hε, hl (eventually_gt_atTop 0)] with n htn hn
  let F := ⌊s * n⌋₊
  let L := ⌊(s + ε) * n⌋₊
  let I := Finset.Ico (L / e + 1) (n / e)
  let A := labelMembers (S n) F e r
  let B := labelMembers (S n) n e r
  have hFL : F ≤ L := Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by linarith : s ≤ s + ε) (Nat.cast_nonneg n))
  have hFn : F ≤ n := Nat.floor_le_of_le (by
    simpa using mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg n))
  have hsub : A ⊆ B := by
    intro z hz
    obtain ⟨hz₁, hz₂, hz₃⟩ := mem_labelMembers.mp hz
    exact mem_labelMembers.mpr ⟨hz₁, hz₂.trans hFn, hz₃⟩
  have hcard : I.card ≤ (B \ A).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => e * j + r.val)
    · intro j hj
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
      have hpos := Nat.mul_le_mul_left e hlo
      have htop := Nat.mul_le_mul_left e (Nat.succ_le_of_lt hhi)
      have hdivL := Nat.div_add_mod L e
      have hmodL := Nat.mod_lt L he
      have hdivE := Nat.div_add_mod n e
      have hval := ZMod.val_lt r
      rw [Nat.mul_add, Nat.mul_one] at hpos
      rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at htop
      have hlo' : L < e * j + r.val := by omega
      have hr : ((e * j + r.val : ℕ) : ZMod e) = r := by simp
      change e * j + r.val ∈ B \ A
      refine Finset.mem_sdiff.mpr ⟨mem_labelMembers.mpr ⟨by omega, by omega,
        htn _ hr (Nat.lt_of_floor_lt hlo').le, hr⟩, fun h => ?_⟩
      exact hlo'.not_ge ((mem_labelMembers.mp h).2.1.trans hFL)
    · intro j _ j' _ hj
      exact Nat.eq_of_mul_eq_mul_left he (Nat.add_right_cancel hj)
  rw [Finset.card_sdiff_of_subset hsub] at hcard
  have hlen := Nat.mul_le_mul_left e hcard
  rw [show I.card = n / e - (L / e + 1) by simp [I], Nat.mul_sub, Nat.mul_add, Nat.mul_one,
    Nat.mul_sub] at hlen
  have hdivL := Nat.div_add_mod L e
  have hdivE := Nat.div_add_mod n e
  have hmodE := Nat.mod_lt n he
  have hsize := Nat.mul_le_mul_left e (Finset.card_le_card hsub)
  have hcount : n + e * A.card ≤ L + e * B.card + 2 * e := by omega
  have hcount' : (n : ℝ) + e * A.card ≤ (L : ℝ) + e * B.card + 2 * e := by
    exact_mod_cast hcount
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (L : ℝ) ≤ (s + ε) * n := Nat.floor_le (by positivity)
  rw [one_mul, Nat.floor_natCast, ← add_div, ← le_sub_iff_add_le', ← sub_div,
    le_div_iff₀ hn']
  change (1 - s - ε) * n ≤ (e * B.card : ℝ) + 2 * e - e * A.card
  linarith

/-- Every word from the saturated labels reaching the target costs one
in prefix vacancies, with the zero label free. -/
theorem seven_end_word (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hL : LabelProfile U S (11 / 24) e μ lam)
    (hc : 0 ∈ C) (hmiss : b ∉ C + C) (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24))
    (w : Fin 4 → ZMod e) (hw : ∀ i, w i ∈ C) (hwb : ∑ i, w i = b) :
    1 ≤ ∑ i, if w i = 0 then (0 : ℝ) else 11 / 24 - μ (w i) := by
  classical
  have he := NeZero.pos e
  obtain ⟨ν, ρ, hR⟩ := exists_labelProfile (S := S) U (by norm_num : (0 : ℝ) ≤ 1) e
  let I := Finset.univ.filter (fun i => w i ≠ 0)
  let E := (I.equivFinOfCardEq rfl).symm
  let u (i : Fin I.card) := w (E i).1
  have hnonzero (i : Fin I.card) : u i ≠ 0 := (Finset.mem_filter.mp (E i).2).2
  have hu (i : Fin I.card) : u i ∈ C := hw _
  have hrestrict {α : Type} [AddCommMonoid α] (f : ZMod e → α) (hf : f 0 = 0) :
      (∑ i, f (u i)) = ∑ i, f (w i) := by
    calc
      _ = ∑ i : I, f (w i.1) := Equiv.sum_comp E _
      _ = ∑ i ∈ I, f (w i) := Finset.sum_coe_sort I (fun i : Fin 4 => f (w i))
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        have hzero : w i = 0 := by simpa [I] using hi
        rw [hzero, hf]
  have husum : (∑ i, u i) = b := (hrestrict (fun x : ZMod e => x) rfl).trans hwb
  have hI : 2 ≤ I.card := by
    by_contra! h
    apply hmiss
    rw [← husum]
    clear_value u
    generalize I.card = k at u hu h ⊢
    have hsmall : k = 0 ∨ k = 1 := by omega
    rcases hsmall with rfl | rfl
    · simpa using Finset.add_mem_add hc hc
    · simpa using Finset.add_mem_add (hu 0) hc
  have hpos (i : Fin I.card) : 0 < ν (u i) := by
    have h := labelTail_lowerWidth hP.le_atTop hR he (by norm_num) (htail _ (hu i))
    norm_num at h
    linarith
  have hcost : LabelCost U S e (b - ∑ i, u i) 0 := by
    rw [husum, sub_self]
    exact labelCost_zero e
  have h := labelReceiverRow Shared.sumsetGrowth hP hR (by norm_num) he htgt hI u hpos
    (by norm_num) hcost (htail _ (hu _))
    (ha.trans (labelPacking he hP (by norm_num) hR (hpos _)).2)
  have hI' : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  rw [max_eq_left (by norm_num), max_eq_left (by linarith)] at h
  rw [← hrestrict (fun r => if r = 0 then (0 : ℝ) else 11 / 24 - μ r) (by simp)]
  calc
    _ ≤ ∑ i, (1 - ν (u i)) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [ite_eq_right (hnonzero i)]
      exact seven_end_lift hP.le_atTop hL hR (by norm_num) (by norm_num) (htail _ (hu i))

end Erdos361.Reciprocal
