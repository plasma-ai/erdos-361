module

public import Erdos361.UpperBound.General.SaturatedPair
import all Erdos361.Exact.SevenEndZeroWord
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional label and word costs at four ninths -/

@[expose] public section

open Filter Finset
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
  {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)} {μ lam : ZMod e → ℝ}

/-- Reflection leaves one exceptional label. Its double is the target,
so two copies of its mass fit in the holes of the zero class. -/
theorem ninths_mass (hP : StandingProfile U S P a) (hL : LabelProfile U S (4 / 9) e μ lam)
    (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (htail : ∀ c ∈ C, LabelTail U S e c (4 / 9)) :
    (e : ℝ) * P (4 / 9) ≤ (∑ r ∈ C.erase 0, μ r) + (4 / 9 + μ 0) / 2 := by
  let D := C.image (fun c => b - c)
  have hd : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨c, h, rfl⟩ := mem_image.mp hx'
    exact hmiss (by simpa using add_mem_add hx h)
  have hD : D.card = C.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have hone : (univ \ (C ∪ D)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_union_of_disjoint hd]
    omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hone
  have hmem (x : ZMod e) : x = z ↔ x ∉ C ∧ x ∉ D := by
    rw [← mem_singleton, ← hz]
    simp
  have heq : b - z = z := by
    obtain ⟨hzC, hzD⟩ := (hmem z).mp rfl
    refine (hmem _).mpr ⟨fun h => hzD (mem_image.mpr ⟨b - z, h, by simp⟩), ?_⟩
    intro h
    obtain ⟨c, hc', hcz⟩ := mem_image.mp h
    exact hzC ((sub_right_inj.mp hcz) ▸ hc')
  have hzero : ∑ r ∈ D, μ r = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨c, h, rfl⟩ := mem_image.mp hx
    exact labelMass_zero_of_complementTail hP (by norm_num) (by norm_num) (by norm_num)
      htgt hL (htail c h)
  have hbound : μ 0 + 2 * μ z ≤ 4 / 9 := by
    by_cases hpos : 0 < μ z
    · have hcost : LabelCost U S e (b - ∑ _ : Fin 2, z) 0 := by
        rw [Fin.sum_univ_two, ← sub_sub, heq, sub_self]
        exact labelCost_zero e
      have h := labelDeficitRow Shared.sumsetGrowth hP hL (by norm_num) (NeZero.pos e)
        htgt (by decide : 1 ≤ 2) (fun _ => z) (fun _ => hpos) (by norm_num) hcost (htail 0 hc)
      norm_num [Fin.sum_univ_two] at h
      linarith
    · have ha : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h := labelMass_le_width (NeZero.pos e) hP (by norm_num) hL 0
      exact (show μ 0 + 2 * μ z ≤ μ 0 by linarith).trans
        (h.trans (max_le (by norm_num) (by linarith)))
  rw [← sum_labelMass hP.toIsProfile hL, ← sum_sdiff (subset_univ (C ∪ D)), hz,
    sum_singleton, sum_union hd, hzero, ← sum_erase_add C μ hc]
  linarith

/-- Every word from the saturated labels reaching the target costs one
in prefix vacancies, with the zero label free. -/
theorem ninths_word (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hL : LabelProfile U S (4 / 9) e μ lam)
    (hc : 0 ∈ C) (hmiss : b ∉ C + C) (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (4 / 9))
    {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ C) (hwb : ∑ i, w i = b) :
    1 ≤ ∑ i, if w i = 0 then (0 : ℝ) else 4 / 9 - μ (w i) := by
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
      _ = ∑ i ∈ I, f (w i) := Finset.sum_coe_sort I (fun i : Fin k => f (w i))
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
  rw [← hrestrict (fun r => if r = 0 then (0 : ℝ) else 4 / 9 - μ r) (by simp)]
  calc
    _ ≤ ∑ i, (1 - ν (u i)) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [ite_eq_right (hnonzero i)]
      exact seven_end_lift hP.le_atTop hL hR (by norm_num) (by norm_num) (htail _ (hu i))

end Erdos361.Reciprocal
