module

public import Erdos361.Exact.OuterLargeData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equality in the two reciprocal gap bounds

For a first compatible arity at most k+d, compare with the cutoff.
For a later arity, compare with the previous compatible reciprocal.
The progression must fill its entire span to recover both endpoints.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem outer_large_join (k : ℕ) :
    bandJoin k = 1 / ((k : ℝ) + 1) + bandBaseline k := by
  unfold bandJoin bandBaseline
  field_simp
  ring

/-- Equality in the cutoff bound leaves steps one and two. A
larger step would require mass strictly below the baseline. -/
private theorem outer_large_cutoff {k d : ℕ} {a b m s : ℝ}
    (hd : 1 ≤ d) (hm : bandBase k s ≤ m)
    (ha : a = 1 / ((k : ℝ) + d)) (he : s - 1 / ((k : ℝ) + d) = d * m) :
    OuterLargeCases k d (k + d) a b m s := by
  have hm₁ : bandBaseline k ≤ m := (le_max_left _ _).trans hm
  have hm₂ : s - 1 / ((k : ℝ) + 1) ≤ m := (le_max_right _ _).trans hm
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    rw [Nat.cast_one] at ha he
    exact Or.inl ⟨rfl, by rw [outer_large_join]; linarith, by linarith, ha⟩
  have hd' : (1 : ℝ) < d := by exact_mod_cast h
  have hgap : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + d) =
      ((d : ℝ) - 1) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + d))) := by
    field_simp
    ring
  have hupper : m ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + d)) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd')
    rw [← hgap]
    linarith
  have hd₂ : d = 2 := by
    by_contra! hne
    have h₂ : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
    exact (one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left (add_lt_add_right h₂ (k : ℝ)) (by positivity : 0 < (k : ℝ) + 1))).not_ge
      (hm₁.trans hupper)
  subst d
  rw [Nat.cast_ofNat] at ha he hgap hupper
  have hbase := le_antisymm (show m ≤ bandBaseline k from hupper) hm₁
  change 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = (2 - 1) * bandBaseline k at hgap
  exact Or.inr (Or.inr ⟨rfl, rfl, by rw [outer_large_join]; linarith, hbase, ha⟩)

/-- Past the first k+d arities, two consecutive compatible
reciprocals can be separated by the full mass only on the plateau. -/
private theorem outer_large_previous {k d j : ℕ} {a b m s : ℝ}
    (hd : 1 ≤ d) (hm : bandBase k s ≤ m) (hl : k + d < j)
    (hprev : ((j : ℝ) - d) * (a + b + d * m) ≤ 2) :
    (a + b - d * m) / 2 ≤ 1 / (j : ℝ) ∧
    (b - a = d * m → (a + b - d * m) / 2 = 1 / (j : ℝ) → OuterLargeCases k d j a b m s) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h₁ : (k : ℝ) + 1 ≤ (j : ℝ) - d := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show k + 1 + d ≤ j by omega)
  have h₂ : (k : ℝ) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
  have hg : 0 < (j : ℝ) - d := lt_of_lt_of_le (by positivity) h₁
  have hgap : 1 / ((j : ℝ) - d) - 1 / j =
      (d : ℝ) * (1 / (((j : ℝ) - d) * j)) := by
    field_simp
    ring
  have hu : (a + b + d * m) / 2 ≤ 1 / ((j : ℝ) - d) := by
    rw [le_div_iff₀ hg]
    linarith only [hprev]
  have hprod := mul_le_mul h₁ h₂ (by positivity) hg.le
  have hbase : 1 / (((j : ℝ) - d) * j) ≤ bandBaseline k :=
    one_div_le_one_div_of_le (by positivity) hprod
  have hm₁ : bandBaseline k ≤ m := (le_max_left _ _).trans hm
  have hmass := mul_le_mul_of_nonneg_left (hbase.trans hm₁) hd'.le
  refine ⟨by linarith only [hu, hmass, hgap], ?_⟩
  intro hw he
  have hupper : m ≤ 1 / (((j : ℝ) - d) * j) := by
    apply le_of_mul_le_mul_left _ hd'
    linarith only [he, hu, hgap]
  have hm' := le_antisymm (hupper.trans hbase) hm₁
  have hj' : j = k + 2 := by
    by_contra! hne
    have hlt : (k : ℝ) + 2 < j := by exact_mod_cast (show k + 2 < j by omega)
    have hstrict := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁ hlt (by positivity) hg
    exact (one_div_lt_one_div_of_lt (by positivity) hstrict).not_ge (hm₁.trans hupper)
  have hd₁ : d = 1 := by omega
  subst d j
  push_cast at he hw
  have hm₂ : s - 1 / ((k : ℝ) + 1) ≤ m := (le_max_right _ _).trans hm
  have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = bandBaseline k := by
    unfold bandBaseline
    field_simp
    ring
  exact Or.inr (Or.inl ⟨rfl, by rw [outer_large_join]; linarith only [hm₂, hm'], hm',
    by linarith only [hw, he], by linarith only [hw, he, hdiff, hm']⟩)

/-- The lower endpoint of the compressed interval cannot pass
the target. At equality the saturated progression has one of the
three listed forms. -/
theorem outer_large_arithmetic {k d j : ℕ} {a b m s : ℝ}
    (_hk : 6 ≤ k) (_hl : 1 / ((k : ℝ) + 1) < s) (_hu : s < 1 / (k : ℝ))
    (_ha : 0 ≤ a) (hb : b ≤ s) (hm : bandBase k s ≤ m) (hd : 1 ≤ d)
    (hlo : (d : ℝ) * m ≤ b - a)
    (hj : 2 < (j : ℝ) * (a + b + d * m))
    (hprev : k + d < j → ((j : ℝ) - d) * (a + b + d * m) ≤ 2) :
    (j : ℝ) * (a + b - d * m) ≤ 2 ∧
    (b - a = d * m → (j : ℝ) * (a + b - d * m) = 2 → OuterLargeCases k d j a b m s) := by
  have hj' : (0 : ℝ) < j := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), zero_mul] at hj
    norm_num at hj
  suffices h : (a + b - d * m) / 2 ≤ 1 / (j : ℝ) ∧
      (b - a = d * m → (a + b - d * m) / 2 = 1 / (j : ℝ) → OuterLargeCases k d j a b m s) by
    refine ⟨by linarith only [(le_div_iff₀ hj').mp h.1], fun hw he => h.2 hw ?_⟩
    rw [eq_div_iff hj'.ne']
    linarith only [he]
  rcases le_or_gt j (k + d) with hs | hs
  case inr => exact outer_large_previous hd hm hs (hprev hs)
  have hgap : s - 1 / ((k : ℝ) + d) ≤ d * m :=
    (sub_le_mul_bandBase k hd s).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d))
  have hlim : (a + b - d * m) / 2 ≤ 1 / ((k : ℝ) + d) := by linarith
  have hle : (j : ℝ) ≤ (k : ℝ) + d := by exact_mod_cast hs
  refine ⟨hlim.trans (one_div_le_one_div_of_le hj' hle), ?_⟩
  intro hw he
  have heq : j = k + d := by
    by_contra! hne
    have hlt : (j : ℝ) < (k : ℝ) + d := by exact_mod_cast (lt_of_le_of_ne hs hne)
    exact (one_div_lt_one_div_of_lt hj' hlt).not_ge (he ▸ hlim)
  subst j
  rw [Nat.cast_add] at he
  exact outer_large_cutoff hd hm (by linarith) (by linarith)

end Erdos361.Reciprocal
