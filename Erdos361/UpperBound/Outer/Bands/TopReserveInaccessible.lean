module

public import Erdos361.UpperBound.Outer.Bands.ReserveArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closing the inaccessible top supports with a single-label reserve -/

@[expose] public section

namespace Erdos361

/-- The physical packing bounds in the missing proper divisor close every inaccessible
three- or tested four-label top. The argument uses one reserve from an accessible class;
its price is charged twice when the small-divisor half cap leaves two accessible classes. -/
theorem topReserve_le_of_inaccessible {n k d e j : ℕ} {s M : ℝ}
    (hk : 10 ≤ k) (hs' : s ≤ 1 / k) (he : 0 < e)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hdn : ¬ d ∣ n)
    (hrank : k * (j - 1) + 2 ≤ d)
    (hj : j = 3 ∨ (j = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k))
    (heord : d = 2 * e ∨ d = 3 * e)
    (hpack : M ≤ j * s)
    (hprice : M ≤ (d : ℝ) * (s / e) ∨ M ≤ j * s - 1 / (d + 1))
    (hhalf : e < 2 * k - 2 →
      M ≤ (d : ℝ) / e * s / 2 + (j - 2 : ℕ) * (s - 1 / (d + 1))) :
    M ≤ (d : ℝ) * bandBase k s ∨ M ≤ (d : ℝ) * (s / e) := by
  have hd : 2 ≤ d := by omega
  have hdR : 0 < (d : ℝ) + 1 := by positivity
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hB : 0 ≤ bandBase k s := (by positivity : 0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))).trans
    (le_max_left _ _)
  have hpackB (i : ℕ) (hi : i * (k + 3) ≤ d) : (i : ℝ) * s ≤ d * bandBase k s := by
    have hi' : (i : ℝ) * (k + 3) ≤ d := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_left (le_mul_bandBase k s) (Nat.cast_nonneg i),
      mul_le_mul_of_nonneg_right hi' hB]
  by_cases hlarge : j * (k + 3) ≤ d
  · exact Or.inl (hpack.trans (hpackB _ hlarge))
  rcases hprice with hdone | hprice
  · exact Or.inr hdone
  have hhole := sub_mul_bandBase_le_topHoleBudget (k := k) (j := 3) (d := d)
    (by rcases hj with h | ⟨h, _⟩ <;> rw [h] at hrank <;> omega) s
  have hrec : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
  rw [one_div] at hrec
  have htwo {m : ℕ} (hord : d = m * e) : (d : ℝ) / e = m := by
    apply (div_eq_iff heR.ne').mpr
    exact_mod_cast hord
  have hcmp {m : ℕ} (hord : d = m * e) : (d : ℝ) * (s / e) = m * s := by
    rw [show (d : ℝ) * (s / e) = d / e * s by ring, htwo hord]
  rcases hj with rfl | ⟨rfl, hk11, htest⟩
  · rcases heord with h2 | h3
    · by_cases hsmall : e < 2 * k - 2
      · right
        have h := hhalf hsmall
        rw [htwo h2] at h
        rw [hcmp h2]
        norm_num at h ⊢
        linarith
      · have htest := (topReserve_three_large hk hdiv hdn (by omega) (by omega)
            (by omega : d % 2 = 0)).1
        have hcost : topHoleBudget k 3 d ≤ 1 / ((d : ℝ) + 1) :=
          (le_div_iff₀ hdR).mpr (by linarith)
        left
        rw [div_eq_mul_inv] at hcost
        norm_num at hhole hprice
        linarith
    · right
      rw [hcmp h3]
      exact hpack
  · have htest' := topReserve_four_orderThree hk11 htest
    have heJ : e < 2 * k - 2 := by rcases heord with h | h <;> omega
    have h := hhalf heJ
    rcases heord with h2 | h3
    · left
      rw [htwo h2] at h
      norm_num at h
      by_cases h3large : 3 * (k + 3) ≤ d
      · have h3 := hpackB 3 h3large
        norm_num at h3
        linarith
      · have hres := topReserve_four_orderTwo (d := d) hk11 (by omega) (by omega)
        have hcost : topHoleBudget k 3 d ≤ 2 / ((d : ℝ) + 1) :=
          (le_div_iff₀ hdR).mpr (by linarith)
        rw [div_eq_mul_inv] at hcost
        norm_num at hhole
        linarith
    · right
      rw [hcmp h3]
      rw [htwo h3] at h
      have h4 : s ≤ 4 / ((d : ℝ) + 1) := by
        apply hs'.trans
        apply (div_le_div_iff₀ hkR hdR).mpr
        have hbound := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * k)).mp htest'.1
        linarith
      rw [div_eq_mul_inv] at h4
      norm_num at h ⊢
      linarith

end Erdos361
