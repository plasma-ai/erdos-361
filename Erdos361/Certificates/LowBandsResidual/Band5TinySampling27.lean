module

public import Erdos361.Certificates.LowBandsResidual.Band5TinyStair27
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual.Through27Tiny

noncomputable abbrev T : ℝ := bandJoin 5
noncomputable abbrev height (a : ℝ) (i : ℕ) : ℝ := T - (i : ℝ) * a
noncomputable def first (a hi : ℝ) := ⌈(T-hi)/a⌉₊
noncomputable def count (a w : ℝ) := ⌊w/a⌋₊
noncomputable def pref (D : ℕ → ℝ) (i : ℕ) := ∑ n ∈ Finset.range i, D n
noncomputable def chunk (D : ℕ → ℝ) (a hi w : ℝ) :=
  pref D (first a hi + count a w) - pref D (first a hi)

theorem top_eq : T = 4/21 := by norm_num [T, bandJoin, bandBaseline]

private theorem sample_first {a hi : ℝ} (ha : 0 < a) (hhi : hi ≤ T) :
    T-hi ≤ (first a hi : ℝ)*a ∧ (first a hi : ℝ)*a < T-hi+a := by
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hhi) ha.le)) ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h
  exact ⟨(div_le_iff₀ ha).mp (Nat.le_ceil _), h⟩

theorem sample_height {a hi w : ℝ} {k : ℕ} (ha : 0 < a) (hhi : hi ≤ T) (hw : 0 ≤ w)
    (hk : k < count a w) :
    hi-w < height a (first a hi+k) ∧ height a (first a hi+k) ≤ hi := by
  obtain ⟨hI,hI'⟩ := sample_first ha hhi
  have hN : (count a w : ℝ)*a ≤ w := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hw ha.le))
  have hkN : (k : ℝ)+1 ≤ count a w := by exact_mod_cast (show k+1 ≤ count a w from hk)
  have hka := mul_le_mul_of_nonneg_right hkN ha.le
  have hk0 : 0 ≤ (k : ℝ)*a := by positivity
  rw [add_mul, one_mul] at hka
  simp only [height, Nat.cast_add, add_mul]
  exact ⟨by linarith, by linarith⟩

theorem sample_order {a hi w top₂ : ℝ} (ha : 0 < a) (hhi : hi ≤ T) (hw : 0 ≤ w)
    (hg : top₂ ≤ hi-w) : first a hi + count a w ≤ first a top₂ := by
  have hI := (sample_first ha hhi).2
  have hJ := (sample_first ha (show top₂ ≤ T by linarith)).1
  have hN : (count a w : ℝ)*a ≤ w := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hw ha.le))
  have hlt : ((first a hi : ℝ)+count a w)*a < ((first a top₂ : ℝ)+1)*a := by
    rw [add_mul, add_mul, one_mul]
    linarith
  have : first a hi + count a w < first a top₂ + 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right hlt ha.le)
  omega

theorem sample_end {a hi w : ℝ} (ha : 0 < a) (hsmall : a ≤ 1/672)
    (hhi : hi ≤ T) (hw : 0 ≤ w) (hg : 2/672 ≤ hi-w) :
    first a hi + count a w + 1 ≤ ⌊T/a⌋₊ := by
  have hI := (sample_first ha hhi).2
  have hN : (count a w : ℝ)*a ≤ w := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hw ha.le))
  apply Nat.le_floor
  rw [le_div_iff₀ ha]
  push_cast
  rw [add_mul, add_mul, one_mul]
  linarith

theorem pref_mono {D : ℕ → ℝ} {i j : ℕ} (hD : ∀ k, 0 ≤ D k) (h : i ≤ j) :
    pref D i ≤ pref D j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => hD k

theorem gap {D : ℕ → ℝ} {a hi w top₂ : ℝ} (hD : ∀ k, 0 ≤ D k) (ha : 0 < a)
    (hhi : hi ≤ T) (hw : 0 ≤ w) (hg : top₂ ≤ hi-w) :
    pref D (first a hi + count a w) ≤ pref D (first a top₂) :=
  pref_mono hD (sample_order ha hhi hw hg)

/-- Charge every sample pair to the difference of its two prefix sums. -/
theorem paired_chunks {D : ℕ → ℝ} {a hi lo w gain : ℝ} (ha : 0 < a) (hg : 0 ≤ gain)
    (hp : ∀ k < count a w, a*gain ≤ D (first a hi+k) + D (first a lo+k)) :
    (w-a)*gain ≤ chunk D a hi w + chunk D a lo w := by
  have hN : w < ((count a w : ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have h₁ (x : ℝ) : chunk D a x w = ∑ k ∈ Finset.range (count a w), D (first a x+k) := by
    simp only [chunk, pref, Finset.sum_range_add, add_sub_cancel_left]
  rw [h₁,h₁]
  have hs := Finset.sum_le_sum (s := Finset.range (count a w)) fun k hk => hp k (Finset.mem_range.mp hk)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_right (show w-a ≤ (count a w : ℝ)*a by linarith) hg).trans
    (by simpa only [mul_assoc] using hs)

end Erdos361.Certificates.LowBandsResidual.Through27Tiny
