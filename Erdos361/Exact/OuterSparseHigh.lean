module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.UpperBound.Outer.Bands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict sparse bound from band 133 onward

Outside the large-minimum range the least scale is below one
eighth of the join. The sharp trapezoid estimate then gives
strictly less than 978/1000 of the squared cutoff. The band
base meets this threshold on both sides of the join.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The comparison with the squared cutoff is tightest at the join. -/
private theorem outer_sparse_high_base {k : ℕ} (hk : 133 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) :
    978 / 1000 * s ^ 2 ≤ bandBase k s := by
  have hk' : (133 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hs
  have hjoin : 978 * ((k : ℝ) + 3) ^ 2 ≤ 1000 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    nlinarith [sq_nonneg ((k : ℝ) - 133)]
  rcases le_total (s * (((k : ℝ) + 1) * ((k : ℝ) + 2))) ((k : ℝ) + 3) with hplateau | hramp
  · refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ hP]
    have hsq : (s * (((k : ℝ) + 1) * ((k : ℝ) + 2))) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hplateau 2
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    suffices h : 1 / ((k : ℝ) + 1) ≤ s - 978 / 1000 * s ^ 2 by linarith
    rw [div_le_iff₀ (by positivity)]
    set P := ((k : ℝ) + 1) * ((k : ℝ) + 2)
    have hv : 0 ≤ s * P - ((k : ℝ) + 3) := by linarith
    have hsmall : 978 * (s * P + ((k : ℝ) + 3)) ≤ 1000 * P := by nlinarith
    have hsq : 978 * s ^ 2 * P ≤ 1000 * (s * P - (k + 2 : ℝ)) := by
      apply le_of_mul_le_mul_right _ hP
      linarith only [mul_nonneg hv (sub_nonneg.mpr hsmall), hjoin]
    apply le_of_mul_le_mul_right _ (show 0 < (k + 2 : ℝ) by positivity)
    unfold P at hsq
    linarith only [hsq]

/-- One eighth of the join already passes the strict trim test. -/
private theorem outer_sparse_high_scale {a s : ℝ} {k : ℕ} (hk : 133 ≤ k)
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (ha : ¬ OuterLargeScale k a s) : 500 * a ≤ 63 * s := by
  have hk' : (133 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < bandBaseline k := by unfold bandBaseline; positivity
  have hratio : bandJoin k / 8 / bandBaseline k = ((k : ℝ) + 3) / 8 := by
    unfold bandJoin
    field_simp
  have hsmall : a < bandJoin k / 8 := by
    by_contra! h
    apply ha
    refine Or.inr (Or.inr ⟨by omega, bandJoin k / 8, ?_, h, ?_⟩)
    · unfold bandJoin
      linarith only [mul_le_mul_of_nonneg_right hk' hd.le, hd]
    · rw [hratio, ite_eq_right (by omega : ¬ k < 28)]
      nlinarith [sq_nonneg ((k : ℝ) - 133)]
  have hjoin : 500 * (bandJoin k / 8) ≤ 63 * (1 / ((k : ℝ) + 1)) := by
    unfold bandJoin bandBaseline
    field_simp
    linarith
  linarith

/-- The sparse envelope and both error terms fit under the band base. -/
private theorem outer_sparse_high_gap {k : ℕ} (hk : 133 ≤ k) {s a : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (ha : 0 ≤ a) (hlow : 500 * a ≤ 63 * s) :
    let J : ℝ := 2 * k - 2
    let top := J * s / (1 - s)
    (1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) +
      top * a / (2 * J) + 7 * a ^ 2 / (16 * (1 - s)) < bandBase k s := by
  intro J top
  have hk' : (133 : ℝ) ≤ k := by exact_mod_cast hk
  have hks' : 1 ≤ ((k : ℝ) + 1) * s := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs133 : s ≤ 1 / 133 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hu : 0 < 1 - s := by linarith
  have hJ : 0 < J := by simp only [J]; linarith
  have htop : 264 * (1 - s) ≤ 133 * (J * s) := by
    simp only [J]
    nlinarith [mul_le_mul_of_nonneg_right hk' hs0.le]
  have hvalue : (1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) +
      top * a / (2 * J) + 7 * a ^ 2 / (16 * (1 - s)) =
      3 * s ^ 2 / (4 * (1 - s)) + 7 * (1 - s) / (12 * J ^ 2) +
        s * a / (2 * (1 - s)) + 7 * a ^ 2 / (16 * (1 - s)) := by
    simp only [top]
    field_simp
  have hfirst : 3 * s ^ 2 / (4 * (1 - s)) ≤ 133 / 132 * (3 / 4) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs133 (sq_nonneg s)]
  have hsecond : 7 * (1 - s) / (12 * J ^ 2) ≤
      133 / 132 * (7 / (12 * (264 / 133) ^ 2)) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (264 * (1 - s)) ^ 2 ≤ (133 * (J * s)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htop 2
    have hsafe : 0 ≤ (1 - s) * ((1 - s) - 132 / 133) :=
      mul_nonneg hu.le (by linarith)
    nlinarith
  have hthird : s * a / (2 * (1 - s)) ≤ 133 / 132 * (63 / 1000) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs133 (sq_nonneg s),
      mul_le_mul_of_nonneg_left hlow hs0.le]
  have hfourth : 7 * a ^ 2 / (16 * (1 - s)) ≤ 133 / 132 * (7 / 16 * (63 / 500) ^ 2) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hasq := pow_le_pow_left₀ (show 0 ≤ 500 * a by positivity) hlow 2
    nlinarith [mul_le_mul_of_nonneg_left hs133 (sq_nonneg s)]
  have hsum : (133 / 132 : ℝ) * (3 / 4 + 7 / (12 * (264 / 133) ^ 2) + 63 / 1000 +
      7 / 16 * (63 / 500) ^ 2) < 978 / 1000 := by norm_num
  rw [hvalue]
  nlinarith [mul_lt_mul_of_pos_right hsum (sq_pos_of_pos hs0), outer_sparse_high_base hk hs hs']

/-- A competitive profile outside the large-minimum range cannot
have sparse residue classes on a band of index at least 133. -/
theorem outer_sparse_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k) (hk : 133 ≤ k)
    (ha : ¬ OuterLargeScale k a s)
    (hsp : ∀ᶠ n in U, SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2)) :
    False := by
  let x (n : ℕ) := leastPositive (S n)
  let J : ℝ := 2 * k - 2
  let z := J * s / (1 - s)
  let E (t : ℝ) := (1 - s) / J ^ 2 * (3 * z ^ 2 / 4 + 7 / 12) +
    z * t / (2 * J) + 7 * t ^ 2 / (16 * (1 - s))
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := D.hP.scale
  have hE : Tendsto (fun n => E ((x n : ℝ) / n)) U (𝓝 (E a)) :=
    (tendsto_const_nhds.add ((hx.const_mul z).div_const (2 * J))).add
      (((hx.pow 2).const_mul 7).div_const (16 * (1 - s)))
  have hgap : E a < bandBase k s := outer_sparse_high_gap hk D.hl.le D.hu.le D.ha
    (outer_sparse_high_scale hk D.hl.le ha)
  apply (hgap.trans_le D.hm).not_ge
  apply le_of_tendsto_of_tendsto (D.hP.tendsto s) hE
  filter_upwards [D.hP.omits, D.hx, D.hd, hsp, D.hP.le_atTop (eventually_gt_atTop 0)]
    with n hn hx₀ hd hs hn₀
  have h := semigroupPrefixCard_le_of_sparsePhases_sharp (by omega) D.hl.le D.hu.le hn
    (leastPositive_mem hx₀) hx₀ (fun _ hy hy₀ => Nat.sInf_le ⟨hy₀, hy⟩) hd hs
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  change (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) / n ≤ E ((x n : ℝ) / n)
  rw [div_le_iff₀ hn']
  refine h.trans_eq ?_
  change (n : ℝ) * ((1 - s) / J ^ 2 * (3 * z ^ 2 / 4 + 7 / 12)) +
    z * x n / (2 * J) + 7 * (x n : ℝ) ^ 2 / (16 * n * (1 - s)) = _
  unfold E
  field_simp

end Erdos361.Reciprocal
