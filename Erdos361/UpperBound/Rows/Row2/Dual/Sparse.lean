module

public import Erdos361.Certificates.Row2Dual.Sparse
public import Erdos361.UpperBound.Rows.Row2.Dense
public import Erdos361.UpperBound.Rows.Row20.Joint.Cover
import Erdos361.UpperBound.Rows.Row2.Reverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical sparse rows of the fixed middle dual -/

@[expose] public section

namespace Erdos361.Row2.Dual

open Filter Erdos361.Certificates Erdos361.Row20.Joint

private theorem sum_suffix_eq {m : ℕ → ℝ} {n i : ℕ} (hi : i ≤ n) :
    (∑ k ∈ Finset.range n, ((List.range' i (n - i)).count k : ℝ) * m k) =
      (∑ k ∈ Finset.range n, m k) - ∑ k ∈ Finset.range i, m k := by
  have hlt : (Finset.range n).filter (fun k => ¬ i ≤ k) = Finset.range i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    omega
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k => i ≤ k) m
  rw [hlt, ← eq_sub_iff_add_eq] at hsum
  rw [← hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  by_cases hki : i ≤ k
  · have hmem : k ∈ List.range' i (n - i) := List.mem_range'_1.mpr ⟨hki, by omega⟩
    rw [List.count_eq_one_of_mem List.nodup_range' hmem]
    simp [hki]
  · have hmem : k ∉ List.range' i (n - i) := fun h => hki (List.mem_range'_1.mp h).1
    simp [List.count_eq_zero_of_not_mem hmem, hki]

private theorem sparseCutoffAt_value (sampled : NQ) (c : Cell) (i : ℕ) :
    ((sparseCutoffAt sampled c i).val : ℝ) =
      max (1 / 30) (max ((sampled.val : ℝ) - (i : ℝ) * c.aLo.val) 0) := by
  norm_num [sparseCutoffAt, NQ.val_max, NQ.val_ofFrac, NQ.val_tsub, NQ.val_nsmul]

/-- A verified sparse-prefix cap supplies the suffix comparison whenever the row's enlarged
suffix is within the cutoff range of the cap. -/
theorem sparseRow_sound_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s limit : ℝ} (hP : StandingProfile U S P a) {sampled : NQ}
    (hcut : s ≤ (sampled.val : ℝ)) (hlimit : limit ≤ 1)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ limit → P t ≤ sparseEnvelope t) {c : Cell}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hspan : ((sparseCutoffAt sampled c (r.pos.headD 0)).val : ℝ) ≤ limit)
    (hr : sparseRowOKAt sampled c r = true) :
    ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (s - (i : ℝ) * a) ≤
      cost (c.position a) r := by
  unfold sparseRowOKAt at hr
  split at hr
  · rename_i i is hpos hneg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨hi, hshape⟩, hcost₀⟩, hcost₁⟩ := hr
    let t : ℝ := (sparseCutoffAt sampled c i).val
    have ht : t = max (1 / 30) (max ((sampled.val : ℝ) - (i : ℝ) * c.aLo.val) 0) :=
      sparseCutoffAt_value sampled c i
    have ht₀ : 1 / 30 ≤ t := by rw [ht]; exact le_max_left _ _
    have ht₁ : t ≤ limit := by simpa only [hpos, List.headD_cons] using hspan
    have hprefix : P (s - (i : ℝ) * a) ≤ sparseEnvelope t := by
      refine (Shared.profile_monotone hP.toIsProfile ?_).trans (hsparse t ht₀ ht₁)
      change s - (i : ℝ) * a ≤ t
      rw [ht]
      exact (sub_le_sub hcut (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg i))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hcostCast : ((sparseCost (sparseCutoffAt sampled c i)).val : ℝ) = sparseEnvelope t := by
      have hnonneg : 0 ≤ 1 + t - t ^ 2 / 4 := by
        have ht₁' := ht₁.trans hlimit
        nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ 1 - t by linarith)]
      simp only [sparseCost, NQ.val_div, NQ.val_tsub, NQ.val_mul, NQ.val_divNat, NQ.val_add,
        NQ.val_ofNat, Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
        Rat.cast_zero]
      norm_num only [Rat.cast_ofNat]
      change t * t / max (1 + t - t * t / 4) 0 = sparseEnvelope t
      rw [← sq, max_eq_left hnonneg, sparseEnvelope]
    have hc₀ := (cast_le hcost₀ : ((sparseCost (sparseCutoffAt sampled c i)).val : ℝ) ≤ r.costLo.val)
    have hc₁ := (cast_le hcost₁ : ((sparseCost (sparseCutoffAt sampled c i)).val : ℝ) ≤ r.costHi.val)
    rw [hcostCast] at hc₀ hc₁
    have hθ := Cell.position_mem hlo hhi
    have hcost : sparseEnvelope t ≤ cost (c.position a) r := by
      calc
        _ = (1 - c.position a) * sparseEnvelope t + c.position a * sparseEnvelope t := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc₀ (sub_nonneg.mpr hθ.2))
          (mul_le_mul_of_nonneg_left hc₁ hθ.1)
    simp only [coeff, hneg, List.count_nil, Nat.cast_zero, sub_zero, hpos, hshape]
    rw [sum_suffix_eq hi.le, sum_windowMass, sum_windowMass]
    have hPnonneg (z : ℝ) : 0 ≤ P z := by
      by_cases hz : z ≤ 0
      · rw [Shared.profile_of_nonpos hP.toIsProfile hz]
      · have h := Shared.profile_monotone hP.toIsProfile (le_of_lt (lt_of_not_ge hz))
        rwa [Shared.profile_of_nonpos hP.toIsProfile le_rfl] at h
    linarith [hprefix, hcost, hPnonneg (s - (c.bins : ℝ) * a)]
  · contradiction

/-- The fixed sparse-prefix gate supplies the sparse rows of Row 2. -/
theorem sparseRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ cutoff) (hex : bound < P cutoff) {c : Cell}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : sparseRowOK c r = true) :
    ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (cutoff - (i : ℝ) * a) ≤
      cost (c.position a) r := by
  have hsample : ((NQ.ofFrac 921 3080).val : ℝ) = cutoff := by norm_num [NQ.val_ofFrac, cutoff]
  refine sparseRow_sound_at hP (le_of_eq hsample.symm) (by norm_num [cutoff])
    (sparsePrefix U S P a hP hS ha ha' hex) hlo hhi ?_ hr
  rw [sparseCutoffAt_value, hsample]
  have haLo : (0 : ℝ) ≤ c.aLo.val := by exact_mod_cast NQ.val_nonneg c.aLo
  exact max_le (by norm_num [cutoff]) (max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) haLo))
    (by norm_num [cutoff]))

end Erdos361.Row2.Dual
