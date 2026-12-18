module

public import Erdos361.Exact.SevenRightData
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reversed windows at zero minimum scale below two fifths

Past one twentieth the average density is strictly above 13/50,
even at the left endpoint. The resulting pair exceeds 13/25 of
a period, which keeps the saturated order below 25.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- Reverse the complete windows in the interval from G to T.
The remaining initial segment has length less than one period. -/
private theorem seven_right_finite_pair {S : AddSubmonoid ℕ} {x G T : ℕ}
    (hx : 0 < x) (hxS : x ∈ S) (hGT : G ≤ T)
    (hm : (semigroupPrefixCard S G : ℝ) + x + 13 / 50 * ((T : ℝ) - G) <
      semigroupPrefixCard S T) :
    ∃ u v : ℕ, u ≤ v ∧ u + v ≤ T + G + 2 * x ∧
      13 / 25 * (x : ℝ) < (rowResidues S x u).card + ((rowResidues S x v).card : ℝ) := by
  set k := (T - G) / x
  have hw : k * x ≤ T - G := Nat.div_mul_le_self _ _
  have hrem : T - G < k * x + x := by
    have h := Nat.lt_mul_div_succ (T - G) hx
    rwa [Nat.mul_succ, Nat.mul_comm x] at h
  by_contra! hno
  have hcount := Row2.finite_reverse (T := T) (k := k) (rate := 13 / 25) hxS hx (by omega) (by
    intro i hi
    have hleft := Nat.mul_le_mul_right x hi.le
    have hright := Nat.mul_le_mul_right x (show k - 1 - i ≤ k by omega)
    have hpair : i * x + (k - 1 - i) * x + x = k * x := by
      rw [← Nat.add_mul, ← Nat.succ_mul, show (i + (k - 1 - i)).succ = k by omega]
    rcases le_total (T - i * x) (T - (k - 1 - i) * x) with h | h
    · exact hno _ _ h (by omega)
    · rw [add_comm]
      exact hno _ _ h (by omega))
  have hr : (semigroupPrefixCard S (T - k * x) : ℝ) ≤ semigroupPrefixCard S G + (x : ℝ) := by
    exact_mod_cast (semigroupPrefixCard_le_add S (by omega : G ≤ T - k * x)).trans
      (by omega : semigroupPrefixCard S G + (T - k * x - G) ≤ semigroupPrefixCard S G + x)
  have hw' : ((k * x : ℕ) : ℝ) + G ≤ T := by exact_mod_cast (show k * x + G ≤ T by omega)
  linarith only [hm, hcount, hr, hw']

/-- The strict excess bounds the order, while the physical tail
starts within four periods of the sum of the two cutoffs. -/
private theorem seven_right_finite_tail {S : AddSubmonoid ℕ} {n x G T : ℕ}
    (hn : n ∉ S) (h60 : 60 ∣ n) (hx : 0 < x) (hxS : x ∈ S) (hGT : G ≤ T)
    (hm : (semigroupPrefixCard S G : ℝ) + x + 13 / 50 * ((T : ℝ) - G) <
      semigroupPrefixCard S T) (hbudget : 2 * (T + G) + 3 * x < n) :
    ∃ e ∈ Set.Iic (24 : ℕ), ∃ C : Finset (ZMod e),
      7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ (n : ZMod e) ∉ C + C ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C → T + G + 4 * x ≤ z → z ∈ S := by
  classical
  obtain ⟨u, v, huv, hsum, hgt⟩ := seven_right_finite_pair hx hxS hGT hm
  let M := (rowResidues S x u).card + (rowResidues S x v).card
  have hex : 13 / 25 * (x : ℝ) < M := by simpa only [M, Nat.cast_add] using hgt
  have hstrict : x < 2 * M := by
    exact_mod_cast (show (x : ℝ) < 2 * M by linarith [(Nat.cast_pos (α := ℝ)).mpr hx])
  obtain ⟨e, A, B, h⟩ := halfWordSaturatedWindow hxS hx hn
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans h60)) huv (by omega) hstrict
  have hcap : 2 * M * e ≤ (e + 1) * x := by
    calc
      _ ≤ 2 * ((A.card + B.card) * (x / e)) * e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.capacity)
      _ = _ := by rw [Nat.mul_assoc 2, Nat.mul_assoc, Nat.div_mul_cancel h.orderDvd,
        ← Nat.mul_assoc, h.rank]
  have he : e ≤ 24 := by
    have hcap' : 2 * (M : ℝ) * e ≤ ((e : ℝ) + 1) * x := by exact_mod_cast hcap
    have hmul := mul_lt_mul_of_pos_right hex ((Nat.cast_pos (α := ℝ)).mpr h.orderPos)
    have hlt : (e : ℝ) < 25 := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) x)
      linarith only [hmul, hcap']
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hno : ¬ e ∣ 60 := fun hd => h.targetNotDvd (hd.trans h60)
  have hzero : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add h.zero (h.nested h.zero)
  refine ⟨e, he, A + B, A10.seven_le_of_not_dvd_sixty h.orderPos hno, h.orderOdd, hno,
    hzero, h.halfRank, h.omits, fun z hz hcut => h.tail z hz ?_⟩
  have hle : u + v + 2 * e ≤ z := by
    have := Nat.le_of_dvd hx h.orderDvd
    omega
  have hr : (u : ℝ) + v + 2 * e ≤ z := by exact_mod_cast hle
  linarith only [hr, Nat.cast_nonneg (α := ℝ) x]

/-- The saturated labels are full above the sum of the two limiting
cutoffs, strictly before eleven twenty-fourths. -/
theorem seven_right_zero_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s : ℝ} (D : SevenRightData U S P 0 s) (hs : Row17.SparsePrefix P s) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧
      0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ ∀ c ∈ C, LabelTail U S e c (s + 1 / 20) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let G (n : ℕ) := ⌊(1 / 20 : ℝ) * n⌋₊
  have hl : 1 / 20 ≤ s := by linarith only [D.hl]
  have hs₀ : 0 ≤ s := by linarith only [hl]
  have hT (n : ℕ) : (T n : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hG (n : ℕ) : (G n : ℝ) ≤ 1 / 20 * n := Nat.floor_le (by positivity)
  have hT' : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs₀))
  have hG' : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 (1 / 20)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hup := ((D.hP.tendsto (1 / 20)).add D.hP.scale).add ((hT'.sub hG').const_mul (13 / 50 : ℝ))
  have hgap : 0 < P s - (P (1 / 20) + 0 + 13 / 50 * (s - 1 / 20)) := by
    have hp := hs _ le_rfl hl
    norm_num [Row17.prefixCap] at hp
    linarith only [D.hm, D.hl, hp]
  have hsat : ∀ᶠ n in U, ∃ e ∈ Set.Iic (24 : ℕ), ∃ C : Finset (ZMod e),
      7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ (n : ZMod e) ∉ C + C ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C → T n + G n + 4 * x n ≤ z → z ∈ S n := by
    filter_upwards [D.hP.omits, D.hS, D.hP.le_atTop (eventually_gt_atTop 0),
      ((D.hP.tendsto s).sub hup).eventually (lt_mem_nhds hgap),
      D.hP.scale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30))]
      with n ho hd hn hg hx
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine seven_right_finite_tail ho hd.1 hd.2 (Row2.leastPositive_mem hd.2)
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hl hn'.le)) ?_ ?_
    · have h := sub_pos.mp hg
      unfold prefixDensity at h
      rw [← sub_div, ← mul_div_assoc, ← add_div, ← add_div] at h
      exact (div_lt_div_iff_of_pos_right hn').mp h
    · change (x n : ℝ) / n < _ at hx
      exact_mod_cast (show 2 * ((T n : ℝ) + G n) + 3 * x n < n by
        linarith only [(div_lt_iff₀ hn').mp hx, hT n, hG n, mul_lt_mul_of_pos_right D.hu hn'])
  obtain ⟨e, _, hev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iic 24)).mp hsat
  obtain ⟨_, _, he, ho, hno, _⟩ := hev.exists
  let _ : NeZero e := ⟨by omega⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hev
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨n, hbn, _, _, _, hc, hcard, hmiss, _⟩ := (hb.and hC).exists
  refine ⟨e, b, C, he, ho, hno, hc, hcard, hbn ▸ hmiss, hb, fun c hmem ε hε => ?_⟩
  filter_upwards [hC, D.hP.scale.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hx hn₀ z hz hcut
  refine hn.2.2.2.2.2.2 z (hz ▸ hmem) ?_
  change (x n : ℝ) / n < _ at hx
  exact_mod_cast (show (T n : ℝ) + G n + 4 * x n ≤ z by
    linarith only [hT n, hG n, hcut, (div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hx])

end Erdos361.Reciprocal
