module

public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reversed windows at zero minimum scale -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The reverse pairs cover all but a remainder below the period. -/
private theorem seven_end_reverse_finite {S : AddSubmonoid ℕ} {x T : ℕ}
    (hx : 0 < x) (hxS : x ∈ S)
    (hm : (x : ℝ) + 13 / 48 * T < semigroupPrefixCard S T) :
    ∃ u v : ℕ, u ≤ v ∧ u + v ≤ T + 2 * x ∧
      13 / 24 * (x : ℝ) < (rowResidues S x u).card + ((rowResidues S x v).card : ℝ) := by
  set k := T / x
  have hle : k * x ≤ T := Nat.div_mul_le_self _ _
  have hlt : T < k * x + x := by
    have := Nat.lt_mul_div_succ T hx
    rw [Nat.mul_succ, Nat.mul_comm x] at this
    exact this
  by_contra! hno
  have hcount := Row2.finite_reverse (rate := 13 / 24) hxS hx hle (by
    intro i hi
    have hleft := Nat.mul_le_mul_right x hi.le
    have hright := Nat.mul_le_mul_right x (show k - 1 - i ≤ k by omega)
    have hpair : i * x + (k - 1 - i) * x + x = k * x := by
      rw [← Nat.add_mul, ← Nat.succ_mul, show (i + (k - 1 - i)).succ = k by omega]
    rcases le_total (T - i * x) (T - (k - 1 - i) * x) with h | h
    · exact hno _ _ h (by omega)
    · rw [add_comm]
      exact hno _ _ h (by omega))
  have hr : (semigroupPrefixCard S (T - k * x) : ℝ) ≤ x := by
    exact_mod_cast (Shared.semigroupPrefixCard_le_self S (T - k * x)).trans
      (by omega : T - k * x ≤ x)
  linarith only [hm, hcount, hr, (Nat.cast_le (α := ℝ)).mpr hle]

/-- The excess of `1/24` over half a period forces the saturated index below
twelve. The tail begins within four periods of the prefix cutoff. -/
private theorem seven_end_quotient {S : AddSubmonoid ℕ} {n x T : ℕ}
    (hn : n ∉ S) (h30 : 30 ∣ n) (hx : 0 < x) (hxS : x ∈ S)
    (hm : (x : ℝ) + 13 / 48 * T < semigroupPrefixCard S T)
    (hbudget : 2 * T + 3 * x < n) :
    ∃ e ∈ Set.Iic (11 : ℕ), ∃ C : Finset (ZMod e),
      (e = 7 ∨ e = 9 ∨ e = 11) ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ (n : ZMod e) ∉ C + C ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C → T + 4 * x ≤ z → z ∈ S := by
  classical
  obtain ⟨u, v, huv, hsum, hgt⟩ := seven_end_reverse_finite hx hxS hm
  let M := (rowResidues S x u).card + (rowResidues S x v).card
  have hex : 13 / 24 * (x : ℝ) < M := by simpa only [M, Nat.cast_add] using hgt
  have hstrict : x < 2 * M := by
    exact_mod_cast (show (x : ℝ) < 2 * M by linarith [(Nat.cast_pos (α := ℝ)).mpr hx])
  obtain ⟨e, A, B, h⟩ := halfWordSaturatedWindow hxS hx hn
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 30).trans h30)) huv (by omega) hstrict
  have hcap : 2 * M * e ≤ (e + 1) * x := by
    calc
      _ ≤ 2 * ((A.card + B.card) * (x / e)) * e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.capacity)
      _ = _ := by rw [Nat.mul_assoc 2, Nat.mul_assoc, Nat.div_mul_cancel h.orderDvd,
        ← Nat.mul_assoc, h.rank]
  have he : e ≤ 11 := by
    have hcap' : 2 * (M : ℝ) * e ≤ ((e : ℝ) + 1) * x := by exact_mod_cast hcap
    have hmul := mul_lt_mul_of_pos_right hex ((Nat.cast_pos (α := ℝ)).mpr h.orderPos)
    have hlt : (e : ℝ) < 12 := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) x)
      linarith only [hmul, hcap']
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hno : ¬ e ∣ 30 := fun hd => h.targetNotDvd (hd.trans h30)
  have horders : ∀ d ≤ 11, d % 2 = 1 → ¬ d ∣ 30 → d = 7 ∨ d = 9 ∨ d = 11 := by decide
  have hzero : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add h.zero (h.nested h.zero)
  refine ⟨e, he, A + B, horders e he (Nat.odd_iff.mp h.orderOdd) hno, hzero, h.halfRank,
    h.omits, fun z hz hcut => h.tail z hz ?_⟩
  have hle : u + v + 2 * e ≤ z := by
    have := Nat.le_of_dvd hx h.orderDvd
    omega
  have hr : (u : ℝ) + v + 2 * e ≤ z := by exact_mod_cast hle
  linarith only [hr, Nat.cast_nonneg (α := ℝ) x]

/-- At zero minimum scale an extremal prefix has a saturated quotient of
order seven, nine or eleven, full above the cutoff. -/
theorem seven_end_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : StandingProfile U S P 0) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 1 / 8 ≤ P (11 / 24)) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), (e = 7 ∨ e = 9 ∨ e = 11) ∧
      0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧ (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ c ∈ C, LabelTail U S e c (11 / 24) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊(11 / 24 : ℝ) * n⌋₊
  have hT (n : ℕ) : (T n : ℝ) ≤ 11 / 24 * n := Nat.floor_le (by positivity)
  have hgap := ((hP.tendsto (11 / 24)).sub hP.scale).eventually
    (lt_mem_nhds (show 13 / 48 * (11 / 24) < P (11 / 24) - 0 by linarith))
  have hsat : ∀ᶠ n in U, ∃ e ∈ Set.Iic (11 : ℕ), ∃ C : Finset (ZMod e),
      (e = 7 ∨ e = 9 ∨ e = 11) ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ (n : ZMod e) ∉ C + C ∧
      ∀ z : ℕ, (z : ZMod e) ∈ C → T n + 4 * x n ≤ z → z ∈ S n := by
    filter_upwards [hP.omits, hS, hgap, hP.le_atTop (eventually_gt_atTop 0),
      hP.scale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 36))]
      with n ho hs hg hn hx
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine seven_end_quotient ho hs.1 hs.2 (Row2.leastPositive_mem hs.2) ?_ ?_
    · change _ < (semigroupPrefixCard (S n) (T n) : ℝ) / n - (x n : ℝ) / n at hg
      rw [← sub_div] at hg
      linarith only [(lt_div_iff₀ hn').mp hg, hT n]
    · change (x n : ℝ) / n < _ at hx
      exact_mod_cast (show 2 * (T n : ℝ) + 3 * x n < n by
        linarith only [(div_lt_iff₀ hn').mp hx, hT n])
  obtain ⟨e, _, hev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iic 11)).mp hsat
  obtain ⟨_, _, he, _⟩ := hev.exists
  let _ : NeZero e := ⟨by omega⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hev
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨n, hbn, _, hc, hcard, hmiss, _⟩ := (hb.and hC).exists
  refine ⟨e, b, C, he, hc, hcard, hbn ▸ hmiss, hb, fun c hmem ε hε => ?_⟩
  filter_upwards [hC, hP.scale.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    hP.le_atTop (eventually_gt_atTop 0)] with n hn hx hn₀ z hz hcut
  refine hn.2.2.2.2 z (hz ▸ hmem) ?_
  change (x n : ℝ) / n < _ at hx
  exact_mod_cast (show (T n : ℝ) + 4 * x n ≤ z by
    linarith only [hT n, hcut, (div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hx])

end Erdos361.Reciprocal
