module

public import Erdos361.UpperBound.Outer.LowBands.JoinTrim
public import Erdos361.UpperBound.Outer.LowBands.Profile
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The large minimum at the band-five join -/

@[expose] public section

open Filter

namespace Erdos361

/-- A minimum of at least `5 n / 42` gives the band-five prefix bound at the join. -/
theorem semigroupPrefixCard_le_band5Trim {n x : ℕ} {S : AddSubmonoid ℕ} (hmiss : n ∉ S)
    (hdiv : 2 ∣ n) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (htrim : (5 / 42 : ℝ) * n ≤ x) :
    (semigroupPrefixCard S ⌊(4 / 21 : ℝ) * n⌋₊ : ℝ) ≤ n * (1 / 42) + 2 := by
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 5 = 1 / 42 := by norm_num [bandBaseline]
  rw [← hjoin, ← hbase]
  apply semigroupPrefixCard_le_joinTrim (by decide) hmiss
  · intro i hi hi'
    have : i < 3 := by omega
    interval_cases i <;> simp_all
  · intro y hy hy0
    have hxy : (x : ℝ) ≤ y := by exact_mod_cast hmin y hy hy0
    rw [hjoin, hbase]
    norm_num
    linarith

/-- A limiting minimum strictly above the trim bounds the band-five join profile. -/
theorem band5_trim_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 2 ∣ n) (ha : 5 / 42 < a) :
    P (4 / 21) ≤ 1 / 42 := by
  refine profile_le_of_eventually_card_le (C := 2) hP.toIsProfile ?_
  filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn,
    hP.scale.eventually (lt_mem_nhds ha)] with n hmiss hn0 hdiv hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  exact semigroupPrefixCard_le_band5Trim (x := leastPositive (S n)) hmiss hdiv
    (fun y hy hy0 => Nat.sInf_le ⟨hy0, hy⟩) ((lt_div_iff₀ hnR).mp hA).le

end Erdos361
