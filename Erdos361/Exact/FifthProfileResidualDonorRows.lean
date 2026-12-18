module

public import Erdos361.Exact.FifthProfileResidualData
public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
import Erdos361.Certificates.LowBandsResidual.Band5Profile27
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical rows for the short donor at four twenty-firsts

The top row is bounded by fivefold projection. In the three-row
case the middle row has an eightfold budget. Each small quotient
uses the half-full fiber bound at the join.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem fifth_donor_sparse (D : FifthProfileData U S P a s) (hlarge : FifthLargeTop U S) :
    ∀ᶠ n : ℕ in U, SparsePhases (S n) n (leastPositive (S n)) ⌊(4 / 21 : ℝ) * n⌋₊ 28 := by
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 28, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun _ h => absurd h (lt_irrefl 0)
    · exact (hlarge.2 d hd0 (Finset.mem_range.mp hd)).mono fun _ h _ => h
  filter_upwards [D.hx, hfibs] with n hx hfib
  exact sparsePhases_of_fibers hx (Row2.leastPositive_mem hx)
    fun d hd hdJ => hfib d (Finset.mem_range.mpr hdJ) hd

/-- Every row with positive limiting width has the mass of the
corresponding window. -/
theorem fifth_donor_rows (D : FifthProfileData U S P a s) (ha : 0 < a)
    (i : ℕ) (hi : (i + (1 : ℝ)) * a < 4 / 21) :
    Tendsto (fun n : ℕ => bandRowMass (S n) n (leastPositive (S n)) ⌊(4 / 21 : ℝ) * n⌋₊ i)
      U (𝓝 (windowMass P a (4 / 21 - i * a))) := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊(4 / 21 : ℝ) * n⌋₊
  have hE : Tendsto (fun n : ℕ => (E n : ℝ) / n) U (𝓝 (4 / 21)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hx (k : ℕ) : Tendsto (fun n : ℕ => ((k * x n : ℕ) : ℝ) / n) U (𝓝 (k * a)) := by
    simpa only [x, Nat.cast_mul, mul_div_assoc] using D.hP.scale.const_mul (k : ℝ)
  have htop := (Row2.sub_cutoff_limit D.hP.le_atTop hE (hx i) (by linarith)).2
  have hrow := (Row2.sub_cutoff_limit D.hP.le_atTop hE (hx (i + 1)) (by simpa using hi)).1
  refine (projectedPrefixLimit U S P x a D.hP.toIsProfile
    (Row2.minimumPeriod D.hP D.hx ha) (fun n => E n - i * x n) _ htop).congr' ?_
  filter_upwards [hrow, D.hx] with n hn hx0
  have h : i < E n / x n := (Nat.le_div_iff_mul_le hx0).mpr hn
  exact (ite_eq_left h).symm

private theorem fifth_donor_power (D : FifthProfileData U S P a s) (hlarge : FifthLargeTop U S)
    (ha : 0 < a) {i h : ℕ} (hi : (i + (1 : ℝ)) * a < 4 / 21)
    (hh : 5 ≤ h) (hb : h * (4 / 21 - i * a) < 1 + a)
    (hc : residualSmall5Through27 h / 2 ≤ residualLarge5Through27 h) :
    windowMass P a (4 / 21 - i * a) ≤ a * residualLarge5Through27 h := by
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊(4 / 21 : ℝ) * n⌋₊
  have hE : Tendsto (fun n : ℕ => (E n : ℝ) / n) U (𝓝 (4 / 21)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hx : Tendsto (fun n : ℕ => ((i * x n : ℕ) : ℝ) / n) U (𝓝 (i * a)) := by
    simpa only [x, Nat.cast_mul, mul_div_assoc] using D.hP.scale.const_mul (i : ℝ)
  have htop := (Row2.sub_cutoff_limit D.hP.le_atTop hE hx (by linarith)).2
  have hbud := ((htop.const_mul (h : ℝ)).sub D.hP.scale).eventually
    (gt_mem_nhds (show h * (4 / 21 - i * a) - a < 1 by linarith))
  apply le_of_tendsto_of_tendsto (fifth_donor_rows D ha i hi) (D.hP.scale.mul_const _)
  filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0), D.hx, D.hd, D.hP.omits,
    fifth_donor_sparse D hlarge, hbud] with n hn hx0 hdiv hmiss hsparse hb₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbudget : h * (E n - i * x n) < n + x n := by
    change (h : ℝ) * (((E n - i * x n : ℕ) : ℝ) / n) - (x n : ℝ) / n < 1 at hb₀
    rw [← mul_div_assoc, ← sub_div, div_lt_iff₀ hn'] at hb₀
    exact_mod_cast (show (h : ℝ) * ((E n - i * x n : ℕ) : ℝ) < n + (x n : ℝ) by linarith)
  have hev : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hdiv)
  obtain ⟨d, hdx, hdn, hd, hj, hrank⟩ := exists_pureRowRank_even hmiss
    (Row2.leastPositive_mem hx0) hx0 (by omega) hbudget hev
  have hcaps := residual5Through27_ranks hh hd (fun h => hdn (h.trans hdiv)) hj hrank
  have hpos : 0 ≤ (x n : ℝ) / n := by positivity
  rcases lt_or_ge d 28 with hsmall | hbig
  · have hu := bandRowMass_le_halfRank (i := i) hn hx0 hd hdx hdn hsmall le_rfl hsparse
    rw [mul_div_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (hcaps.1 hsmall) (by norm_num : (0 : ℝ) ≤ 2)).trans hc) hpos)
  · exact (bandRowMass_le_rank (S := S n) (E := E n) (i := i) hn hx0 hd hdx le_rfl).trans
      (mul_le_mul_of_nonneg_left (hcaps.2 hbig) hpos)

/-- The arity-five bound rules out the endpoint with zero donor width. -/
theorem fifth_donor_endpoint (D : FifthProfileData U S P a s) (hlarge : FifthLargeTop U S)
    (ha : a = 2 / 21) : False := by
  have hp : residualSmall5Through27 5 = 1 / 4 := by
    change real (⟨1, 3⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have hl : residualLarge5Through27 5 = 7 / 32 := by
    change real (⟨7, 31⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have h := fifth_donor_power D hlarge (by linarith) (i := 0) (h := 5)
    (by norm_num; linarith) le_rfl (by norm_num; linarith) (by rw [hp, hl]; norm_num)
  norm_num [windowMass, hl] at h
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (4 / 21 - a) (by linarith)] at h
  linarith [D.hj]

/-- The middle window of a three-row donor obeys the arity-eight bound. -/
theorem fifth_donor_middle (D : FifthProfileData U S P a s) (hlarge : FifthLargeTop U S)
    (ha : 5 / 84 ≤ a) (hb : a ≤ 1 / 16) :
    P (4 / 21 - a) - P (4 / 21 - 2 * a) ≤ a * (6 / 43) := by
  have hp : residualSmall5Through27 8 = 2 / 11 := by
    change real (⟨2, 10⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have hl : residualLarge5Through27 8 = 6 / 43 := by
    change real (⟨6, 42⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have h := fifth_donor_power D hlarge (by linarith) (i := 1) (h := 8)
    (by norm_num; linarith) (by decide) (by norm_num; linarith) (by rw [hp, hl]; norm_num)
  rwa [windowMass, Nat.cast_one, one_mul, show 4 / 21 - a - a = 4 / 21 - 2 * a by ring, hl] at h

end Erdos361.Reciprocal
