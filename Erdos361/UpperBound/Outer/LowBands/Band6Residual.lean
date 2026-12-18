module

public import Erdos361.UpperBound.Outer.LowBands.Band6RecordedResidual
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import Erdos361.UpperBound.Outer.LowBands.Band6Donor
import Erdos361.UpperBound.Outer.LowBands.Band6EarlyDonorLimit
import Erdos361.UpperBound.Outer.LowBands.Band6HighScale
import Erdos361.UpperBound.Outer.LowBands.Band7Donor
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Erdos361.UpperBound.Outer.LowBands.JoinTrim
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The residual case of band six

The recorded cover applies up to scale `1/10`, the single row up to `3/28`, and the join
trim from `3/28` on. With a diverging top order, two intervals use the donor argument.
The first uses the terminal word of five top and three donor copies, and the second uses
the reciprocal cap for the top row. -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense
open Certificates.BandsScalar (real)
open Certificates.LowBandsResidual

/-- On multiples of `420`, a missing sixfold top quotient of order at least 44 and sparse
fibers below order 32 bound the join profile once the early diverging donor interval closes. -/
theorem band6_residual_le_of_early {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d))
    (hfib : ∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d)
    (hearly : 33 / 448 ≤ a → a ≤ 1 / 13 →
      (∀ D : ℕ, ∀ᶠ n : ℕ in U, ∃ d, D ≤ d ∧ 44 ≤ d ∧ d ∣ leastPositive (S n) ∧
        Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d)) →
      P (9 / 56) ≤ 1 / 56) :
    P (9 / 56) ≤ 1 / 56 := by
  have hjoin : bandJoin 6 = 9 / 56 := by norm_num [bandJoin, bandBaseline]
  have hbaseline : bandBaseline 6 = 1 / 56 := by norm_num [bandBaseline]
  have hjoin₀ : 0 ≤ bandJoin 6 := by rw [hjoin]; norm_num
  let T (n d : ℕ) : Prop := 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
    Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
    ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d)
  let A (n : ℕ) : ℝ := (leastPositive (S n) : ℝ) / n
  let admissible (D n : ℕ) : Prop := ∃ d, T n d ∧
    (d < D ∨ D ≤ d ∧ (A n ≤ 33 / 448 ∨ 9 / 112 < A n))
  change ∀ᶠ n : ℕ in U, ∃ d, T n d at htop
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 32, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  -- Each admitted top witness gives a finite prefix bound with the same correction.
  have hper (D : ℕ) (hD : 1 ≤ D) : ∀ᶠ n : ℕ in U, admissible D n →
      (semigroupPrefixCard (S n) ⌊bandJoin 6 * n⌋₊ : ℝ) ≤
        n * (bandBaseline 6 + bandJoin 6 / D) + (D + 2) := by
    filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn, hx, hfibs]
      with n hmiss hn0 hdiv hx0 hfibn ⟨d, ⟨hd, hdx, _, hsupp, hword⟩, hcase⟩
    set x := leastPositive (S n)
    have hxS : x ∈ S n := leastPositive_mem hx0
    have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy0, hy⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have herr : 0 ≤ (n : ℝ) * (bandJoin 6 / D) :=
      mul_nonneg hnR.le (div_nonneg hjoin₀ (by positivity))
    rw [mul_add]
    rcases le_or_gt ((x : ℝ) / n) (3 / 28) with htrim | htrim
    · let fixed : Bool := decide (d < D)
      have hdcase : if fixed then d < D else D ≤ d := by
        by_cases h : d < D
        · simp [fixed, h]
        · simpa [fixed, h] using Nat.le_of_not_gt h
      have hsparse := sparsePhases_of_fibers (n := n) (E := ⌊bandJoin 6 * n⌋₊) (J := 32) hx0 hxS
        fun q hq hq32 hqx hqn r => by
          rw [hjoin]
          exact hfibn q (Finset.mem_range.mpr hq32) hq hqx hqn r
      rw [← hjoin] at hsupp hword
      rcases le_or_gt ((x : ℝ) / n) (1 / 10) with hsmall | hsmall
      · have h := semigroupPrefixCard_le_band6_of_donorRows fixed hn0 hx0 hxS hmin hmiss
          hD hdiv hsparse hd hdx hsupp hword hdcase hsmall (by
            intro hf c hc hlo hhi
            have hends : (33 / 448 : ℝ) ≤ real c.lo ∧ real c.hi ≤ 9 / 112 := by
              simp only [band6DonorCells, List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl <;>
                norm_num [band6PlainCell, real, Certificates.NQ.val, Certificates.NQ.den]
            rcases hcase with h | ⟨_, h | h⟩
            · simp [fixed, h] at hf
            · exact False.elim ((hends.1.trans_lt hlo).not_ge h)
            · exact False.elim (h.not_ge (hhi.trans hends.2)))
        linarith
      · obtain ⟨hrows, -⟩ := band6_scalarModels fixed hn0 hx0 hxS hmin hmiss
          hD hdiv hsparse hd hdx hsupp hword hdcase
        have hsum := band6_high_rows_le fixed hsmall.le htrim hrows
        have hbase : bandBase 6 (bandJoin 6) = bandBaseline 6 := by
          norm_num [bandBase, bandJoin, bandBaseline]
        have h := semigroupPrefixCard_le_of_correctedSum (k := 6) (s := bandJoin 6)
          hn0 hx0 hxS hmin (by rwa [min_self])
        rw [hbase] at h
        linarith
    · have h := semigroupPrefixCard_le_joinTrim (k := 6) (by norm_num) hmiss
        (fun i hi hi3 => dvd_trans (by
          have : i < 3 := by omega
          interval_cases i <;> norm_num) hdiv)
        (fun y hy hy0 => by
          have hxy : (x : ℝ) ≤ y := by exact_mod_cast hmin y hy hy0
          rw [lt_div_iff₀ hnR] at htrim
          rw [hjoin, hbaseline]
          norm_num
          linarith)
      linarith
  -- Choose the correction cutoff after the error tolerance.
  have hfinish (D₁ : ℕ) (hb : ∀ D : ℕ, D₁ ≤ D → ∀ᶠ n : ℕ in U, admissible D n) :
      P (9 / 56) ≤ 1 / 56 := by
    rw [← hjoin, ← hbaseline]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨D, hD⟩ := exists_nat_gt (max (bandJoin 6 / ε) (D₁ : ℝ))
    have hDR : (0 : ℝ) < D :=
      ((div_nonneg hjoin₀ hε.le).trans (le_max_left _ _)).trans_lt hD
    have hD1 : 1 ≤ D := by exact_mod_cast hDR
    have hDD : D₁ ≤ D := by exact_mod_cast ((le_max_right _ _).trans hD.le)
    have hsmall : bandJoin 6 / D < ε := by
      have h := (le_max_left _ _).trans_lt hD
      rw [div_lt_iff₀ hε] at h
      rw [div_lt_iff₀ hDR]
      linarith
    have hlim : P (bandJoin 6) ≤ bandBaseline 6 + bandJoin 6 / D :=
      profile_le_of_eventually_card_le hP.toIsProfile
        (((hb D hDD).and (hper D hD1)).mono fun n h => h.2 h.1)
    linarith
  by_cases hdiv : ∀ D : ℕ, ∀ᶠ n : ℕ in U, ∃ d, D ≤ d ∧ T n d
  · -- The top orders diverge.
    rcases lt_or_ge a (33 / 448) with ha | ha
    · refine hfinish 0 fun D _ => ?_
      filter_upwards [hdiv D, hP.scale.eventually (gt_mem_nhds ha)] with n ⟨d, hdD, hT⟩ hA
      exact ⟨d, hT, Or.inr ⟨hdD, Or.inl hA.le⟩⟩
    rcases le_or_gt a (9 / 112) with ha' | ha'
    · rcases lt_or_ge a (1 / 13) with ha₁ | ha₁
      · exact hearly ha ha₁.le fun D => (hdiv D).mono fun n ⟨d, hdD, hd, hdx, _, hsupp, hword⟩ =>
          ⟨d, hdD, hd, hdx, hsupp, hword⟩
      · have hcap := profile_le_add_of_topCap hP (k := 6) (by norm_num)
          (by linarith : a < 9 / 56) hx fun D =>
            (hdiv D).mono fun n ⟨d, hdD, _, hdx, _, hsupp, _⟩ => ⟨d, hdD, hdx, hsupp.card⟩
        rw [Nat.cast_ofNat] at hcap
        exact band6_donor_le hP ha₁ ha' (by linarith)
    · refine hfinish 0 fun D _ => ?_
      filter_upwards [hdiv D, hP.scale.eventually (lt_mem_nhds ha')] with n ⟨d, hdD, hT⟩ hA
      exact ⟨d, hT, Or.inr ⟨hdD, Or.inr hA⟩⟩
  · -- The top orders stay below some bound.
    simp only [not_forall] at hdiv
    obtain ⟨D₀, hD₀⟩ := hdiv
    refine hfinish D₀ fun D hDD => ?_
    filter_upwards [htop, Ultrafilter.eventually_not.mpr hD₀] with n ⟨d, hT⟩ hbd
    have hdD : d < D₀ := not_le.mp fun h => hbd ⟨d, h, hT⟩
    exact ⟨d, hT, Or.inl (hdD.trans_le hDD)⟩

/-- **Residual case of band six.** A missing sixfold top quotient of order at least 44 and
sparse fibers at missing orders below 32 bound the join profile by `1/56` on multiples
of `420`. -/
theorem band6_residual_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d))
    (hfib : ∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    P (9 / 56) ≤ 1 / 56 :=
  band6_residual_le_of_early hP hn hx htop hfib fun ha₀ ha₁ hdiv =>
    band6_earlyDonor_le hP ha₀ (ha₁.trans (by norm_num)) hn hx hdiv hfib

end Erdos361
