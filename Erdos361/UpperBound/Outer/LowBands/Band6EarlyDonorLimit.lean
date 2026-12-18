module

public import Erdos361.UpperBound.Outer.LowBands.Band6DonorWord
public import Erdos361.UpperBound.Outer.LowBands.Band6ScalarModels
import Erdos361.UpperBound.Outer.LowBands.Band7Donor
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The first band-six donor cell in the profile limit

The two physical rows converge to the last stretch and the donor prefix at the join. The
minimum excess over the three terminal word budgets is nonpositive. This property passes to
the profile first along the ultrafilter and then as the density correction tends to zero. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared Certificates.LowBandsDense

/-- The weighted rank at `(5, 3)` has numerator at most `d + 6`. -/
private theorem earlyDonor_rank_costs {d j j' : ℕ}
    (hd : 0 < d) (hm : ¬ d ∣ 420) (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : 5 * (j - 1) + 3 * (j' - 1) + 2 ≤ d) :
    (d < 32 → (5 * (j : ℝ) + 3 * j') / d ≤ 7 / 4) ∧
    (32 ≤ d → (5 * (j : ℝ) + 3 * j') / d ≤ 19 / 16) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrankR : 5 * (j : ℝ) + 3 * j' ≤ d + 6 := by
    exact_mod_cast (show 5 * j + 3 * j' ≤ d + 6 by omega)
  have hbase : (5 * (j : ℝ) + 3 * j') / d ≤ 1 + 6 / d := by
    rw [← div_self hdR.ne', ← add_div]
    exact div_le_div_of_nonneg_right hrankR hdR.le
  have horder (c : ℕ) (hc : 0 < c) (hcd : c ≤ d) :
      (5 * (j : ℝ) + 3 * j') / d ≤ 1 + 6 / c := by
    have hh : (6 : ℝ) / d ≤ 6 / c :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hc) (by exact_mod_cast hcd)
    exact hbase.trans (add_le_add le_rfl hh)
  have hd₈ : 8 ≤ d := by
    by_contra! h
    interval_cases d <;> norm_num at hm
  constructor
  · intro _
    convert horder 8 (by norm_num) hd₈ using 1
    norm_num
  · intro hd₃₂
    convert horder 32 (by norm_num) hd₃₂ using 1
    norm_num

/-- **The early donor window with diverging top orders.** The two physical rows obey
the terminal word alternatives in the limit, so the profile closes at the baseline. -/
theorem band6_earlyDonor_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha₀ : 33 / 448 ≤ a) (ha₁ : a ≤ 69 / 896)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ D : ℕ, ∀ᶠ n : ℕ in U, ∃ d, D ≤ d ∧ 44 ≤ d ∧ d ∣ leastPositive (S n) ∧
      Support d 6 (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(9 / 56 : ℝ) * n⌋₊) 6 (n : ZMod d))
    (hfib : ∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊(9 / 56 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) :
    P (9 / 56) ≤ 1 / 56 := by
  have hcap : P (9 / 56) ≤ a / 6 + P (9 / 56 - a) := by
    have h := profile_le_add_of_topCap hP (k := 6) (by norm_num) (by linarith : a < 9 / 56)
      hx (fun D => (htop D).mono fun n ⟨d, hD, _, hdx, hsupp, _⟩ => ⟨d, hD, hdx, hsupp.card⟩)
    simpa only [Nat.cast_ofNat] using h
  apply band6_earlyDonor_le_of_terminalWord hP ha₀ ha₁ hcap
  let s : ℝ := 9 / 56
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊s * n⌋₊
  let A (n : ℕ) := (x n : ℝ) / n
  let X := P s - P (s - a)
  let Y := P (s - a)
  let R (n i : ℕ) := bandRowMass (S n) n (x n) (E n) i
  let C (D n i : ℕ) := correctedBandRowMass (S n) 6 n (x n) (E n) D i
  have hjoin : bandJoin 6 = s := by norm_num [s, bandJoin, bandBaseline]
  have ha : 0 < a := by linarith only [ha₀]
  have hw : 0 < s - 2 * a := by dsimp [s]; linarith only [ha₁]
  have hA : Tendsto A U (𝓝 a) := hP.scale
  have hn₀ := hP.le_atTop (eventually_gt_atTop 0)
  have hshape : ∀ᶠ n : ℕ in U, (1 / 14 : ℝ) < A n ∧ A n < 9 / 112 :=
    hA.eventually (Ioo_mem_nhds (by linarith only [ha₀]) (by linarith only [ha₁]))
  have hrows : ∀ᶠ n : ℕ in U, 2 * x n ≤ E n ∧ E n < 3 * x n ∧ ⌊s / A n⌋₊ = 2 := by
    filter_upwards [hshape, hn₀] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hscale : A n * n = x n := div_mul_cancel₀ _ hnR.ne'
    have haₙ : 0 < A n := by linarith only [hn.1]
    refine ⟨?_, ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      rw [← hscale]
      dsimp [s]
      nlinarith only [mul_le_mul_of_nonneg_right hn.2.le hnR.le]
    · apply (Nat.floor_lt (by dsimp [s]; positivity)).mpr
      push_cast
      rw [← hscale]
      dsimp [s]
      nlinarith only [mul_lt_mul_of_pos_right hn.1 hnR]
    · rw [Nat.floor_eq_iff (div_nonneg (by dsimp [s]; positivity) haₙ.le)]
      constructor
      · rw [le_div_iff₀ haₙ]
        dsimp [s]
        norm_num
        linarith only [hn.2]
      · rw [div_lt_iff₀ haₙ]
        dsimp [s]
        norm_num
        linarith only [hn.1]
  have hxE : ∀ᶠ n : ℕ in U, x n ≤ E n :=
    hrows.mono fun n hn => by omega
  have hE : Tendsto (fun n : ℕ => (E n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by
      dsimp [s]; positivity)))
  have hprefix : Tendsto (fun n : ℕ => (semigroupPrefixCard (S n) (E n - x n) : ℝ) / n) U
      (𝓝 Y) := by
    refine profileAlongCutoffs (U : Filter ℕ) S P hP.toIsProfile _ _ ((hE.sub hA).congr' ?_)
    filter_upwards [hxE] with n h
    rw [Nat.cast_sub h, sub_div]
  have hmass : Tendsto (fun n => R n 0) U (𝓝 X) ∧ Tendsto (fun n => R n 1) U (𝓝 Y) := by
    have hrow : ∀ᶠ n : ℕ in U, R n 0 = prefixDensity (S n) n s -
        (semigroupPrefixCard (S n) (E n - x n) : ℝ) / n ∧
        R n 1 = (semigroupPrefixCard (S n) (E n - x n) : ℝ) / n := by
      filter_upwards [hrows, hx] with n ⟨hlo, hhi, _⟩ hx0
      have hxS : x n ∈ S n := leastPositive_mem hx0
      have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x n ≤ y := Nat.sInf_le ⟨hy0, hy⟩
      have hdiv : 2 ≤ E n / x n := (Nat.le_div_iff_mul_le hx0).mpr hlo
      constructor
      · have hcard := card_rowResidues_add (T := E n) hxS hx0
        rw [ite_eq_right (by omega), Nat.add_zero] at hcard
        have hcardR : ((rowResidues (S n) (x n) (E n)).card : ℝ) +
            semigroupPrefixCard (S n) (E n - x n) = semigroupPrefixCard (S n) (E n) := by
          exact_mod_cast hcard
        dsimp only [R, bandRowMass, prefixDensity]
        rw [ite_eq_left (by omega), Nat.zero_mul, Nat.sub_zero, ← sub_div]
        congr 1
        linarith only [hcardR]
      · dsimp only [R, bandRowMass]
        rw [ite_eq_left (by omega), Nat.one_mul,
          rowResidues_card_eq_prefix_of_lt_twice (x := x n) (Y := E n - x n)
            hx0 hxS hmin (by omega) (by omega)]
    exact ⟨((hP.tendsto s).sub hprefix).congr' (hrow.mono fun _ h => h.1.symm),
      hprefix.congr' (hrow.mono fun _ h => h.2.symm)⟩
  have hcorrected (D : ℕ) :
      Tendsto (fun n => C D n 0) U (𝓝 (max 0 (X - a / D))) ∧
      Tendsto (fun n => C D n 1) U (𝓝 (max 0 (Y - a / D))) := by
    have herr := (tendsto_const_div_atTop_nhds_zero_nat (D : ℝ)).mono_left hP.le_atTop
    refine ⟨(tendsto_const_nhds.max (hmass.1.sub (hA.div_const D))).congr' ?_, ?_⟩
    · filter_upwards [hrows] with n hn
      simp [C, correctedBandRowMass, R, A, hjoin, hn.2.2]
    · have h : Tendsto (fun n => max 0 (R n 1 - (A n / D + (D : ℝ) / n))) U
          (𝓝 (max 0 (Y - (a / D + 0)))) :=
        tendsto_const_nhds.max (hmass.2.sub ((hA.div_const D).add herr))
      have heq : (fun n => max 0 (R n 1 - (A n / D + (D : ℝ) / n))) =ᶠ[U]
          fun n => C D n 1 := by
        filter_upwards [hrows] with n hn
        simp [C, correctedBandRowMass, R, A, hjoin, hn.2.2]
      simpa only [add_zero] using h.congr' heq
  let score (b L R : ℝ) :=
    min (5 * (L / b) + 3 * (R / (s - 2 * b)) - 19 / 16)
      (min (10 * (L / b) + 3 * (R / (s - 2 * b)) - 7 / 4) (5 * L + 3 * R - b))
  have hscore {l : Filter ℕ} {b L R : ℕ → ℝ} {L' R' : ℝ}
      (hb : Tendsto b l (𝓝 a)) (hL : Tendsto L l (𝓝 L')) (hR : Tendsto R l (𝓝 R')) :
      Tendsto (fun j => score (b j) (L j) (R j)) l (𝓝 (score a L' R')) := by
    have hw' : Tendsto (fun j => s - 2 * b j) l (𝓝 (s - 2 * a)) :=
      tendsto_const_nhds.sub (hb.const_mul 2)
    have hL' := hL.div hb ha.ne'
    have hR' := hR.div hw' hw.ne'
    exact (((hL'.const_mul 5).add (hR'.const_mul 3)).sub_const (19 / 16)).min
      ((((hL'.const_mul 10).add (hR'.const_mul 3)).sub_const (7 / 4)).min
        (((hL.const_mul 5).add (hR.const_mul 3)).sub hb))
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 32, 0 < d → d ∣ x n → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (x n) d (E n) r).card ≤ x n / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  have hfinite (D : ℕ) (hD : 1 ≤ D) : ∀ᶠ n : ℕ in U, score (A n) (C D n 0) (C D n 1) ≤ 0 := by
    filter_upwards [hn₀, hn, hx, hP.omits, htop D, hfibs, hshape, hrows]
      with n hn0 hdiv hx0 hmiss ⟨d, hdD, hd, hdx, hsupp, hword⟩ hfibn hAₙ ⟨_, _, hM⟩
    have hxS : x n ∈ S n := leastPositive_mem hx0
    have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x n ≤ y := Nat.sInf_le ⟨hy0, hy⟩
    have hsparse := sparsePhases_of_fibers (n := n) (E := E n) (J := 32) hx0 hxS
      (fun d hd hdJ => hfibn d (Finset.mem_range.mpr hdJ) hd)
    have hsparse' : SparsePhases (S n) n (x n) ⌊bandJoin 6 * n⌋₊ 32 := by
      rwa [hjoin]
    have hsupp' : Support d 6 (rowResidues (S n) d ⌊bandJoin 6 * n⌋₊) := by
      rwa [hjoin]
    have hword' : ¬ WordSum (rowResidues (S n) d ⌊bandJoin 6 * n⌋₊) 6 (n : ZMod d) := by
      rwa [hjoin]
    have hmodel := (band6_scalarModels false hn0 hx0 hxS hmin hmiss hD hdiv hsparse'
      hd hdx hsupp' hword' hdD).2
    have hM' : ⌊bandJoin 6 / A n⌋₊ = 2 := by rwa [hjoin]
    have hpos : 0 < A n := by linarith only [hAₙ.1]
    have hwidth : 0 < bandJoin 6 - ⌊bandJoin 6 / A n⌋₊ * A n := by
      rw [hM', hjoin]
      norm_num [s]
      linarith only [hAₙ.2]
    have hslot : 0 < ⌊bandJoin 6 / A n⌋₊ - 1 := by rw [hM']; norm_num
    have hbudget : (5 : ℝ) * (bandJoin 6 - (0 : ℕ) * A n) +
        3 * (bandJoin 6 - (⌊bandJoin 6 / A n⌋₊ - 1 : ℕ) * A n) < 1 + A n := by
      rw [hM', hjoin]
      norm_num [s]
      linarith only [hAₙ.1]
    have hb := hmodel.word_le (i := 0) (r := 5) (u := 3) hpos hwidth hslot
      (by norm_num) (by norm_num) hbudget
      (fun q j j' hq _ hq' hj hj' hrank =>
        earlyDonor_rank_costs hq hq' hj hj' (by simpa using hrank))
    simp only [hjoin] at hb
    let M := ⌊s / A n⌋₊
    let W := s - M * A n
    change 5 * (C D n 0 / A n) + 3 * (C D n (M - 1) / W) ≤ 19 / 16 ∨
      2 * 5 * (C D n 0 / A n) + 3 * (C D n (M - 1) / W) ≤ 7 / 4 ∨
      5 * C D n 0 + 3 * C D n (M - 1) ≤ A n at hb
    dsimp only [M, W] at hb
    rw [hM] at hb
    change min (5 * (C D n 0 / A n) + 3 * (C D n 1 / (s - 2 * A n)) - 19 / 16)
      (min (10 * (C D n 0 / A n) + 3 * (C D n 1 / (s - 2 * A n)) - 7 / 4)
        (5 * C D n 0 + 3 * C D n 1 - A n)) ≤ 0
    simp only [min_le_iff, sub_nonpos]
    simpa only [Nat.reduceSub, Nat.cast_ofNat, show (2 : ℝ) * 5 = 10 by norm_num] using hb
  have hbounded (D : ℕ) (hD : 1 ≤ D) :
      score a (max 0 (X - a / D)) (max 0 (Y - a / D)) ≤ 0 :=
    le_of_tendsto (hscore hA (hcorrected D).1 (hcorrected D).2) (hfinite D hD)
  have hX : 0 ≤ X := sub_nonneg.mpr (profile_monotone hP.toIsProfile (by linarith))
  have hY : 0 ≤ Y := profile_nonneg hP.toIsProfile _
  have hremove (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun D : ℕ => max 0 (z - a / D)) atTop (𝓝 z) := by
    simpa only [sub_zero, max_eq_right hz] using
      (tendsto_const_nhds.max (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat a)) :
        Tendsto (fun D : ℕ => max 0 (z - a / D)) atTop (𝓝 (max 0 (z - 0))))
  have hlim : score a X Y ≤ 0 := le_of_tendsto
    (hscore tendsto_const_nhds (hremove X hX) (hremove Y hY))
    ((eventually_ge_atTop 1).mono fun D hD => hbounded D hD)
  simpa only [score, min_le_iff, sub_nonpos, mul_div_assoc] using hlim

end Erdos361
