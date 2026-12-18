module

public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
public import Erdos361.UpperBound.Outer.Bands.ScalarAssembly
public import Erdos361.Certificates.LowBandsResidual.Main
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.Kneser
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual case of band nine

In the residual case of `band9_join_cases` the top quotient has order at least 40 and no
fiber over a missing order below 30 is more than half full. The scalar rows at the join
then obey the model of the scalar bands with the half condition below 30 and the rank
bound with the even saving, and the two recorded covers bound the prefix by `n/110` up to
an error `n u/D + D + 1`, whenever the normalized minimum is at most `7/110`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

open OpenMathAgents (sumFinset)
open Shared Certificates.LowBandsResidual

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- A budgeted pure word at an even target has a missing quotient whose projected rank
obeys the Kneser bound with the even saving: two more when the arity and the order are both
even, since then the half-word misses the target and avoids both fixed points of the
reflection about it. -/
theorem exists_pureRowRank_even {S : AddSubmonoid ℕ} {n x Y h : ℕ} (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hh : 0 < h) (hbudget : h * Y < n + x) (hev : Even n) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧
      let j := (projectedBandRow S x Y d).card
      1 ≤ j ∧ h * (j - 1) + 2 + evenSaving h d ≤ d := by
  classical
  obtain ⟨d, hdx, hdn, hd, hj, hrank, hap, hnd⟩ :=
    exists_pureRowRank_aperiodic hn hxS hx hh hbudget
  refine ⟨d, hdx, hdn, hd, hj, ?_⟩
  let B := projectedBandRow S x Y d
  change h * (B.card - 1) + 2 + evenSaving h d ≤ d
  change h * (B.card - 1) + 2 ≤ d at hrank
  rw [evenSaving_eq]
  split_ifs with hpar
  · let : NeZero d := ⟨hd.ne'⟩
    obtain ⟨m, rfl⟩ : ∃ m, h = m + m := ⟨h / 2, by omega⟩
    let C := sumFinset (fun _ : Fin m => B)
    have hCC : sumFinset (fun _ : Fin (m + m) => B) = C + C := by
      simp only [C, sumFinset_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        add_nsmul]
    rw [hCC] at hap hnd
    have hm : 1 ≤ m := by omega
    have hB : B.Nonempty := Finset.card_pos.mp hj
    have hK := Shared.sum_card_le_of_aperiodic hm (fun _ : Fin m => B) (fun _ => hB)
      (Shared.Aperiodic.of_add hap)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hK
    have hhalf := (Shared.halfWordZMod d n C hnd).2 (Nat.even_iff.mpr hpar.2) hev
    have hsub : m * (B.card - 1) + m = m * B.card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
    rw [Nat.add_mul]
    change m * B.card ≤ C.card + (m - 1) at hK
    omega
  · omega

/-- Fibers at most half full over every missing order below `J` dividing `x` make the
phases sparse below `J`. -/
theorem sparsePhases_of_fibers {S : AddSubmonoid ℕ} {n x E J : ℕ} (hx : 0 < x) (hxS : x ∈ S)
    (hfib : ∀ d, 0 < d → d < J → d ∣ x → ¬ d ∣ n → ∀ r : ZMod d,
      2 * (windowFiber S x d E r).card ≤ x / d) :
    SparsePhases S n x E J := by
  classical
  intro H hnH hJ g
  let : NeZero x := ⟨hx.ne'⟩
  set d := H.index
  have hcard : Nat.card H * d = x := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.mul_zero] at hcard
      omega
    · exact h0
  have hdx : d ∣ x := Dvd.intro_left _ hcard
  have hdn : ¬ d ∣ n := not_index_dvd_of_natCast_notMem hnH
  let : NeZero d := ⟨hd.ne'⟩
  have hmem (u : ZMod x) : u - g ∈ H ↔ (ZMod.cast u : ZMod d) = ZMod.cast g := by
    have h := intCast_mem_iff_index_dvd H ((u.val : ℤ) - g.val)
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at h
    rw [h, ZMod.cast_eq_val, ZMod.cast_eq_val, ← Int.cast_natCast (R := ZMod d) u.val,
      ← Int.cast_natCast (R := ZMod d) g.val, ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor <;> intro h' <;> simpa [dvd_sub_comm] using h'
  have hfilter : (rowResidues S x E).filter (fun u => u - g ∈ H) =
      (rowResidues S x E).filter (fun u => (ZMod.cast u : ZMod d) = ZMod.cast g) :=
    Finset.filter_congr fun u _ => hmem u
  rw [hfilter, ← card_windowFiber_eq_card_rowResidues_filter hxS hx hdx]
  rw [← Nat.div_eq_of_eq_mul_left hd hcard.symm]
  exact hfib d hd hJ hdx hdn _

/-- The join of band nine. -/
theorem bandJoin_nine : bandJoin 9 = 6 / 55 := by
  unfold bandJoin bandBaseline
  norm_num

/-- The baseline of band nine. -/
theorem bandBaseline_nine : bandBaseline 9 = 1 / 110 := by
  unfold bandBaseline
  norm_num

/-- **Residual prefix bound.** With the target divisible by `27720`, a top order `d ≥ 40`
outside the target with the Kneser size bound at arity 9, sparse phases below 30 and a
normalized minimum at most `7/110`, the prefix at the join holds at most
`n/110 + n u/D + D + 1` members. -/
theorem semigroupPrefixCard_le_band9Residual {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S)
    (hD : 1 ≤ D) (hdiv : 27720 ∣ n) (hsparse : SparsePhases S n x ⌊bandJoin 9 * n⌋₊ 30)
    (hA : (x : ℝ) / n ≤ 7 / 110) (hd : 40 ≤ d) (hdx : d ∣ x) (hdn : ¬ d ∣ n)
    (htop : 9 * ((projectedBandRow S x ⌊bandJoin 9 * n⌋₊ d).card - 1) + 2 ≤ d) :
    (semigroupPrefixCard S ⌊bandJoin 9 * n⌋₊ : ℝ) ≤
      n * bandBaseline 9 + n * (bandJoin 9 / D) + D + 1 := by
  let E := ⌊bandJoin 9 * n⌋₊
  have hmiss' (q : ℕ) (hq : ¬ q ∣ n) : ¬ q ∣ 27720 := fun h => hq (h.trans hdiv)
  have hev : Even n := (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv))
  have hcaps := residual_caps_nonneg
  have hsmall (h q j : ℕ) (hh : 9 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq30 : q < 30)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualSmall h :=
    (residual_ranks hh hq (hmiss' q hqn) hj hr).1 hq30
  have hlarge (h q j : ℕ) (hh : 9 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq30 : 30 ≤ q)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualLarge h :=
    (residual_ranks hh hq (hmiss' q hqn) hj hr).2 hq30
  have hsupply (Y h : ℕ) (hh : 9 ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hP (h : ℕ) : 0 ≤ residualSmall h := (hcaps h).1
  have hL (h : ℕ) : 0 ≤ residualLarge h ∧ 1 / (h : ℝ) ≤ residualLarge h := (hcaps h).2
  have hE : E ≤ ⌊bandJoin 9 * n⌋₊ := le_rfl
  have hj : 1 ≤ (projectedBandRow S x E d).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x E)⟩
  have finish {cap strip : ℝ} (hcover : ScalarCover 9 (7 / 110) residualSmall residualLarge cap strip)
      (hmodel : ScalarRowModel 9 ((x : ℝ) / n) residualSmall residualLarge cap strip
        (correctedBandRowMass S 9 n x E D)) :
      (semigroupPrefixCard S E : ℝ) ≤ n * bandBaseline 9 + n * (bandJoin 9 / D) + D + 1 := by
    have h := semigroupPrefixCard_le_of_scalarModel (s := bandJoin 9) hn hx hxS hmin hA hcover
      (by rwa [min_self])
    have hbase : bandBase 9 (bandJoin 9) = bandBaseline 9 := by
      rw [bandJoin_nine, bandBaseline_nine]
      unfold bandBase
      norm_num
    rwa [hbase] at h
  rcases le_or_gt D d with hdD | hdD
  · obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (by norm_num) hn hx hxS hmin hD hdx hdD
      le_rfl hE hj htop
    exact finish residual_cover_diverging (scalarRowModel_of_physicalRanks evenSaving
      (by norm_num) hn hx hxS hmin hD hE le_rfl hsparse hsupply hP hL hsmall hlarge
      (by positivity) (by norm_num) hcap hstrip)
  · have hfixed : ((projectedBandRow S x E d).card : ℝ) / d ≤ 6 / 47 :=
      residual_top hd (hmiss' d hdn) hj htop
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := 9) hn hx hxS hmin (by omega) hdx
      hdD.le le_rfl hE hfixed
    exact finish residual_cover_fixedTop (scalarRowModel_of_physicalRanks evenSaving
      (by norm_num) hn hx hxS hmin hD hE le_rfl hsparse hsupply hP hL hsmall hlarge
      (by norm_num) (by norm_num)
      (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity))) hstrip)

end Erdos361
