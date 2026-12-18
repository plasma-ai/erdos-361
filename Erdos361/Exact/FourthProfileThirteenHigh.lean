module

public import Erdos361.Certificates.Row25High.Physical
public import Erdos361.Certificates.Row25High.Sound
public import Erdos361.UpperBound.Rows.Row25.HighWordRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.Rows.Row25.UpperRatioDirect
import Erdos361.UpperBound.Rows.Row25.UpperRatioTrimmed
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public import Erdos361.Exact.FourthProfileThirteenBoundedData
import Erdos361.Exact.FourthProfileThirteenHighCosts
import Erdos361.Exact.FourthProfileThirteenHighWords
import all Erdos361.UpperBound.Rows.Row25.HighCell

/-! # Exclusion at equality on the middle and high ranges of the order-thirteen bound -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row25
open Certificates.Row25High Certificates.Row25Upper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private structure AttainingHighProfile (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (s a : ℝ) (c : Cell) : Prop where
  data : FourthThirteenData U S P a s
  bounded : FourthThirteenBounded data
  top : windowMass P a s ≤ a / 4
  divides : ∀ᶠ n in U, 4620 ∣ n
  point : c.Contains s a
  lowerPos : (0 : ℝ) < c.zLo
  upperPos : (0 : ℝ) < c.zHi
  scaleLo : 1 / 40 ≤ a
  four_ratio : c.size = 4 → (1 / 5 : ℝ) ≤ c.zLo
  floor : 1 / 30 ≤ (c.goal : ℝ)
  size : c.size = 2 ∨ c.size = 3 ∨ c.size = 4
  windowLo : (c.size : ℝ) * a ≤ s
  windowHi : s ≤ ((c.size : ℝ) + 1) * a

private theorem AttainingHighProfile.pos {c : Cell} (H : AttainingHighProfile U S P s a c) : 0 < a := by
  linarith [H.data.hl, H.scaleLo]

private theorem AttainingHighProfile.at_slot {c : Cell} (H : AttainingHighProfile U S P s a c)
    {i : ℕ} (hi : i < c.size) : a ≤ s - (i : ℝ) * a :=
  high_slot_ge H.point H.pos.le H.windowLo hi

private theorem AttainingHighProfile.nonneg {c : Cell} (H : AttainingHighProfile U S P s a c) (i : ℕ) :
    0 ≤ highMass P s a i := by
  have hy := leastPositive_actualPeriod H.data.hP H.pos
  exact ((windowMassBounds U S P _ a H.data.hP.toIsProfile hy).2.2 _).1

private theorem attaining_sum_prefix {c : Cell} (H : AttainingHighProfile U S P s a c) {i : ℕ}
    (hi : i < c.size) :
    (∑ n ∈ Finset.range c.size, (prefixCoeff i n : ℝ) * highMass P s a n) = P (s - (i : ℝ) * a) := by
  let f (n : ℕ) := (prefixCoeff i n : ℝ) * highMass P s a n
  have hsum : ∑ n ∈ Finset.range c.size, f n =
      ∑ j ∈ Finset.range (c.size - i), highMass P s a (i + j) := by
    calc
      ∑ n ∈ Finset.range c.size, f n = ∑ n ∈ Finset.range (i + (c.size - i)), f n := by
        rw [Nat.add_sub_of_le hi.le]
      _ = _ := by
        rw [Finset.sum_range_add, show (∑ j ∈ Finset.range i, f j) = 0 from ?_, zero_add]
        · apply Finset.sum_congr rfl
          intro j _
          simp [f, prefixCoeff]
        · exact Finset.sum_eq_zero fun j hj => by
            simp [f, prefixCoeff, (Finset.mem_range.mp hj).not_ge]
  change (∑ n ∈ Finset.range c.size, f n) = _
  rw [hsum]
  simp only [highMass]
  rw [high_group_eq_window, windowMass, Nat.cast_sub hi.le]
  have hzero := profileZeroBelowScale U S P a H.data.hP.toIsProfile H.data.hP.scale
    (s - (i : ℝ) * a - ((c.size : ℝ) - i) * a) (by linarith [H.windowHi])
  rw [hzero, sub_zero]

private theorem attaining_row_sound {c : Cell} (H : AttainingHighProfile U S P s a c) {r : Row}
    {donor : DonorScope} {pair : PairScope}
    (hD : highDonorHolds donor U S P s a c) (hW : highPairHolds pair (highMass P s a) a)
    (hcheck : r.physicalOK c donor pair = true) :
    ∑ i ∈ Finset.range c.size, (r.coefficient i : ℝ) * highMass P s a i ≤ (r.cap : ℝ) := by
  cases hr : r.rule with
  | host i =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hi, hcap⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, high_sum_single _ _ _ hi]
      have h : highMass P s a i ≤ min a (s - (i : ℝ) * a - a) := by
        simpa [highMass] using high_block_le_host H.data.hP H.pos.le (H.at_slot hi) 1
      exact h.trans ((high_host_le H.point H.lowerPos H.upperPos i).trans (by exact_mod_cast hcap))
  | top =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rw [rowCoeffs_subst hcheck.2, high_sum_single _ _ _ (by rcases H.size with h | h | h <;> omega)]
      have h := H.top
      have hc := Rat.cast_le (K := ℝ).mpr hcheck.1
      push_cast at hc
      simpa [highMass] using h.trans ((div_le_div_of_nonneg_right
        (high_scale_le H.point H.upperPos.le) (by norm_num)).trans hc)
  | pad i =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hi, hi', hcap⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff]
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [high_sum_single _ _ _ hi', high_sum_single _ _ _ (by omega)]
      have hy := leastPositive_actualPeriod H.data.hP H.pos
      have hii : (i - 1 : ℕ) ≤ i := Nat.sub_le _ _
      have hcut : s - (i : ℝ) * a ≤ s - ((i - 1 : ℕ) : ℝ) * a := by
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hii) H.pos.le) s
      have hm := (windowMassBounds U S P _ a H.data.hP.toIsProfile hy).1 hcut
      have hc : (0 : ℝ) ≤ r.cap := by exact_mod_cast hcap
      unfold highMass
      linarith only [hm, hc]
  | pure i p q h δ =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨-, hpure⟩, hcoeff⟩ := hcheck
      have hpos := hpure
      simp only [pureOK, Bool.and_eq_true, decide_eq_true_eq] at hpos
      rw [rowCoeffs_subst hcoeff, high_sum_single _ _ _ hpos.1.1.1.1.1]
      exact high_pure_row H.data.hP H.divides H.pos H.point H.lowerPos H.upperPos hpure
  | fivefold =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hsize, hcap⟩, hok⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, high_sum_single _ _ _ (by omega : 1 < c.size)]
      have hs : 4 * a ≤ s := by simpa [hsize] using H.windowLo
      have hm := upper_first_le H.data.hP H.divides H.point H.lowerPos H.upperPos H.pos hs hok
      simpa [highMass] using hm.trans (by exact_mod_cast hcap)
  | sevenfold =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hsize, hcap⟩, hok⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, high_sum_single _ _ _ (by omega : 2 < c.size)]
      have hs : 4 * a ≤ s := by simpa [hsize] using H.windowLo
      have hm := upper_second_le H.data.hP H.divides H.point H.lowerPos H.upperPos H.pos hs hok
      simpa [highMass] using hm.trans (by exact_mod_cast hcap)
  | adjacentSixfold =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hsize, hcap⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, high_sum_pair _ (by omega : 1 < c.size) (by omega : 2 < c.size)]
      have hs : 4 * a ≤ s := by simpa [hsize] using H.windowLo
      have hzl : (1 / 5 : ℝ) ≤ c.zLo := H.four_ratio hsize
      have ha₀ : (1 / 24 : ℝ) ≤ a := by
        linarith only [H.data.hl, H.point.2.2.1,
          mul_le_mul_of_nonneg_right hzl (show 0 ≤ s by linarith [H.data.hl])]
      have hm := upperRatio_adjacent_le H.data.hP H.divides ha₀ H.data.hu.le hs
      have hscale := high_scale_le H.point H.upperPos.le
      have hcorner := Cell.le_maxAt (f := ⟨1, -1, -(1 / 6)⟩) H.point H.lowerPos H.upperPos
      push_cast [Affine.val] at hcorner
      have hmiddle : max (a / 3) (s - a - 1 / 6) ≤ (middleCost c .paired : ℝ) := by
        rw [middleCost, Rat.cast_max]
        push_cast
        exact max_le_max (by linarith only [hscale]) (by linarith only [hcorner])
      simpa [highMass] using hm.trans (hmiddle.trans (by exact_mod_cast hcap))
  | trimmedSecond =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hsize, hcap⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, high_sum_pair _ (by omega : 0 < c.size) (by omega : 2 < c.size)]
      have hs : 4 * a ≤ s := by simpa [hsize] using H.windowLo
      have hm := fourth_thirteen_trimmed_mixed H.data H.bounded H.scaleLo hs
      have hscale := high_scale_le H.point H.upperPos.le
      have hcorner := Cell.le_maxAt (f := ⟨5, 67 / 64 - 3, -1⟩) H.point H.lowerPos H.upperPos
      push_cast [Affine.val] at hcorner
      have htrim : 67 * a / 64 + max 0 (5 * s - 1 - 3 * a) ≤ (trimmedSecondCost c : ℝ) := by
        rw [add_max, add_zero, trimmedSecondCost, Rat.cast_max]
        push_cast
        exact max_le_max (by linarith only [hscale]) (by linarith only [hcorner])
      simpa [highMass] using hm.trans (htrim.trans (by exact_mod_cast hcap))
  | mixed word ratios half =>
      cases hm : mixedInput word ratios half with
      | none => simp [Row.physicalOK, hr, hm] at hcheck
      | some w =>
          obtain ⟨j, ratio⟩ := w
          simp only [Row.physicalOK, hr, hm, Bool.and_eq_true] at hcheck
          have hfit := hcheck.1
          simp only [mixed41OK, pairFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
          have hi : 0 < c.size := by rcases H.size with h | h | h <;> omega
          rw [rowCoeffs_subst hcheck.2, high_sum_pair _ hi hfit.1.1.1.1.2.1]
          simpa [highMass] using fourth_thirteen_high_mixed41_row H.data H.bounded
            H.point H.pos H.windowLo H.lowerPos H.upperPos H.scaleLo hcheck.1
  | donor i =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hi, htest⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, attaining_sum_prefix H hi]
      exact high_donor_row H.data.hP H.divides H.point H.pos H.lowerPos H.upperPos (H.at_slot hi) htest
  | donorLow i =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hi, rfl, hcap⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, attaining_sum_prefix H hi]
      have hc := Rat.cast_le (K := ℝ).mpr hcap
      push_cast at hc
      exact hD.trans hc
  | donorType i d k =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hi, rfl⟩, htest⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff, attaining_sum_prefix H hi]
      obtain ⟨w, ρ, hp, D⟩ := hD
      exact high_donor_type_le H.data.hP H.divides H.point H.pos H.lowerPos H.upperPos D hp htest
  | short word =>
      cases pair with
      | bounded j cap =>
          simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          rw [rowCoeffs_subst hcheck.2, high_sum_single _ _ _ hcheck.1.1]
          exact hW.trans (by exact_mod_cast hcheck.1.2)
      | _ => simp [Row.physicalOK, hr] at hcheck
  | growing word half =>
      cases pair with
      | general => simp [Row.physicalOK, hr] at hcheck
      | bounded => simp [Row.physicalOK, hr] at hcheck
      | growing i j h k =>
          cases half
          · simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
            obtain ⟨⟨hi, hj, hcap⟩, hcoeff⟩ := hcheck
            rw [rowCoeffs_subst hcoeff, high_sum_pair _ hi hj]
            exact hW.trans ((high_scale_le H.point H.upperPos.le).trans (by exact_mod_cast hcap))
          · simp [Row.physicalOK, hr] at hcheck
  | donorWord i d k word alloc half =>
      simp only [Row.physicalOK, hr, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨rfl, htest⟩, hcoeff⟩ := hcheck
      rw [rowCoeffs_subst hcoeff]
      simp only [Int.cast_natCast]
      obtain ⟨w, ρ, hp, D⟩ := hD
      simpa [highMass] using high_donor_word_row H.data.hP H.divides H.point H.pos H.size H.windowLo
        H.lowerPos H.upperPos D hp htest

private theorem attaining_branch_sound {c : Cell} (H : AttainingHighProfile U S P s a c)
    {B : Branch} {δ : DonorScope} (hD : highDonorHolds δ U S P s a c)
    (h₀ : branchOK c.size c.goal B = true) (h₁ : B.physicalOK c δ = true)
    (h₂ : fourthHighBranchStrict c B = true) :
    ∑ i ∈ Finset.range c.size, highMass P s a i < (c.goal : ℝ) := by
  cases B with
  | direct rows =>
      simp only [branchOK] at h₀
      simp only [Branch.physicalOK, List.all_eq_true] at h₁
      simp only [fourthHighBranchStrict, decide_eq_true_eq] at h₂
      exact fourth_high_dual_lt h₀ h₂ _ H.nonneg fun r hr =>
        attaining_row_sound (pair := .general) H hD trivial (h₁ r hr)
  | pair word bounded growing =>
      cases hw : pairInput word with
      | none => simp [Branch.physicalOK, hw] at h₁
      | some pair =>
          simp only [branchOK, Bool.and_eq_true] at h₀
          simp only [Branch.physicalOK, hw, Bool.and_eq_true, List.all_eq_true] at h₁
          simp only [fourthHighBranchStrict, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h₂
          have hpair := high_short_or_growing H.data.hP H.divides H.point H.pos H.windowLo
            H.lowerPos H.upperPos h₁.1.1
          rcases hpair with hb | hg
          · exact fourth_high_dual_lt h₀.1.2 h₂.1 _ H.nonneg fun r hr =>
              attaining_row_sound (pair := .bounded pair.j (shortCap bounded)) H hD hb (h₁.1.2 r hr)
          rcases h₂.2 with hcost | ⟨hsize, rfl⟩
          · exact fourth_high_dual_lt h₀.2 hcost _ H.nonneg fun r hr =>
              attaining_row_sound (pair := .growing pair.i pair.j pair.h pair.k) H hD hg.1 (h₁.2 r hr)
          · change some (⟨0, 1, 3, 3⟩ : PairInput) = some pair at hw
            cases Option.some.inj hw
            have h33 := hg.1
            norm_num at h33
            rw [hsize]
            norm_num [Finset.sum_range_succ, highMass]
            linarith only [H.floor, H.data.hu, h33]

/-- All active branches have cost strictly below the cell goal. -/
private theorem attaining_proof_sound {c : Cell} (H : AttainingHighProfile U S P s a c)
    (h : c.checked = true) (hstrict : fourthHighStrict c = true) :
    c.proof = .empty ∨ ∑ i ∈ Finset.range c.size, highMass P s a i < (c.goal : ℝ) := by
  simp only [Cell.checked, Bool.and_eq_true] at h
  obtain ⟨h₀, h₁⟩ := h
  cases hcase : c.proof with
  | empty => exact Or.inl rfl
  | branch B =>
      simp only [Cell.valid, hcase, Bool.and_eq_true] at h₀
      simp only [Cell.physicalOK, hcase] at h₁
      simp only [fourthHighStrict, hcase] at hstrict
      exact Or.inr (attaining_branch_sound (δ := .general) H trivial h₀.2 h₁ hstrict)
  | donor i narrow cases =>
      simp only [Cell.valid, hcase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h₀
      simp only [Cell.physicalOK, hcase, Bool.and_eq_true, List.all_eq_true] at h₁
      simp only [fourthHighStrict, hcase, Bool.and_eq_true, List.all_eq_true] at hstrict
      obtain ⟨⟨⟨hi, hnarrow⟩, ht⟩, hbranches⟩ := h₀.2
      right
      rcases high_donor H.data.hP H.pos (H.at_slot hi) (high_span_le H.point H.lowerPos H.upperPos i)
        with hlow | ⟨w, d, k, ρ, hp, hdk, D⟩
      · exact attaining_branch_sound (δ := .narrow i) H hlow hnarrow h₁.1 hstrict.1
      · have ht' := high_donor_type_mem D.step_pos D.parameter_pos hdk
        rw [← ht] at ht'
        obtain ⟨⟨d', k', B⟩, hB, hdk'⟩ := List.mem_map.mp ht'
        simp only [Prod.mk.injEq] at hdk'
        obtain ⟨hd, hk⟩ := hdk'
        subst d'
        subst k'
        exact attaining_branch_sound (δ := .typed i d k) H ⟨w, ρ, hp, D⟩
          (hbranches (d, k, B) hB) (h₁.2 (d, k, B) hB) (hstrict.2 (d, k, B) hB)

/-- No profile attaining the bound belongs to a strictly checked cell. -/
private theorem attaining_cell (D : FourthThirteenData U S P a s) (hbound : FourthThirteenBounded D)
    (htop : windowMass P a s ≤ a / 4) {c : Cell} (hc : c.Contains s a)
    (hcheck : c.checked = true) (hstrict : fourthHighStrict c = true) : False := by
  have hg := hcheck
  simp only [Cell.checked, Cell.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hLo, -, -, hZ⟩, hR⟩, -⟩, -⟩ := hg
  have hs := D.hl
  have hs₀ : 0 < s := by linarith
  have hZLo₀ : (1 : ℝ) / 5 ≤ c.zLo := by
    rcases hR with ⟨-, hlo, -⟩ | ⟨-, hlo, -⟩ | ⟨-, hlo, -⟩
    · have hloR : (1 : ℝ) / 4 ≤ c.zLo := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hlo
      linarith
    · have hloR : (1 : ℝ) / 3 ≤ c.zLo := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hlo
      linarith
    · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hlo
  have hz₀ : (0 : ℝ) < c.zLo := by linarith
  have hz₁ : (0 : ℝ) < c.zHi := hz₀.trans ((Rat.cast_lt (K := ℝ)).mpr hZ)
  have ha : 1 / 40 ≤ a := by
    linarith only [hs, mul_le_mul_of_nonneg_right hZLo₀ hs₀.le, hc.2.2.1]
  have hK : (c.size : ℝ) * a ≤ s ∧ s ≤ ((c.size : ℝ) + 1) * a := by
    have hband (n : ℕ) (h : c.size = n) (hlo : (1 / (((n : ℝ) + 1))) ≤ c.zLo)
        (hhi : (c.zHi : ℝ) ≤ 1 / n) (hn : 0 < n) :
        (c.size : ℝ) * a ≤ s ∧ s ≤ ((c.size : ℝ) + 1) * a := by
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hu := mul_le_mul_of_nonneg_right hhi hs₀.le
      have hl := mul_le_mul_of_nonneg_right hlo hs₀.le
      rw [one_div_mul_eq_div] at hu hl
      have h₁ := hc.2.2.2.1.trans hu
      have h₂ := hl.trans hc.2.2.1
      rw [h, mul_comm (n : ℝ) a, mul_comm ((n : ℝ) + 1) a]
      exact ⟨(le_div_iff₀ hn').mp h₁, (div_le_iff₀ (by linarith : 0 < (n : ℝ) + 1)).mp h₂⟩
    rcases hR with ⟨hK, hzl, hzh⟩ | ⟨hK, hzl, hzh⟩ | ⟨hK, hzl, hzh⟩
    · refine hband 3 hK ?_ ?_ (by decide)
      · norm_num
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzl
      · norm_num
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzh
    · have hzhR : (c.zHi : ℝ) ≤ 11 / 25 := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzh
      refine hband 2 hK ?_ (by norm_num; linarith only [hzhR]) (by decide)
      norm_num
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzl
    · refine hband 4 hK ?_ ?_ (by decide)
      · norm_num
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzl
      · norm_num
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzh
  have hsize : c.size = 2 ∨ c.size = 3 ∨ c.size = 4 := by
    rcases hR with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> omega
  have hfloor : 1 / 30 ≤ (c.goal : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hLo
    unfold Cell.goal
    push_cast at h ⊢
    linarith only [h]
  have H : AttainingHighProfile U S P s a c :=
    ⟨D, hbound, htop, D.hS.mono fun _ hn => hn.1, hc, hz₀, hz₁,
      ha, fun _ => hZLo₀, hfloor, hsize, hK.1, hK.2⟩
  rcases attaining_proof_sound H hcheck hstrict with hEmpty | hsum
  · have hzero := hcheck
    simp only [Cell.checked, Cell.valid, hEmpty, Bool.and_eq_true, decide_eq_true_eq] at hzero
    have hempty : (1 : ℝ) / 10 ≤ (c.sLo : ℝ) * (c.zLo : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul] using
        (Rat.cast_le (K := ℝ)).mpr hzero.1.2
    nlinarith only [hempty, hc.2.2.1, mul_le_mul_of_nonneg_left hc.1 hz₀.le, D.hu]
  · have hgoal : (c.goal : ℝ) ≤ bound s := by
      unfold Cell.goal bound
      push_cast
      linarith only [hc.1]
    exact (not_lt_of_ge D.hm.ge) (calc
      P s = ∑ i ∈ Finset.range c.size, highMass P s a i :=
        windowTelescoping D.hP s c.size (by linarith only [hK.2])
      _ < (c.goal : ℝ) := hsum
      _ ≤ bound s := hgoal)

private theorem attaining_slabs (D : FourthThirteenData U S P a s) (hbound : FourthThirteenBounded D)
    (htop : windowMass P a s ≤ a / 4)
    (hz : (367 / 1600 ≤ a / s ∧ a / s ≤ 497 / 2000) ∨ (1 / 4 ≤ a / s ∧ a / s ≤ 11 / 25)) :
    False := by
  have hs₀ : 0 < s := by linarith only [D.hl]
  obtain ⟨r, hstrict, hlo, hhi, hzl, hzh⟩ := fourth_high_cover D.hl D.hr hz
  have hc : r.cell.Contains s a :=
    ⟨hlo, hhi, (le_div_iff₀ hs₀).mp hzl, (div_le_iff₀ hs₀).mp hzh, D.hu.le⟩
  exact attaining_cell D hbound htop hc r.checked hstrict

/-- Every four-window donor cell in the middle range gives a strict bound. -/
theorem fourth_thirteen_middle (D : FourthThirteenData U S P a s) (hbound : FourthThirteenBounded D)
    (ha : 367 / 1600 * s ≤ a) (hb : a ≤ 497 / 2000 * s)
    (htop : windowMass P a s ≤ a / 4) : False := by
  have hs₀ : 0 < s := by linarith only [D.hl]
  exact attaining_slabs D hbound htop (.inl ⟨(le_div_iff₀ hs₀).mpr ha, (div_le_iff₀ hs₀).mpr hb⟩)

/-- The two- and three-window covers exclude equality at high scales. -/
theorem fourth_thirteen_high (D : FourthThirteenData U S P a s) (hbound : FourthThirteenBounded D)
    (ha : s / 4 ≤ a) (htop : windowMass P a s ≤ a / 4) : False := by
  have hs₀ : 0 < s := by linarith only [D.hl]
  exact attaining_slabs D hbound htop (.inr ⟨(le_div_iff₀ hs₀).mpr (by linarith only [ha]),
    (div_le_iff₀ hs₀).mpr (by linarith only [D.hl, D.hu])⟩)

end Erdos361.Reciprocal
