module

public import Erdos361.Exact.OuterLowTopsStrictPairs
public import Erdos361.Exact.OuterLowData
public import Erdos361.Certificates.LowBandsDense.Band6
public import Erdos361.Certificates.LowBandsDense.Band7
public import Erdos361.Certificates.LowBandsDense.Band8
public import Erdos361.Certificates.LowBandsDense.Band9
import Erdos361.Exact.OuterLowScale
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict packing bounds for the four low bands -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- The certified budgets away from the two orders with tight pairs. -/
structure OuterLowStrictCaps : Prop where
  top6 : ∀ {d b : ℕ} [NeZero d], 32 ≤ d → (d, b) ∈ band6TopPairs →
    TopCap d b 6 (9 / 56) (1000000 / 56000001)
  top7 : ∀ {d b : ℕ} [NeZero d], 32 ≤ d → (d, b) ∈ band7TopPairs →
    TopCap d b 7 (5 / 36) (1000000 / 72000001)
  top8 : ∀ {d b : ℕ} [NeZero d], 30 ≤ d → (d, b) ∈ band8TopPairs → d ≠ 33 →
    TopCap d b 8 (11 / 90) (1000000 / 90000001)
  top9 : ∀ {d b : ℕ} [NeZero d], 30 ≤ d → (d, b) ∈ band9TopPairs →
    TopCap d b 9 (6 / 55) (1000000 / 110000001)
  shifted6 : ∀ {d b : ℕ} [NeZero d], 16 ≤ d → (d, b) ∈ band6ShiftedPairs →
    ShiftedCap d b 4 (9 / 56) (1000000 / 56000001)
  shifted7 : ∀ {d b : ℕ} [NeZero d], 16 ≤ d → (d, b) ∈ band7ShiftedPairs →
    ShiftedCap d b 5 (5 / 36) (1000000 / 72000001)
  shifted8 : ∀ {d b : ℕ} [NeZero d], 16 ≤ d → (d, b) ∈ band8ShiftedPairs → d ≠ 22 →
    ShiftedCap d b 6 (11 / 90) (1000000 / 90000001)
  shifted9 : ∀ {d b : ℕ} [NeZero d], 16 ≤ d → (d, b) ∈ band9ShiftedPairs →
    ShiftedCap d b 7 (6 / 55) (1000000 / 110000001)

variable {k d b n : ℕ} [NeZero d]

private theorem strict_top {t u v : ℝ} (h : TopCap d b k t u) (hu : u < v) :
    OuterStrictTop d b k t v := by
  intro A hA hmiss μ hrows _
  exact lt_of_le_of_lt (h A hA hmiss μ hrows)
    (mul_lt_mul_of_pos_left hu (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))))

private theorem strict_shifted {t u v : ℝ} (h : ShiftedCap d b k t u) (hu : u < v) :
    OuterStrictShifted d b k t v := by
  intro A hA r hr hmiss μ hrows hshift _
  exact lt_of_le_of_lt (h A hA r hr hmiss μ hrows hshift)
    (mul_lt_mul_of_pos_left hu (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))))

private theorem strict_target_top (C : OuterLowStrictCaps) (hk : 6 ≤ k) (hk' : k ≤ 9)
    (hl : (if k ≤ 7 then 32 else 30) ≤ d) (hu : d < (if k = 9 then 40 else 44))
    (hn : outerLowMod k ∣ n) (hdn : ¬ d ∣ n)
    (hbd : b ∣ d) (hbl : b < d) (hgb : ∀ g, g ∣ d → g ∣ n → g ∣ b) :
    OuterStrictTop d b k (bandJoin k) (bandBaseline k) := by
  have hdm : ¬ d ∣ outerLowMod k := fun h => hdn (h.trans hn)
  have hg := hgb _ (Nat.gcd_dvd_left d (outerLowMod k)) ((Nat.gcd_dvd_right _ _).trans hn)
  have h30 : 30 ≤ d := by split at hl <;> omega
  rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl | rfl
  · have hp := band6_pairs_iff d (List.mem_range.mpr hu) b (List.mem_range.mpr (hbl.trans hu))
    have h := C.top6 hl (hp.1.mpr ⟨by omega, by omega, by omega, hdm, hbd, hbl, hg⟩)
    norm_num [bandJoin, bandBaseline]
    exact strict_top h (by norm_num)
  · have hp := band7_pairs_iff d (List.mem_range.mpr hu) b (List.mem_range.mpr (hbl.trans hu))
    have h := C.top7 hl (hp.1.mpr ⟨by omega, by omega, by omega, hdm, hbd, hbl, hg⟩)
    norm_num [bandJoin, bandBaseline]
    exact strict_top h (by norm_num)
  · have hp := band8_pairs_iff d (List.mem_range.mpr hu) b (List.mem_range.mpr (hbl.trans hu))
    have hm := hp.1.mpr ⟨by omega, by omega, hdm, hbd, hbl, hg⟩
    norm_num [bandJoin, bandBaseline]
    by_cases he : d = 33
    · subst d
      obtain rfl := (by decide : ∀ b ∈ List.range 33, (33, b) ∈ band8TopPairs → b = 3)
        b (List.mem_range.mpr hbl) hm
      exact outer_low_top_eight_33
    exact strict_top (C.top8 hl hm he) (by norm_num)
  · have hp := band9_pairs_iff d (List.mem_range.mpr hu) b (List.mem_range.mpr (hbl.trans hu))
    have h := C.top9 hl (hp.1.mpr ⟨by omega, by omega, hdm, hbd, hbl, hg⟩)
    norm_num [bandJoin, bandBaseline]
    exact strict_top h (by norm_num)

private theorem strict_target_shifted (C : OuterLowStrictCaps) (hk : 6 ≤ k) (hk' : k ≤ 9)
    (hl : 16 ≤ d) (he : ¬ (k = 9 ∧ d = 17)) (hu : d < (if k ≤ 7 then 32 else 30))
    (hn : outerLowMod k ∣ n) (hdn : ¬ d ∣ n)
    (hbd : b ∣ d) (hbl : b < d) (hgb : ∀ g, g ∣ d → g ∣ n → g ∣ b) :
    OuterStrictShifted d b (k - 2) (bandJoin k) (bandBaseline k) := by
  have hdm : ¬ d ∣ outerLowMod k := fun h => hdn (h.trans hn)
  have hg := hgb _ (Nat.gcd_dvd_left d (outerLowMod k)) ((Nat.gcd_dvd_right _ _).trans hn)
  have hu' : d < 44 := by split at hu <;> omega
  rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl | rfl
  · have hp := band6_pairs_iff d (List.mem_range.mpr hu') b (List.mem_range.mpr (hbl.trans hu'))
    have hm := hp.1.mpr ⟨by omega, by omega, by omega, hdm, hbd, hbl, hg⟩
    norm_num [bandJoin, bandBaseline]
    exact strict_shifted (C.shifted6 hl (hp.2.mpr ⟨hm, hu⟩)) (by norm_num)
  · have hp := band7_pairs_iff d (List.mem_range.mpr hu') b (List.mem_range.mpr (hbl.trans hu'))
    have hm := hp.1.mpr ⟨by omega, by omega, by omega, hdm, hbd, hbl, hg⟩
    norm_num [bandJoin, bandBaseline]
    exact strict_shifted (C.shifted7 hl (hp.2.mpr ⟨hm, hu⟩)) (by norm_num)
  · have hp := band8_pairs_iff d (List.mem_range.mpr hu') b (List.mem_range.mpr (hbl.trans hu'))
    have hm := hp.2.mpr ⟨hp.1.mpr ⟨by omega, by omega, hdm, hbd, hbl, hg⟩, hu⟩
    norm_num [bandJoin, bandBaseline]
    by_cases he : d = 22
    · subst d
      obtain rfl := (by decide : ∀ b ∈ List.range 22, (22, b) ∈ band8ShiftedPairs → b = 2)
        b (List.mem_range.mpr hbl) hm
      exact outer_low_shifted_eight_22
    exact strict_shifted (C.shifted8 hl hm he) (by norm_num)
  · have hu' : d < 40 := by split at hu <;> omega
    have hp := band9_pairs_iff d (List.mem_range.mpr hu') b (List.mem_range.mpr (hbl.trans hu'))
    have hm := hp.1.mpr ⟨by omega, by omega, hdm, hbd, hbl, hg⟩
    norm_num [bandJoin, bandBaseline]
    exact strict_shifted (C.shifted9 hl (hp.2.mpr ⟨hm, hu⟩)) (by norm_num)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- Normalize the target by an automorphism and scale to the join. -/
theorem outer_low_tops_strict_of_caps (C : OuterLowStrictCaps) (D : OuterLowData U S P a t k)
    {d : ℕ} [NeZero d] (hl : (if k ≤ 7 then 32 else 30) ≤ d)
    (hu : d < (if k = 9 then 40 else 44))
    (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, Support d k (rowResidues (S n) d ⌊t * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊t * n⌋₊) k (n : ZMod d))
    {μ z : ZMod d → ℝ} (hL : LabelProfile U S t d μ z)
    (hμ : t ≠ bandJoin k ∨ μ 0 < t) : False := by
  have ht : 0 ≤ t := le_trans (by unfold bandJoin bandBaseline; positivity) D.hl
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊t * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨n, hn, ⟨-, hdn⟩, ⟨hS, hmiss⟩, hAn, hbn⟩ :=
    (D.hdiv.and (hd.and (hrow.and (hA.and hb)))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile D.hP (Nat.pos_of_ne_zero (NeZero.ne d)) ht D.hs
    (hd.mono fun _ h => h.1) hL hA (hb.mono fun _ h => h.trans hbn.symm)
  obtain ⟨ν, hv, hsum, hz, -⟩ := outer_low_scale D hrows (sum_labelMass D.hP.toIsProfile hL)
  obtain ⟨σ, c, hcd, hcl, hgc, hσ⟩ := exists_divisor_target hdn
  have h := strict_target_top C D.hk D.hk' hl hu hn hdn hcd hcl hgc _ (hS.image σ)
    (by rwa [← hσ, wordSum_image_iff]) _ (hσ ▸ hv.image σ) (by simpa using hz hμ)
  rw [show ∑ r, ν (σ.symm r) = ∑ r, ν r from Equiv.sum_comp σ.symm.toEquiv ν] at h
  exact h.not_ge hsum

/-- The shifted word bound and the half-full fiber are taken at the
original cutoff. The scaled rows then satisfy the strict join bound. -/
theorem outer_low_tops_strict_shifted_of_caps (C : OuterLowStrictCaps)
    (D : OuterLowData U S P a t k) {d : ℕ} [NeZero d]
    (hl : 16 ≤ d) (he : ¬ (k = 9 ∧ d = 17)) (hu : d < (if k ≤ 7 then 32 else 30))
    (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    {r : ZMod d} (hfib : ∀ᶠ n in U, leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card)
    (hrow : ∀ᶠ n : ℕ in U, Support d (k - 2) (rowResidues (S n) d ⌊t * n⌋₊))
    {μ z : ZMod d → ℝ} (hL : LabelProfile U S t d μ z)
    (hμ : t ≠ bandJoin k ∨ μ 0 < t) : False := by
  have ht : 0 ≤ t := le_trans (by unfold bandJoin bandBaseline; positivity) D.hl
  have hd0 : 0 < d := by omega
  have hk : 2 ≤ k := by have := D.hk; omega
  have hkt : ((↑(k - 2) : ℝ) + 2) * t ≤ 1 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat, sub_add_cancel]
    exact ((lt_div_iff₀' (Nat.cast_pos.mpr (show 0 < k by omega))).mp D.hu).le
  have hf := D.hx.and ((hd.mono fun _ h => h.1).and hfib)
  have hmiss := eventually_not_wordSum_of_halfFull D.hP ht hd0 hkt hf
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊t * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨n, hn, ⟨-, hdn⟩, hS, hmiss, hfib, hAn, hbn⟩ :=
    (D.hdiv.and (hd.and (hrow.and (hmiss.and (hfib.and (hA.and hb)))))).exists
  rw [hAn] at hS hmiss
  have hr : r ∈ A := by
    rw [← hAn]
    apply mem_rowResidues_of_windowFiber (x := leastPositive (S n))
    have := (Nat.zero_le _).trans_lt hfib
    omega
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod d) = (n : ZMod d) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := packingRows_of_profile D.hP hd0 ht D.hs (hd.mono fun _ h => h.1) hL hA hb'
  have hshift := shiftedRows_of_labelTail D.hP hd0 ht hL hA hb' (by positivity)
    (halfFull_labelTail hd0 ht hf)
  obtain ⟨ν, hv, hsum, hz, hs⟩ := outer_low_scale D hrows (sum_labelMass D.hP.toIsProfile hL)
  obtain ⟨σ, c, hcd, hcl, hgc, hσ⟩ := exists_divisor_target hdn
  have h := strict_target_shifted C D.hk D.hk' hl he hu hn hdn hcd hcl hgc _ (hS.image σ)
    (σ r) (Finset.mem_image_of_mem σ hr)
    (by rwa [← hσ, ← map_add, ← map_sub, wordSum_image_iff])
    _ (hσ ▸ hv.image σ) (by simpa only [hσ, map_add] using (hs _ hshift).image σ)
    (by simpa using hz hμ)
  rw [show ∑ r, ν (σ.symm r) = ∑ r, ν r from Equiv.sum_comp σ.symm.toEquiv ν] at h
  exact h.not_ge hsum

end Erdos361.Reciprocal
