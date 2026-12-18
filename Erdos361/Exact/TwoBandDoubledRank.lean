module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Anchors.A15.DoubledComposite
import all Erdos361.UpperBound.Anchors.A15.DoubledLargePhysical
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The doubled rank bounds at the two-sevenths plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared A15 T6

/-- Orders 25 and 27 use mixed words. All other rank cases use
complementary pairs and repeated ranks. -/
private theorem two_band_doubled_width {e : ℕ} (he : 9 ≤ e) (h420 : ¬ e ∣ 420)
    (hex : e ∉ ([9, 11, 13, 17, 19] : List ℕ)) : DoubledMixedRankWidthCap e := by
  by_cases h25 : e = 25
  · subst e
    exact doubled_twentyfive_rank_width_cap
  by_cases h27 : e = 27
  · subst e
    exact doubled_twentyseven_rank_width_cap
  intro hodd m first hm hmin hword
  have hpair := fun j (hj : j ∈ Finset.Icc 1 m) k (hk : k ∈ Finset.Icc 1 m) =>
    hword.paired hodd hj hk
  rcases lt_or_ge e 159 with hsmall | hlarge
  · have hspecial : e ∉ doubledExceptionalOrders := by
      simpa [doubledExceptionalOrders, h25, h27] using hex
    have hord := mem_ordinaryDoubledOrders he hsmall hodd h420 hspecial
    exact ordinary_doubled_rank_width_cap hord hodd m first hm hmin hpair
      (fun _ hj _ hh => hword.repeated hj hh)
  refine large_doubled_width_cap hlarge hodd hm hmin hpair fun j hj p q h hrow hrank => ?_
  have hh : 0 < h := by
    simp only [largeDoubledThresholds, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  exact hword.repeated hj hh fun d _ hd hd420 =>
    large_doubled_repeated_rank hlarge (Odd.of_dvd_nat hodd hd) hd420 hrow hrank

/-- The rank cap allows the full width 921/3080 - 27/1000 at label
zero. A strict saving there makes the physical comparison strict. -/
private theorem two_band_doubled_rank_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e 1 E) (hP : StandingProfile U S P a)
    (hwidth : DoubledMixedRankWidthCap e) (hE : E ⊆ Finset.Ioo 0 e) (ha : 27 / 1000 ≤ a)
    (hz : D.mass 0 < 921 / 3080 - 27 / 1000)
    (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (921 / 3080) < 3 / 56 := by
  classical
  have hodd : Odd e := ⟨T.card, by omega⟩
  have hm := support_card_of_doubled_tail D hP hE hH hbudget T b hT htail hb
  have hunit : IsUnit ((1 : ℕ) : ZMod e) := by simp
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by simpa using hb
  have htail' (r : ZMod e) (hr : r ∈ T) : ProfileTail U S ((1 : ℕ) : ZMod e) r H := by
    simpa only [Nat.cast_one] using htail r hr
  have hadm {d : ℕ} (hd : d ∣ e) (hb₀ : (b.cast : ZMod d) ≠ 0) : ¬ d ∣ 420 := by
    intro hd420
    obtain ⟨n, hn, hbₙ⟩ := (hclass.and hb).exists
    apply hb₀
    rw [← hbₙ, ZMod.cast_natCast hd n]
    exact (ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn)
  obtain ⟨label, hlabel, hinj, hsurj, hmono⟩ := ranked_labels E D.height
  let first (j : ℕ) := D.height (label j)
  let A (j : ℕ) := insert 0 ((Finset.Icc 1 j).image label)
  have hzero : 0 ∉ E := by
    intro hz
    exact (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE hz)).1
  have hA₀ (j : ℕ) : 0 ∈ A j := Finset.mem_insert_self _ _
  have hbound {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j ≤ E.card := (Finset.mem_Icc.mp hj).2
  have hAsub {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : (Finset.Icc 1 j).image label ⊆ E := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hib := Finset.mem_Icc.mp hi
    exact hlabel i (Finset.mem_Icc.mpr ⟨hib.1, hib.2.trans (hbound hj)⟩)
  have hA {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j + 1 ≤ (A j).card := by
    have hjinj : Set.InjOn label (↑(Finset.Icc 1 j) : Set ℕ) := by
      apply hinj.mono
      intro i hi
      have hh := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨hh.1, hh.2.trans (hbound hj)⟩
    simp only [A, Finset.card_insert_of_notMem (fun h => hzero (hAsub hj h)),
      Finset.card_image_of_injOn hjinj, Nat.card_Icc, Nat.add_sub_cancel, le_refl]
  have hAE {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : A j ⊆ insert 0 E :=
    Finset.insert_subset_insert _ (hAsub hj)
  have hcost {j r : ℕ} (hj : j ∈ Finset.Icc 1 E.card) (hr : r ∈ A j) :
      (if r = 0 then 0 else D.height r) ≤ first j := by
    split_ifs with hz
    · exact (D.height_mem (label j) (hlabel j hj)).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hr).resolve_left hz)
      have hib := Finset.mem_Icc.mp hi
      exact hmono (Finset.mem_Icc.mpr ⟨hib.1, hib.2.trans (hbound hj)⟩) hj hib.2
  have hmin (j : ℕ) (hj : j ∈ Finset.Icc 1 E.card) : (27 / 1000 : ℝ) ≤ first j :=
    ha.trans (first_height_ge_minimum D hP (hlabel j hj))
  have hword : DoubledMixedRankCosts e E.card first := by
    intro k ranks hranks hrank
    exact hbudget.trans (contracted_rank_word_cost D hP hunit hH hE T b hT₀ hT hc htail' hb'
      (fun i => A (ranks i)) ranks (fun i => first (ranks i)) (fun i => hA₀ (ranks i))
      (fun i => hA (hranks i)) (fun i => hAE (hranks i)) (fun i _ => hcost (hranks i))
      (fun d hd₁ hd hb₀ => hrank d hd₁ hd (hadm hd hb₀)))
  have hcap := hwidth hodd E.card first hm hmin hword
  have hsum : ∑ j ∈ Finset.Icc 1 E.card, ((921 / 3080 : ℝ) - first j) =
      ∑ r ∈ E, ((921 / 3080 : ℝ) - D.height r) :=
    Finset.sum_nbij label hlabel hinj hsurj (fun _ _ => rfl)
  rw [hsum] at hcap
  have hmass : (e : ℝ) * P (921 / 3080) < (921 / 3080 - 27 / 1000 : ℝ) +
      ∑ r ∈ E, ((921 / 3080 : ℝ) - D.height r) := by
    rw [D.total, Finset.sum_insert hzero]
    exact add_lt_add_of_lt_of_le hz (Finset.sum_le_sum D.packing)
  have hp := hmass.trans_le hcap
  exact lt_of_mul_lt_mul_left hp (Nat.cast_nonneg _)

/-- Every contracted order outside the five exceptional supports
falls strictly below the plateau when label zero loses width. -/
theorem two_band_doubled_rank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d : ℕ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n)
    (ha : 27 / 1000 < a) (L : Finset (ZMod d)) (b : ZMod d) (hd : 9 ≤ d) (hd420 : ¬ d ∣ 420)
    (hex : d ∉ ([9, 11, 13, 17, 19] : List ℕ)) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = d)
    (hc : ContractedTailRanks L b) (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) :
    P (921 / 3080) < 3 / 56 := by
  by_cases ha' : a ≤ (921 / 3080 : ℝ)
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num
  have hd₀ : 0 < d := by omega
  have : NeZero d := ⟨hd₀.ne'⟩
  have h1 : IsUnit ((1 : ℕ) : ZMod d) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) hd₀ h1
  exact two_band_doubled_rank_mass (H := 1 / 2 - a) D hP (two_band_doubled_width hd hd420 hex)
    hE ha.le (D.zero_mass.trans_lt (sub_lt_sub_left (lt_min ha (by norm_num)) _))
    (by linarith only [ha']) (by linarith only [ha])
    L b hL₀ hL hc htail hclass hb

end Erdos361.Reciprocal
