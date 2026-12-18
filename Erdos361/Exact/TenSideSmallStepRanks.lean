module

public import Erdos361.UpperBound.Rows.Row3.StepLarge
import all Erdos361.UpperBound.Rows.Row3.StepRanks
import Erdos361.UpperBound.Rows.Row26.GateRanks
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict rank bounds for the doubled pair at 67/220 -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row3

open Shared T6 A15

/-- Scale the first heights down to the certified budget, stopping at
the minimum. Equality would put every height at the minimum, including
the last rank whose sevenfold repetition forces a larger height. -/
private theorem step_rank_width_lt {e m : ℕ} {first : ℕ → ℝ} {H : ℝ}
    (hwidth : StepRankCap e) (hodd : Odd e) (hm : m ≤ (e - 1) / 2)
    (hmin : ∀ j ∈ Finset.Icc 1 m, (11 / 500 : ℝ) ≤ first j)
    (hmax : ∀ j ∈ Finset.Icc 1 m, first j ≤ 67 / 220)
    (hmono : MonotoneOn first (↑(Finset.Icc 1 m) : Set ℕ))
    (hbudget : (261 / 500 : ℝ) < 1 - H) (hword : Row26.RankCostsAt 60060 (1 - H) e m first) :
    (67 / 220 - 11 / 500 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (67 / 220 - first j) <
      (e : ℝ) * (3 / 55) := by
  let t := (261 / 500 : ℝ) / (1 - H)
  have hH : 0 < 1 - H := by linarith only [hbudget]
  have ht : 0 < t := div_pos (by norm_num) hH
  have ht' : t < 1 := (div_lt_one hH).mpr hbudget
  let g (j : ℕ) := max (11 / 500) (t * first j)
  have hlt (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : t * first j < first j :=
    mul_lt_of_lt_one_left (by linarith only [hmin j hj]) ht'
  have hg (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : g j ≤ first j :=
    max_le (hmin j hj) (hlt j hj).le
  have hcost : StepRankCosts e m g := by
    intro k ranks hranks hrank
    calc
      (261 / 500 : ℝ) = t * (1 - H) := (div_mul_cancel₀ _ hH.ne').symm
      _ ≤ t * ∑ i, first (ranks i) :=
        mul_le_mul_of_nonneg_left (hword ranks hranks hrank) ht.le
      _ ≤ ∑ i, g (ranks i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => le_max_right _ _
  have hcap := hwidth hodd m g hm (fun _ _ => le_max_left _ _)
    (fun j hj => (hg j hj).trans (hmax j hj))
    (fun _ hi _ hj hij => max_le_max le_rfl (mul_le_mul_of_nonneg_left (hmono hi hj hij) ht.le))
    hcost
  by_contra! hbad
  have heq (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : first j = 11 / 500 := by
    refine le_antisymm ?_ (hmin j hj)
    by_contra! h
    have hstrict : g j < first j := max_lt h (hlt j hj)
    have hsum := Finset.sum_lt_sum (s := Finset.Icc 1 m)
      (fun i hi => sub_le_sub_left (hg i hi) (67 / 220))
      ⟨j, hj, sub_lt_sub_left hstrict _⟩
    linarith only [hsum, hcap, hbad]
  have hbase (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : g j = 11 / 500 :=
    le_antisymm ((hg j hj).trans_eq (heq j hj)) (le_max_left _ _)
  have hsum {f : ℕ → ℝ} (hf : ∀ j ∈ Finset.Icc 1 m, f j = 11 / 500) :
      ∑ j ∈ Finset.Icc 1 m, (67 / 220 - f j) = m * (67 / 220 - 11 / 500 : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => 67 / 220 - x) (hf j hj)),
      Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hsum hbase] at hcap
  rw [hsum heq] at hbad
  have hcount : 50 * e = 259 * (m + 1) := by
    exact_mod_cast (show 50 * (e : ℝ) = 259 * ((m : ℝ) + 1) by linarith only [hcap, hbad])
  have hdvd : 259 ∣ e :=
    (by decide : Nat.Coprime 259 50).dvd_of_dvd_mul_left ⟨m + 1, hcount⟩
  have he : 251 ≤ e := (by decide : 251 ≤ 259).trans (Nat.le_of_dvd (by omega) hdvd)
  have hj : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hrep := hcost.repeated hj (by decide : 0 < 7) fun d _ hd hdq =>
    step_large_repeated_rank he (Odd.of_dvd_nat hodd hd) hdq
      (by decide : (1, 9, 7) ∈ stepLargeRows) (by omega : 1 * e / 9 < m)
  rw [hbase m hj] at hrep
  norm_num at hrep

/-- With tails below 239/500, retain the full word cost before applying
the rank comparison. -/
theorem profile_lt_of_step_rank_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (67 / 220) e 1 E) (hP : StandingProfile U S P a)
    (hwidth : StepRankCap e) (hE : E ⊆ Finset.Ioo 0 e) (ha : 11 / 500 ≤ a)
    (ha' : a ≤ 67 / 220) (hH : 0 ≤ H) (hbudget : (261 / 500 : ℝ) < 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (h60060 : ∀ᶠ n : ℕ in U, 60060 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (67 / 220) < 3 / 55 := by
  classical
  have hodd : Odd e := ⟨T.card, by omega⟩
  have hm := support_card D hP hE hH hbudget.le T b hT htail hb
  have hunit : IsUnit ((1 : ℕ) : ZMod e) := by simp
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by simpa using hb
  have htail' (r : ZMod e) (hr : r ∈ T) : ProfileTail U S ((1 : ℕ) : ZMod e) r H := by
    simpa only [Nat.cast_one] using htail r hr
  have hadm {d : ℕ} (hd : d ∣ e) (hb₀ : (b.cast : ZMod d) ≠ 0) : ¬ d ∣ 60060 := by
    intro hdq
    obtain ⟨n, hn, hbₙ⟩ := (h60060.and hb).exists
    apply hb₀
    rw [← hbₙ, ZMod.cast_natCast hd n]
    exact (ZMod.natCast_eq_zero_iff n d).mpr (hdq.trans hn)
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
  have hmin (j : ℕ) (hj : j ∈ Finset.Icc 1 E.card) : (11 / 500 : ℝ) ≤ first j :=
    ha.trans (first_height_ge_minimum D hP (hlabel j hj))
  have hword : Row26.RankCostsAt 60060 (1 - H) e E.card first := by
    intro k ranks hranks hrank
    exact contracted_rank_word_cost D hP hunit hH hE T b hT₀ hT hc htail' hb'
      (fun i => A (ranks i)) ranks (fun i => first (ranks i)) (fun i => hA₀ (ranks i))
      (fun i => hA (hranks i)) (fun i => hAE (hranks i)) (fun i _ => hcost (hranks i))
      (fun d hd₁ hd hb₀ => hrank d hd₁ hd (hadm hd hb₀))
  have hmax (j : ℕ) (hj : j ∈ Finset.Icc 1 E.card) : first j ≤ 67 / 220 :=
    (D.height_mem (label j) (hlabel j hj)).2
  have hcap := step_rank_width_lt hwidth hodd hm hmin hmax hmono hbudget hword
  have hsum : ∑ j ∈ Finset.Icc 1 E.card, ((67 / 220 : ℝ) - first j) =
      ∑ r ∈ E, ((67 / 220 : ℝ) - D.height r) :=
    Finset.sum_nbij label hlabel hinj hsurj (fun _ _ => rfl)
  rw [hsum] at hcap
  have hmZero := D.zero_mass
  rw [min_eq_left ha'] at hmZero
  have hmass : (e : ℝ) * P (67 / 220) ≤ (67 / 220 - 11 / 500 : ℝ) +
      ∑ r ∈ E, ((67 / 220 : ℝ) - D.height r) := by
    rw [D.total, Finset.sum_insert hzero]
    exact add_le_add (by linarith only [ha, hmZero]) (Finset.sum_le_sum D.packing)
  have hp := hmass.trans_lt hcap
  exact lt_of_mul_lt_mul_left hp (Nat.cast_nonneg _)

end Erdos361.Row3
