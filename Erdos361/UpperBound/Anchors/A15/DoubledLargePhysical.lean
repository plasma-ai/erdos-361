module

public import Erdos361.UpperBound.Anchors.A15.DoubledLarge
public import Erdos361.UpperBound.Anchors.A15.DoubledRankCost
public import Erdos361.UpperBound.Anchors.A15.DoubledProfile
public import Erdos361.UpperBound.Anchors.A15.Statement
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical prefix cap in a large contracted doubled quotient -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared T6

private theorem ranked_labels (E : Finset ℕ) (height : ℕ → ℝ) :
    ∃ label : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 E.card, label j ∈ E) ∧
      Set.InjOn label (↑(Finset.Icc 1 E.card) : Set ℕ) ∧
      Set.SurjOn label (↑(Finset.Icc 1 E.card) : Set ℕ) (↑E : Set ℕ) ∧
      MonotoneOn (height ∘ label) (↑(Finset.Icc 1 E.card) : Set ℕ) := by
  classical
  let key (r : ℕ) : ℝ ×ₗ ℕ := toLex (height r, r)
  let R (r s : ℕ) := key r ≤ key s
  let : IsTrans ℕ R := ⟨fun _ _ _ => le_trans⟩
  let : Std.Antisymm R := ⟨fun _ _ h h' => congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) (le_antisymm h h')⟩
  let : Std.Total R := ⟨fun r s => le_total (key r) (key s)⟩
  let : Std.Refl R := ⟨fun _ => le_rfl⟩
  let L := E.sort R
  let label (j : ℕ) := L.getD (j - 1) 0
  have hlen : L.length = E.card := E.length_sort R
  have hindex {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j - 1 < L.length := by
    have h := Finset.mem_Icc.mp hj
    omega
  have hget {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : label j = L.get ⟨j - 1, hindex hj⟩ :=
    List.getD_eq_get L 0 ⟨j - 1, hindex hj⟩
  refine ⟨label, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hget hj]
    exact (Finset.mem_sort R).mp (List.get_mem L _)
  · intro i hi j hj hij
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    rw [hget hi, hget hj] at hij
    have hd := congrArg Fin.val ((E.sort_nodup R).injective_get hij)
    change i - 1 = j - 1 at hd
    omega
  · intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_sort R).mpr hr)
    have hi' : (i : ℕ) < E.card := by simpa only [Finset.length_sort] using i.isLt
    have hij : (i : ℕ) + 1 ∈ Finset.Icc 1 E.card :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt hi'⟩
    refine ⟨i + 1, hij, ?_⟩
    rw [hget hij]
    simpa only [Nat.add_sub_cancel] using hi
  · intro i hi j hj hij
    change height (label i) ≤ height (label j)
    rw [hget hi, hget hj]
    have h := (E.pairwise_sort R).rel_get_of_le
      (show (⟨i - 1, hindex hi⟩ : Fin L.length) ≤ ⟨j - 1, hindex hj⟩ from Nat.sub_le_sub_right hij 1)
    exact Prod.Lex.monotone_fst_ofLex (show key _ ≤ key _ from h)

private theorem support_card_of_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e 1 E) (hP : StandingProfile U S P a)
    (hE : E ⊆ Finset.Ioo 0 e) (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT : 2 * T.card + 1 = e)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) : E.card ≤ (e - 1) / 2 := by
  classical
  let A := (insert 0 E).image (Nat.cast : ℕ → ZMod e)
  let B := T.image (fun r => b - r)
  have hA₀ : 0 ∉ E := by
    intro h
    exact (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hA : A.card = E.card + 1 := by
    have hlt (r : ℕ) (hr : r ∈ insert 0 E) : r < e := by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact NeZero.pos e
      · exact (Finset.mem_Ioo.mp (hE hr)).2
    change ((insert 0 E).image (Nat.cast : ℕ → ZMod e)).card = E.card + 1
    rw [Finset.card_image_of_injOn ?_, Finset.card_insert_of_notMem hA₀]
    intro r hr r' hr' h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (hlt r hr), ZMod.val_natCast_of_lt (hlt r' hr')] at hv
  have hB : B.card = T.card := Finset.card_image_of_injective _ sub_right_injective
  have hunit : IsUnit ((1 : ℕ) : ZMod e) := by simp
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by simpa using hb
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hxA
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxB
    have hres : (∑ i : Fin 1, ((fun _ : Fin 1 => r) i : ZMod e)) + t = b := by
      simp only [Fin.sum_univ_one, hrx, ← htx, sub_add_cancel]
    have h := first_word_ge_of_tail_with_zero D hP hunit hH (by simpa only [Nat.cast_one] using htail t ht) hb'
      (fun _ : Fin 1 => r) (fun _ => hr) hres
    simp only [Fin.sum_univ_one] at h
    have hupper : (if r = 0 then 0 else D.height r) ≤ (921 / 3080 : ℝ) := by
      split_ifs with hr₀
      · norm_num
      · exact (D.height_mem r ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
    linarith only [h, hupper, hbudget]
  have hU := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hdisj, hA, hB, ZMod.card] at hU
  omega

/-- The width sum through the anchor cutoff using only ranks of first heights. -/
def DoubledRankWidthCap (e : ℕ) : Prop :=
  Odd e → ∀ (m : ℕ) (first : ℕ → ℝ), m ≤ (e - 1) / 2 →
    (∀ j ∈ Finset.Icc 1 m, (27 / 1000 : ℝ) ≤ first j) →
    (∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (527 / 1000 : ℝ) ≤ first j + first k) →
    (∀ j ∈ Finset.Icc 1 m, ∀ h : ℕ, 0 < h →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 420 → contractedRank e d ≤ h * (j * d / e)) →
      (527 / 1000 : ℝ) / h ≤ first j) →
    (921 / 3080 - 27 / 1000 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (921 / 3080 - first j) ≤
      (e : ℝ) * (3 / 56)

/-- Every word of occupied ranks passing the contracted tests pays the
complementary tail budget. -/
def DoubledMixedRankCosts (e m : ℕ) (first : ℕ → ℝ) : Prop :=
  ∀ {k : ℕ} (ranks : Fin k → ℕ), (∀ i, ranks i ∈ Finset.Icc 1 m) →
    (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 420 → contractedRank e d ≤ ∑ i, ranks i * d / e) →
    (527 / 1000 : ℝ) ≤ ∑ i, first (ranks i)

/-- A width cap using first heights and arbitrary mixed rank words. -/
def DoubledMixedRankWidthCap (e : ℕ) : Prop :=
  Odd e → ∀ (m : ℕ) (first : ℕ → ℝ), m ≤ (e - 1) / 2 →
    (∀ j ∈ Finset.Icc 1 m, (27 / 1000 : ℝ) ≤ first j) → DoubledMixedRankCosts e m first →
    (921 / 3080 - 27 / 1000 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (921 / 3080 - first j) ≤
      (e : ℝ) * (3 / 56)

/-- A complementary pair of ranks is a valid mixed word. -/
theorem DoubledMixedRankCosts.paired {e m j k : ℕ} {first : ℕ → ℝ} (hword : DoubledMixedRankCosts e m first)
    (hodd : Odd e) (hj : j ∈ Finset.Icc 1 m) (hk : k ∈ Finset.Icc 1 m)
    (hjk : j + k = (e + 1) / 2) : (527 / 1000 : ℝ) ≤ first j + first k := by
  have h := hword (![j, k]) (fun i => by fin_cases i <;> first | exact hj | exact hk)
    (fun d hd hdv _ => by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        paired_contractedRank hodd (by omega : 0 < d) hdv hjk)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- A word using a single rank gives the repeated-rank floor. -/
theorem DoubledMixedRankCosts.repeated {e m j h : ℕ} {first : ℕ → ℝ}
    (hword : DoubledMixedRankCosts e m first) (hj : j ∈ Finset.Icc 1 m) (hh : 0 < h)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 420 → contractedRank e d ≤ h * (j * d / e)) :
    (527 / 1000 : ℝ) / h ≤ first j := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h := hword (fun _ : Fin h => j) (fun _ => hj) (fun d hd hdv hb => by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hrank d hd hdv hb)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (div_le_iff₀ hh').mpr (by simpa only [mul_comm] using h)

/-- Realize a numerical rank bound by sorting the sampled first heights and
using the contracted tail to charge each required rank word. -/
theorem profile_le_of_doubled_mixed_rank_width_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e 1 E) (hP : StandingProfile U S P a)
    (hwidth : DoubledMixedRankWidthCap e) (hE : E ⊆ Finset.Ioo 0 e) (ha : 27 / 1000 ≤ a) (ha' : a ≤ 921 / 3080)
    (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (921 / 3080) ≤ 3 / 56 := by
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
  have hmZero := D.zero_mass
  rw [min_eq_left ha'] at hmZero
  have hmass : (e : ℝ) * P (921 / 3080) ≤ (921 / 3080 - 27 / 1000 : ℝ) +
      ∑ r ∈ E, ((921 / 3080 : ℝ) - D.height r) := by
    rw [D.total, Finset.sum_insert hzero]
    exact add_le_add (by linarith only [ha, hmZero]) (Finset.sum_le_sum D.packing)
  have hp := hmass.trans hcap
  exact le_of_mul_le_mul_left hp (by exact_mod_cast NeZero.pos e)

/-- Pair and repeated-rank width caps apply to the sampled physical prefix. -/
theorem profile_le_of_doubled_rank_width_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e 1 E) (hP : StandingProfile U S P a)
    (hwidth : DoubledRankWidthCap e) (hE : E ⊆ Finset.Ioo 0 e) (ha : 27 / 1000 ≤ a) (ha' : a ≤ 921 / 3080)
    (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (921 / 3080) ≤ 3 / 56 := by
  refine profile_le_of_doubled_mixed_rank_width_cap D hP ?_ hE ha ha' hH hbudget T b hT₀ hT hc htail hclass hb
  intro hodd m first hm hmin hword
  exact hwidth hodd m first hm hmin (fun _ hj _ hk => hword.paired hodd hj hk)
    (fun _ hj _ hh => hword.repeated hj hh)

/-- For every order at least 159, the sampled physical prefix is bounded by
`3/56` once the contracted tail supplies complementary budget `527/1000`. -/
theorem profile_le_of_large_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e 1 E) (hP : StandingProfile U S P a)
    (he : 159 ≤ e) (hE : E ⊆ Finset.Ioo 0 e) (ha : 27 / 1000 ≤ a) (ha' : a ≤ 921 / 3080)
    (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (921 / 3080) ≤ 3 / 56 := by
  refine profile_le_of_doubled_rank_width_cap D hP ?_ hE ha ha' hH hbudget T b hT₀ hT hc htail hclass hb
  intro hodd _ _ hm hmin hpair hfloor
  refine large_doubled_width_cap he hodd hm hmin hpair fun j hj p q h hrow hrank => ?_
  have hh : 0 < h := by
    simp only [largeDoubledThresholds, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  apply hfloor j hj h hh
  intro d _ hd h420
  have hdodd : Odd d := by
    obtain ⟨q, hq⟩ := hd
    rw [hq] at hodd
    exact Nat.Odd.of_mul_left hodd
  exact large_doubled_repeated_rank he hdodd h420 hrow hrank

/-- A doubled-gate violation above the anchor benchmark yields a contracted
physical quotient of order below 159. -/
theorem exists_small_contracted_doubled_tails_of_excess {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 27 / 1000 ≤ a) (hex : 3 / 56 < P (921 / 3080))
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hbudget : 2 * (t + u) ≤ 1 + a)
    (hstrict : a / 2 < windowMass P a t + windowMass P a u) :
    ∃ (d : ℕ) (L : Finset (ZMod d)) (b : ZMod d),
      9 ≤ d ∧ d < 159 ∧ ¬ d ∣ 420 ∧ 0 ∈ L ∧ 2 * L.card + 1 = d ∧ b ∉ L + L ∧
      ContractedTailRanks L b ∧ (∀ᶠ n : ℕ in U, (n : ZMod d) = b) ∧
      ∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a) := by
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 27 / 1000).trans_le ha
  have hy := leastPositive_actualPeriod hP ha₀
  obtain ⟨d, L, b, θ, hd, hd420, hL₀, hL, hb, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP hy hclass ht hu hbudget hstrict
  have hd₀ : 0 < d := by omega
  have : NeZero d := ⟨hd₀.ne'⟩
  have hb' : ∀ᶠ n : ℕ in U, (n : ZMod d) = b := hraw.mono fun _ hn => hn.2.1
  have ha' : a ≤ (921 / 3080 : ℝ) := by
    by_contra! hn
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hn.le] at hex
    norm_num at hex
  have htail (r : ZMod d) (hr : r ∈ L) : ProfileTail U S (1 : ZMod d) r (1 / 2 - a) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε), hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : t + u - 3 * a / 2 ≤ (1 / 2 : ℝ) - a := by linarith only [hbudget]
    have hz' : (z : ZMod d) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (hz'.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  refine ⟨d, L, b, hd, ?_, hd420, hL₀, hL, hb, hc, hb', htail⟩
  by_contra! hlarge
  have h1 : IsUnit ((1 : ℕ) : ZMod d) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) hd₀ h1
  exact (not_le_of_gt hex) (profile_le_of_large_doubled_tail D hP hlarge hE ha ha'
    (by linarith only [ha']) (by linarith only [ha]) L b hL₀ hL hc htail hclass hb')

/-- The physical prefix cap on the remaining bounded contracted orders. -/
def SmallDoubledTailCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n) → 27 / 1000 ≤ a →
    ∀ (d : ℕ) (L : Finset (ZMod d)) (b : ZMod d), 9 ≤ d → d < 159 → ¬ d ∣ 420 →
      0 ∈ L → 2 * L.card + 1 = d → b ∉ L + L → ContractedTailRanks L b →
      (∀ᶠ n : ℕ in U, (n : ZMod d) = b) → (∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) →
      P (921 / 3080) ≤ 3 / 56

/-- The bounded contracted caps supply the doubled gate consumed at the
geometric anchor and on Row 20's joint range. -/
theorem doubledGate_of_smallDoubledTailCap (hsmall : SmallDoubledTailCap) : DoubledGate := by
  intro U S P a hP hclass hex ha t u ht _ hu _ hbudget
  by_contra! hviol
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => hn.1
  obtain ⟨d, L, b, hd, hdb, hd420, hL₀, hL, hb, hc, htarget, htail⟩ :=
    exists_small_contracted_doubled_tails_of_excess hP h420 ha hex ht hu hbudget hviol
  exact (not_le_of_gt hex) (hsmall U S P a hP h420 ha d L b hd hdb hd420 hL₀ hL hb hc htarget htail)

end Erdos361.A15
