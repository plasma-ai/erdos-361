module

public import Erdos361.UpperBound.Anchors.A15.DoubledRankCost
import Erdos361.UpperBound.Anchors.A15.DoubledLarge
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the ranks of the step doubled pair

The rank reduction of the doubled pair at the least scale `a₀ = 11/500` on multiples
of `60060`, with the anchor A15 argument at the cutoff `c = 67/220` and the target `μ = 3/55`.
Sort the occupied nonzero labels of a contracted quotient of order `e` by first height, so the
`j`-th has first height `first j`. A word of ranks reaching every contracted rank of a divisor
`d ∤ 60060` of `e` costs `ℓ = 1/2 + a₀` once the tail support has full tails from `1 - ℓ`
(`StepRankCosts`). A bound on the widths `c - first j` from these costs (`StepRankCap`) then
bounds the profile. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared T6 A15

private theorem ranked_labels (E : Finset ℕ) (height : ℕ → ℝ) :
    ∃ label : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 E.card, label j ∈ E) ∧
      Set.InjOn label (↑(Finset.Icc 1 E.card) : Set ℕ) ∧
      Set.SurjOn label (↑(Finset.Icc 1 E.card) : Set ℕ) (↑E : Set ℕ) ∧
      MonotoneOn (height ∘ label) (↑(Finset.Icc 1 E.card) : Set ℕ) := by
  classical
  let key (r : ℕ) : ℝ ×ₗ ℕ := toLex (height r, r)
  let R (r s : ℕ) := key r ≤ key s
  let : IsTrans ℕ R := ⟨fun _ _ _ => le_trans⟩
  let : Std.Antisymm R :=
    ⟨fun _ _ h h' => congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) (le_antisymm h h')⟩
  let : Std.Total R := ⟨fun r s => le_total (key r) (key s)⟩
  let : Std.Refl R := ⟨fun _ => le_rfl⟩
  let L := E.sort R
  let label (j : ℕ) := L.getD (j - 1) 0
  have hindex {j : ℕ} (hj : j ∈ Finset.Icc 1 E.card) : j - 1 < L.length := by
    have h := Finset.mem_Icc.mp hj
    have hlen : L.length = E.card := E.length_sort R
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
      (show (⟨i - 1, hindex hi⟩ : Fin L.length) ≤ ⟨j - 1, hindex hj⟩ from
        Nat.sub_le_sub_right hij 1)
    exact Prod.Lex.monotone_fst_ofLex (show key _ ≤ key _ from h)

private theorem support_card {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (67 / 220) e 1 E) (hP : StandingProfile U S P a)
    (hE : E ⊆ Finset.Ioo 0 e) (hH : 0 ≤ H) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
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
    have h := first_word_ge_of_tail_with_zero D hP hunit hH
      (by simpa only [Nat.cast_one] using htail t ht) hb' (fun _ : Fin 1 => r) (fun _ => hr) hres
    simp only [Fin.sum_univ_one] at h
    have hupper : (if r = 0 then 0 else D.height r) ≤ (67 / 220 : ℝ) := by
      split_ifs with hr₀
      · norm_num
      · exact (D.height_mem r ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
    linarith only [h, hupper, hbudget]
  have hU := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hdisj, hA, hB, ZMod.card] at hU
  omega

/-- Every word of the first `m` ranks that reaches the contracted rank of every divisor
`d ∤ 60060` of `e` costs at least `ℓ = 261/500`. -/
def StepRankCosts (e m : ℕ) (first : ℕ → ℝ) : Prop :=
  ∀ {k : ℕ} (ranks : Fin k → ℕ), (∀ i, ranks i ∈ Finset.Icc 1 m) →
    (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 60060 → contractedRank e d ≤ ∑ i, ranks i * d / e) →
    (261 / 500 : ℝ) ≤ ∑ i, first (ranks i)

/-- The width bound at order `e` from nondecreasing first heights in `[a₀, c]`, `a₀ = 11/500`, and
the rank costs. -/
def StepRankCap (e : ℕ) : Prop :=
  Odd e → ∀ (m : ℕ) (first : ℕ → ℝ), m ≤ (e - 1) / 2 →
    (∀ j ∈ Finset.Icc 1 m, (11 / 500 : ℝ) ≤ first j) → (∀ j ∈ Finset.Icc 1 m, first j ≤ 67 / 220) →
    MonotoneOn first (↑(Finset.Icc 1 m) : Set ℕ) → StepRankCosts e m first →
    (67 / 220 - 11 / 500 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (67 / 220 - first j) ≤ (e : ℝ) * (3 / 55)

/-- Two ranks summing to `(e + 1)/2` form a word. -/
theorem StepRankCosts.paired {e m j k : ℕ} {first : ℕ → ℝ} (hword : StepRankCosts e m first)
    (hodd : Odd e) (hj : j ∈ Finset.Icc 1 m) (hk : k ∈ Finset.Icc 1 m)
    (hjk : j + k = (e + 1) / 2) : (261 / 500 : ℝ) ≤ first j + first k := by
  have h := hword (![j, k]) (fun i => by fin_cases i <;> first | exact hj | exact hk)
    (fun d hd hdv _ => by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        paired_contractedRank hodd (by omega : 0 < d) hdv hjk)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- `h` copies of one rank reaching every contracted rank floor it at `ℓ/h`. -/
theorem StepRankCosts.repeated {e m j h : ℕ} {first : ℕ → ℝ}
    (hword : StepRankCosts e m first) (hj : j ∈ Finset.Icc 1 m) (hh : 0 < h)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 60060 → contractedRank e d ≤ h * (j * d / e)) :
    (261 / 500 : ℝ) / h ≤ first j := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h := hword (fun _ : Fin h => j) (fun _ => hj) (fun d hd hdv hb => by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      using hrank d hd hdv hb)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (div_le_iff₀ hh').mpr (by simpa only [mul_comm] using h)

/-- The ranks `j` above `r = min(m, (e - 1)/2 - m)` pair with `(e + 1)/2 - j`, so their widths
average at most `c - ℓ/2`. -/
theorem step_paired_width_sum {e m r : ℕ} {first : ℕ → ℝ}
    (hodd : Odd e) (hm : m ≤ (e - 1) / 2) (hr : r = min m ((e - 1) / 2 - m))
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (261 / 500 : ℝ) ≤ first j + first k) :
    ∑ j ∈ Finset.Ioc r m, (67 / 220 - first j) ≤
      ((m - r : ℕ) : ℝ) * (67 / 220 - (261 / 500) / 2) := by
  by_cases hempty : r = m
  · simp [hempty]
  have hrs : r = (e - 1) / 2 - m := by
    rw [hr]
    apply min_eq_right
    by_contra! hn
    exact hempty (hr.trans (min_eq_left hn.le))
  let rev (j : ℕ) := (e + 1) / 2 - j
  obtain ⟨k, hk⟩ := hodd
  have hrev (j : ℕ) (hj : j ∈ Finset.Ioc r m) : rev j ∈ Finset.Ioc r m := by
    simp only [Finset.mem_Ioc, rev] at *
    omega
  have hinv (j : ℕ) (hj : j ∈ Finset.Ioc r m) : rev (rev j) = j := by
    simp only [Finset.mem_Ioc, rev] at *
    omega
  have heq : ∑ j ∈ Finset.Ioc r m, (67 / 220 - first (rev j)) =
      ∑ j ∈ Finset.Ioc r m, (67 / 220 - first j) :=
    Finset.sum_nbij' rev rev hrev hrev hinv hinv (fun _ _ => rfl)
  have hbound : ∀ j ∈ Finset.Ioc r m,
      (67 / 220 - first j) + (67 / 220 - first (rev j)) ≤ 2 * (67 / 220 - (261 / 500) / 2 : ℝ) := by
    intro j hj
    have hjbounds := Finset.mem_Ioc.mp hj
    have hkbounds := Finset.mem_Ioc.mp (hrev j hj)
    have h := hpair j (Finset.mem_Icc.mpr ⟨by omega, hjbounds.2⟩)
      (rev j) (Finset.mem_Icc.mpr ⟨by omega, hkbounds.2⟩) (by dsimp [rev]; omega)
    linarith only [h]
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, heq, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hsum
  linarith only [hsum]

/-- **The rank reduction.** At an order `e` with a width bound, a contracted tail support of
`(e - 1)/2` labels with full tails from `H ≤ 1 - ℓ` bounds the profile by `μ = 3/55`. -/
theorem profile_le_of_step_rank_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (67 / 220) e 1 E) (hP : StandingProfile U S P a)
    (hwidth : StepRankCap e) (hE : E ⊆ Finset.Ioo 0 e) (ha : 11 / 500 ≤ a)
    (ha' : a ≤ 67 / 220) (hH : 0 ≤ H) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hc : ContractedTailRanks T b) (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r H)
    (h60060 : ∀ᶠ n : ℕ in U, 60060 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    P (67 / 220) ≤ 3 / 55 := by
  classical
  have hodd : Odd e := ⟨T.card, by omega⟩
  have hm := support_card D hP hE hH hbudget T b hT htail hb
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
  have hword : StepRankCosts e E.card first := by
    intro k ranks hranks hrank
    exact hbudget.trans (contracted_rank_word_cost D hP hunit hH hE T b hT₀ hT hc htail' hb'
      (fun i => A (ranks i)) ranks (fun i => first (ranks i)) (fun i => hA₀ (ranks i))
      (fun i => hA (hranks i)) (fun i => hAE (hranks i)) (fun i _ => hcost (hranks i))
      (fun d hd₁ hd hb₀ => hrank d hd₁ hd (hadm hd hb₀)))
  have hmax (j : ℕ) (hj : j ∈ Finset.Icc 1 E.card) : first j ≤ 67 / 220 :=
    (D.height_mem (label j) (hlabel j hj)).2
  have hcap := hwidth hodd E.card first hm hmin hmax hmono hword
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
  have hp := hmass.trans hcap
  exact le_of_mul_le_mul_left hp (by exact_mod_cast NeZero.pos e)

end Erdos361.Row3
