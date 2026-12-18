module

public import Erdos361.Certificates.Row0PrimeConductors.Cover
public import Erdos361.UpperBound.General.PrimeConductor
import Erdos361.UpperBound.General.ConductorBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Prime conductors below the three-slot ceiling

At the row-zero cutoff `s = 7/30`, three slots fit below the target (`3 * s + C < 1`), so the
two-slot vacancy costs of `primeConductor_wordCost` do not apply. Here each positive-mass
nonzero label costs its least scale, and the zero label costs nothing up to the onset `δ` of
its tail. Below a missing multiple of `p` the members of the zero label pair off, so the zero
label has mass at most `s - δ / 2`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row0

/-- A label tail persists at every larger height. -/
theorem labelTail_mono {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {C C' : ℝ} (hCC : C ≤ C') (htail : LabelTail l S e c C) : LabelTail l S e c C' := by
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hzC
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzC)

/-- Below a missing positive multiple `t ≤ E` of `p`, the members of the zero label pair off
as `z ↦ t - z`, so at most half of the multiples below `t` are members. -/
theorem zeroLabel_card_of_missing {S : AddSubmonoid ℕ} {E p t : ℕ} (hp : 0 < p)
    (ht : (t : ZMod p) = 0) (htS : t ∉ S) (htE : t ≤ E) :
    2 * (p * (labelMembers S E p 0).card) + t ≤ 2 * E + 3 * p := by
  classical
  let X := labelMembers S E p 0
  let low := X.filter (· < t)
  let high := X.filter (fun z => ¬ z < t)
  have hsplit : low.card + high.card = X.card := Finset.card_filter_add_card_filter_not _
  have hhigh : p * high.card ≤ E - (t + 1) + p := by
    refine card_mul_le_of_same_label hp high 0 fun z hz => ?_
    obtain ⟨hzX, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hzE, hzS, hz0⟩ := mem_labelMembers.mp hzX
    have hne : z ≠ t := fun h => htS (h ▸ hzS)
    exact ⟨by omega, hzE, hz0⟩
  let M := (Finset.Icc 1 (t - 1)).filter (fun z : ℕ => (z : ZMod p) = 0)
  have hM : p * M.card ≤ t - 1 - 1 + p := by
    refine card_mul_le_of_same_label hp M 0 fun z hz => ?_
    simp only [M, Finset.mem_filter, Finset.mem_Icc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hinj : Set.InjOn (fun z => t - z) low := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    omega
  have hdisj : Disjoint low (low.image fun z => t - z) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
    have hzS := (mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.1
    have hyS := (mem_labelMembers.mp (Finset.mem_filter.mp hy).1).2.2.1
    have hzt := (Finset.mem_filter.mp hz).2
    exact htS (by simpa only [Nat.sub_add_cancel hzt.le] using S.add_mem hyS hzS)
  have hsub : low ∪ low.image (fun z => t - z) ⊆ M := by
    intro y hy
    simp only [M, Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨hyX, hyt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy1, _, _, hy0⟩ := mem_labelMembers.mp hyX
      exact ⟨⟨hy1, by omega⟩, hy0⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hzX, hzt⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, _, _, hz0⟩ := mem_labelMembers.mp hzX
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub hzt.le, ht, hz0, sub_zero]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at hcard
  have hlow : 2 * (p * low.card) ≤ p * M.card := by
    calc
      2 * (p * low.card) = p * (low.card + low.card) := by ring
      _ ≤ p * M.card := Nat.mul_le_mul_left p hcard
  have hX : p * X.card = p * low.card + p * high.card := by rw [← hsplit, Nat.mul_add]
  change 2 * (p * X.card) + t ≤ 2 * E + 3 * p
  rw [hX]
  omega

/-- Above the cutoff, a missing multiple `E < t ≤ 2 * E` of `p` pairs the members of the zero
label in `[t - E, E]` off as `z ↦ t - z`, so at most about `t / (2 * p)` members remain. -/
theorem zeroLabel_card_of_missing_high {S : AddSubmonoid ℕ} {E p t : ℕ} (hp : 0 < p)
    (ht : (t : ZMod p) = 0) (htS : t ∉ S) (hEt : E < t) (ht₂ : t ≤ 2 * E) :
    2 * (p * (labelMembers S E p 0).card) ≤ t + 3 * p := by
  classical
  let X := labelMembers S E p 0
  let low := X.filter (fun z => t - E ≤ z)
  let rest := X.filter (fun z => ¬ t - E ≤ z)
  have hsplit : low.card + rest.card = X.card := Finset.card_filter_add_card_filter_not _
  have hrest : p * rest.card ≤ t - E - 1 - 1 + p := by
    refine card_mul_le_of_same_label hp rest 0 fun z hz => ?_
    obtain ⟨hzX, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, _, _, hz0⟩ := mem_labelMembers.mp hzX
    exact ⟨hz1, by omega, hz0⟩
  let M := (Finset.Icc (t - E) E).filter (fun z : ℕ => (z : ZMod p) = 0)
  have hM : p * M.card ≤ E - (t - E) + p := by
    refine card_mul_le_of_same_label hp M 0 fun z hz => ?_
    simp only [M, Finset.mem_filter, Finset.mem_Icc] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hlowE (z : ℕ) (hz : z ∈ low) : t - E ≤ z ∧ z ≤ E ∧ z ∈ S ∧ (z : ZMod p) = 0 := by
    obtain ⟨hzX, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hzE, hzS, hz0⟩ := mem_labelMembers.mp hzX
    exact ⟨hzt, hzE, hzS, hz0⟩
  have hinj : Set.InjOn (fun z => t - z) low := by
    intro x hx y hy hxy
    have hx' := (hlowE x hx).2.1
    have hy' := (hlowE y hy).2.1
    simp only at hxy
    omega
  have hdisj : Disjoint low (low.image fun z => t - z) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨_, hzE, hzS, _⟩ := hlowE z hz
    have hyS := (hlowE _ hy).2.2.1
    exact htS (by simpa only [Nat.sub_add_cancel (show z ≤ t by omega)] using S.add_mem hyS hzS)
  have hsub : low ∪ low.image (fun z => t - z) ⊆ M := by
    intro y hy
    simp only [M, Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨hy1, hyE, _, hy0⟩ := hlowE y hy
      exact ⟨⟨hy1, hyE⟩, hy0⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hz1, hzE, _, hz0⟩ := hlowE z hz
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub (show z ≤ t by omega), ht, hz0, sub_zero]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at hcard
  have hlow : 2 * (p * low.card) ≤ p * M.card := by
    calc
      2 * (p * low.card) = p * (low.card + low.card) := by ring
      _ ≤ p * M.card := Nat.mul_le_mul_left p hcard
  have hX : p * X.card = p * low.card + p * rest.card := by rw [← hsplit, Nat.mul_add]
  change 2 * (p * X.card) ≤ t + 3 * p
  rw [hX]
  omega

/-- **The zero onset.** Below a tail of the zero label at `C < 2 * s`, the least tail height
`δ` also bounds a tail, and the zero label has mass at most `max (s - δ / 2) (C / 2)`: above
`δ` the label is missing multiples arbitrarily close to `δ n`, and the members pair off about
each of them. -/
theorem exists_zeroOnset {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {p : ℕ} {μ lam : ZMod p → ℝ} (hP : StandingProfile l S P a)
    (hL : LabelProfile l S s p μ lam) (hp : 0 < p) (hC : 0 ≤ C) (hCs : C < 2 * s)
    (htail : LabelTail l S p 0 C) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ C ∧ LabelTail l S p 0 δ ∧ μ 0 ≤ max (s - δ / 2) (C / 2) := by
  classical
  let T := {c : ℝ | 0 ≤ c ∧ LabelTail l S p 0 c}
  have hT : T.Nonempty := ⟨C, hC, htail⟩
  have hbdd : BddBelow T := ⟨0, fun c hc => hc.1⟩
  let δ := sInf T
  have hδ₀ : 0 ≤ δ := le_csInf hT fun c hc => hc.1
  have hδC : δ ≤ C := csInf_le hbdd ⟨hC, htail⟩
  have hδtail : LabelTail l S p 0 δ := by
    intro ε hε
    obtain ⟨c, hc, hcδ⟩ := exists_lt_of_csInf_lt hT (show δ < δ + ε / 2 by linarith)
    have h := labelTail_mono (show c ≤ δ + ε / 2 by linarith) hc.2 (ε / 2) (by linarith)
    filter_upwards [h] with n hn z hz hzδ
    exact hn z hz (by linarith)
  refine ⟨δ, hδ₀, hδC, hδtail, ?_⟩
  have hs : 0 ≤ s := by linarith
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hμs : μ 0 ≤ s := (labelMass_le_width hp hP hs hL 0).trans (max_le hs (by linarith))
  apply le_of_forall_pos_le_add
  intro η hη
  rcases eq_or_lt_of_le hδ₀ with hδ | hδ
  · rw [← hδ]
    linarith [le_max_left (s - 0 / 2) (C / 2)]
  let δ' := max 0 (δ - η)
  have hδ' : δ' < δ := max_lt hδ (by linarith)
  have hnot : ¬ LabelTail l S p 0 δ' :=
    fun h => notMem_of_lt_csInf hδ' hbdd ⟨le_max_left _ _, h⟩
  simp only [LabelTail, not_forall, not_eventually] at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let ε₁ := min η ((2 * s - C) / 2)
  have hε₁ : 0 < ε₁ := lt_min hη (by linarith)
  have hε₁s : C + ε₁ ≤ s + C / 2 := by linarith [min_le_right η ((2 * s - C) / 2)]
  let N := ⌈4 / (2 * s - C)⌉₊
  let bound := max (s - (δ' + ε) / 2) ((C + ε₁) / 2)
  have hbound : ∃ᶠ n : ℕ in l, (p * (labelMembers (S n) ⌊s * n⌋₊ p 0).card : ℝ) / n ≤
      bound + (3 * p / 2 : ℝ) / n := by
    have hev : ∀ᶠ n : ℕ in l, (∀ z : ℕ, (z : ZMod p) = 0 → (C + ε₁) * n ≤ z → z ∈ S n) ∧
        0 < n ∧ N ≤ n :=
      (htail ε₁ hε₁).and (Eventually.and (hP.le_atTop (eventually_gt_atTop 0))
        (hP.le_atTop (eventually_ge_atTop N)))
    refine (hfreq.and_eventually hev).mono ?_
    rintro n ⟨hmiss, htn, hn, hnN⟩
    obtain ⟨t, ht, htδ, htS⟩ := hmiss
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have htC : (t : ℝ) < (C + ε₁) * n := by
      by_contra! hlt
      exact htS (htn t ht hlt)
    have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (by positivity)
    have hE' : s * n - 1 < (⌊s * n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (s * n)]
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    by_cases htE : t ≤ ⌊s * n⌋₊
    · have hcount' : 2 * ((p : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ p 0).card) + t ≤
          2 * (⌊s * n⌋₊ : ℝ) + 3 * p := by
        exact_mod_cast zeroLabel_card_of_missing hp ht htS htE
      have hb := mul_le_mul_of_nonneg_right (le_max_left (s - (δ' + ε) / 2) ((C + ε₁) / 2))
        hn'.le
      nlinarith
    · have hN : 4 / (2 * s - C) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
      have hNn : 4 ≤ (2 * s - C) * n := by
        rw [div_le_iff₀ (by linarith)] at hN
        linarith
      have ht₂ : t ≤ 2 * ⌊s * n⌋₊ := by
        have : (t : ℝ) ≤ 2 * (⌊s * n⌋₊ : ℝ) := by nlinarith
        exact_mod_cast this
      have hcount' : 2 * ((p : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ p 0).card) ≤ t + 3 * p := by
        exact_mod_cast zeroLabel_card_of_missing_high hp ht htS (by omega) ht₂
      have hb := mul_le_mul_of_nonneg_right (le_max_right (s - (δ' + ε) / 2) ((C + ε₁) / 2))
        hn'.le
      nlinarith
  have hlim : Tendsto (fun n : ℕ => bound + (3 * p / 2 : ℝ) / n) l (𝓝 bound) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat (3 * p / 2 : ℝ)).mono_left hP.le_atTop)
  have hμ := le_of_tendsto_of_tendsto_of_frequently (hL.mass 0) hlim hbound
  have hδη : δ - η ≤ δ' := le_max_right _ _
  have hε₁η : ε₁ ≤ η := min_le_left _ _
  change μ 0 ≤ max (s - (δ' + ε) / 2) ((C + ε₁) / 2) at hμ
  rcases le_total (s - (δ' + ε) / 2) ((C + ε₁) / 2) with h | h
  · rw [max_eq_right h] at hμ
    linarith [le_max_right (s - δ / 2) (C / 2)]
  · rw [max_eq_left h] at hμ
    linarith [le_max_left (s - δ / 2) (C / 2)]

/-- The cost of a label at onset `δ`: zero for the zero label, the normalized least scale for a
positive-mass label, and one otherwise. -/
noncomputable def onsetCost {p : ℕ} (δ : ℝ) (μ lam : ZMod p → ℝ) (r : ZMod p) : ℝ := by
  classical
  exact if r = 0 then 0 else if 0 < μ r then lam r / (1 - δ) else 1

/-- Every word reaching the nonzero target label costs at least one at the zero onset. -/
theorem onset_wordCost {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s δ : ℝ} {p : ℕ} {μ lam : ZMod p → ℝ} {b : ZMod p}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s p μ lam) (hp : 0 < p)
    (hs : 0 ≤ s) (hb : ∀ᶠ n : ℕ in l, (n : ZMod p) = b) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (htail : LabelTail l S p 0 δ) :
    (∀ r, 0 ≤ onsetCost δ μ lam r) ∧
      ∀ (k : ℕ) (r : Fin k → ZMod p), (∑ i, r i) = b → 1 ≤ ∑ i, onsetCost δ μ lam (r i) := by
  classical
  have hden : 0 < 1 - δ := by linarith
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hcost (r : ZMod p) : 0 ≤ onsetCost δ μ lam r := by
    unfold onsetCost
    split_ifs with h₀ hμ
    · exact le_rfl
    · exact div_nonneg (ha.trans (labelPacking hp hP hs hL hμ).2) hden.le
    · exact zero_le_one
  refine ⟨hcost, fun k r hsum => ?_⟩
  by_cases hbad : ∃ i, r i ≠ 0 ∧ ¬ 0 < μ (r i)
  · obtain ⟨i, hi, hμ⟩ := hbad
    have hi' := Finset.single_le_sum (f := fun j => onsetCost δ μ lam (r j))
      (fun j _ => hcost (r j)) (Finset.mem_univ i)
    simp only [onsetCost, hi, hμ, ↓reduceIte] at hi'
    exact hi'
  push Not at hbad
  let κ (i : Fin k) : ℝ := if r i = 0 then 0 else lam (r i)
  have hκ (i : Fin k) : LabelCost l S p (r i) (κ i) := by
    by_cases hi : r i = 0
    · simpa only [κ, hi, ↓reduceIte] using labelCost_zero (l := l) (S := S) p
    · simpa only [κ, hi, ↓reduceIte] using labelCost_of_leastScale hP.le_atTop hL (hbad i hi)
  have htarget : LabelTail l S p b (δ + ∑ i, κ i) := by
    simpa only [zero_add, hsum] using labelTail_add_labelCost hδ₀ htail (labelCost_sum hκ)
  have hone := one_le_of_labelTail_target hP hb htarget
  have hsplit : (∑ i, onsetCost δ μ lam (r i)) = (∑ i, κ i) / (1 - δ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r i = 0
    · simp [onsetCost, κ, hi]
    · simp [onsetCost, κ, hi, hbad i hi]
  rw [hsplit, le_div_iff₀ hden]
  linarith

/-- **Prime conductor below the three-slot ceiling.** At a prime `p`, a zero tail at `C` with
`3 * s + C < 1` leaves at most `J` positive-mass nonzero labels, with `3 * J + 2 ≤ p`. Their
least scales, normalized by `1 - δ` and sorted, satisfy the rank-word rows. Check the lower
rank bound and the two onset endpoints for each such `J`. -/
theorem profile_le_of_primeConductorOnsets {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C B : ℝ} {p : ℕ} [Fact p.Prime] {μ lam : ZMod p → ℝ} {b : ZMod p}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s p μ lam)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod p) = b)
    (hC : 0 ≤ C) (hCs : C < s) (hC₃ : 3 * s + C < 1) (htail : LabelTail l S p 0 C)
    (L : ℕ → ℚ) (hlower : ∀ J, 3 * J + 2 ≤ p → PrimeRankLower p J (L J))
    (hcheck : ∀ J, 3 * J + 2 ≤ p → max (((J : ℝ) + 1) * s - (L J : ℝ))
      (((J : ℝ) + 1) * s - C / 2 - (1 - C) * (L J : ℝ)) ≤ (p : ℝ) * B) : P s ≤ B := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ : NeZero p := ⟨hp.ne'⟩
  have hs : 0 ≤ s := by linarith
  obtain ⟨δ, hδ₀, hδC, hδtail, hμ₀'⟩ := exists_zeroOnset hP hL hp hC (by linarith) htail
  have hμ₀ : μ 0 ≤ s - δ / 2 := hμ₀'.trans (max_le le_rfl (by linarith))
  have hden : 0 < 1 - δ := by linarith
  let c := onsetCost δ μ lam
  obtain ⟨hc, hword⟩ := onset_wordCost hP hL hp hs hb hδ₀ (by linarith) hδtail
  have hc0 : c 0 = 0 := by simp [c, onsetCost]
  let Q := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ 0 < μ r)
  have hnot₀ : 0 ∉ Q := by simp [Q]
  have hcQ (q : ZMod p) (hq : q ∈ Q) : c q = lam q / (1 - δ) := by
    obtain ⟨hq₀, hqpos⟩ := (Finset.mem_filter.mp hq).2
    simp only [c, onsetCost, hq₀, hqpos, ↓reduceIte]
  have hpackQ (q : ZMod p) (hq : q ∈ Q) : μ q ≤ s - (1 - δ) * c q := by
    rw [hcQ q hq, mul_div_cancel₀ _ hden.ne']
    linarith [(labelPacking hp hP hs hL (Finset.mem_filter.mp hq).2.2).1]
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := c (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := c (r i)
  have hinj : Function.Injective r := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hmono : Monotone v := Tuple.monotone_sort raw
  have hrank (m : ℕ) (hm : 1 ≤ m) (j : Fin m → Fin Q.card)
      (hj : p - 1 ≤ ∑ i, ((j i).val + 1)) : 1 ≤ ∑ i, v (j i) := by
    let A (i : Fin m) := insert 0 ((Finset.Iic (j i)).image r)
    have hzero (i : Fin m) : (0 : ZMod p) ∈ A i := Finset.mem_insert_self _ _
    have hcard (i : Fin m) : (j i).val + 1 + 1 ≤ (A i).card := by
      have hno : 0 ∉ (Finset.Iic (j i)).image r := by
        intro hi
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hi
        exact hnot₀ (ht ▸ (E (σ t)).2)
      change _ ≤ (insert 0 ((Finset.Iic (j i)).image r)).card
      rw [Finset.card_insert_of_notMem hno, Finset.card_image_of_injective _ hinj, Fin.card_Iic]
    have hcost (i : Fin m) (z : ZMod p) (hz : z ∈ A i) : c z ≤ v (j i) := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hc0]
        exact hc _
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        exact hmono (Finset.mem_Iic.mp ht)
    exact one_le_cost_of_primeRankWord A b (fun i => (j i).val + 1) c (fun i => v (j i))
      hm hzero hcard hj hcost (hword m)
  have hJ : 3 * Q.card + 2 ≤ p := by
    by_contra hJ
    have hQ : 1 ≤ Q.card := by
      have := (Fact.out : p.Prime).two_le
      omega
    let top : Fin Q.card := ⟨Q.card - 1, by omega⟩
    have h3 := hrank 3 (by norm_num) (fun _ => top) (by simp only [Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, top]; omega)
    have hv : (1 - δ) * v top ≤ s := by
      have h := hpackQ (r top) (E (σ top)).2
      linarith [labelMass_nonneg hL (r top)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 hden.le]
  have hlow := hlower Q.card hJ v hmono (fun i => hc (r i)) hrank
  have hsumc : ∑ q ∈ Q, c q = ∑ i, v i := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => c q.1)).symm
  have hmassQ : (∑ q ∈ Q, μ q) ≤ (Q.card : ℝ) * s - (1 - δ) * ∑ i, v i := by
    calc
      _ ≤ ∑ q ∈ Q, (s - (1 - δ) * c q) := Finset.sum_le_sum hpackQ
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumc]; simp
  have htotal : (∑ q : ZMod p, μ q) = μ 0 + ∑ q ∈ Q, μ q := by
    calc
      _ = ∑ q ∈ insert 0 Q, μ q := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        have hq₀ : q ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
        have hqpos : ¬ 0 < μ q := fun h => hq (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀, h⟩))
        exact le_antisymm (le_of_not_gt hqpos) (labelMass_nonneg hL q)
      _ = _ := Finset.sum_insert hnot₀
  rw [sum_labelMass hP.toIsProfile hL] at htotal
  have hmass : (p : ℝ) * P s ≤ ((Q.card : ℝ) + 1) * s - δ / 2 - (1 - δ) * (L Q.card : ℝ) := by
    have hlow' := mul_le_mul_of_nonneg_left hlow hden.le
    nlinarith only [htotal, hmassQ, hμ₀, hlow']
  have henv : ((Q.card : ℝ) + 1) * s - δ / 2 - (1 - δ) * (L Q.card : ℝ) ≤
      max (((Q.card : ℝ) + 1) * s - (L Q.card : ℝ))
        (((Q.card : ℝ) + 1) * s - C / 2 - (1 - C) * (L Q.card : ℝ)) := by
    by_cases hL : (1 : ℝ) / 2 ≤ L Q.card
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith only [hL, hδC]
    · refine le_trans ?_ (le_max_left _ _)
      nlinarith only [hL, hδ₀]
  have hfinal := hmass.trans (henv.trans (hcheck Q.card hJ))
  exact le_of_mul_le_mul_left hfinal (Nat.cast_pos.mpr hp)

/-- The certified rank-word duals bound every sorted onset vector below the three-slot cap. -/
theorem primeRankLower_row0 {p J : ℕ} (hp : p ∈ ({17, 19, 23, 29, 31} : Finset ℕ))
    (hJ : 3 * J + 2 ≤ p) : PrimeRankLower p J (Certificates.Row0PrimeConductors.lower p J) := by
  classical
  intro v _ hv₀ hword
  let w (j : ℕ) := if hj : j < J then v ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < J) : w j = v ⟨j, hj⟩ := dite_eq_left hj
  have hrows : Certificates.Row0PrimeConductors.WordRows p J w := by
    refine ⟨fun j hj => (hw j hj).symm ▸ hv₀ ⟨j, hj⟩, ?_⟩
    intro rs hne hrs hsum
    let r (i : Fin rs.length) : Fin J := ⟨rs.get i, hrs _ (List.get_mem rs i)⟩
    have hmap₁ : (List.ofFn fun i => (r i).val + 1) = rs.map Nat.succ := by
      rw [show (fun i => (r i).val + 1) = Nat.succ ∘ rs.get from rfl, ← List.map_ofFn,
        List.ofFn_get]
    have hmap₂ : (List.ofFn fun i => v (r i)) = rs.map w := by
      rw [show (fun i => v (r i)) = w ∘ rs.get from funext (fun i => (hw _ (r i).isLt).symm),
        ← List.map_ofFn, List.ofFn_get]
    have hlen : 1 ≤ rs.length := List.length_pos_iff.mpr hne
    have hn := hword rs.length hlen r (by simpa only [← List.sum_ofFn, hmap₁] using hsum)
    simpa only [← List.sum_ofFn, hmap₂] using hn
  have hsum := Certificates.Row0PrimeConductors.rankLower hp hJ hrows
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [hw _ (Fin.isLt _)] using hsum

/-- The zero-tail ceiling of the prime conductor at `p`. -/
noncomputable def primeCeiling (p : ℕ) : ℝ := (Certificates.Row0PrimeConductors.ceiling p : ℝ)

/-- **The five prime conductors at the row-zero cutoff.** At `p ∈ {17, 19, 23, 29, 31}`, a tail
of multiples of `p` from the prime ceiling, up to a sublinear error, forces mass at most `1/30`
through `7/30`. The ceilings are `1/5, 1/5, 29/150, 32/165, 4/21`. -/
theorem primeConductor_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a δ : ℝ}
    {p : ℕ} (hP : StandingProfile U S P a) (hp : p ∈ ({17, 19, 23, 29, 31} : Finset ℕ))
    (hδ : δ ≤ primeCeiling p) {θ : ℕ → ℝ} (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, p ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  have hcases := hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  have hprime : p.Prime := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hprime⟩
  have : NeZero p := ⟨hprime.ne_zero⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) p
  have hC : 0 ≤ primeCeiling p ∧ primeCeiling p < 7 / 30 ∧ 3 * (7 / 30) + primeCeiling p < 1 := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [primeCeiling, Certificates.Row0PrimeConductors.ceiling]
  have hlabel : LabelTail U S p 0 (primeCeiling p) := by
    refine labelTail_of_error hP.le_atTop hθ ?_
    filter_upwards [htail] with n hn z hz hzC
    refine hn z ((ZMod.natCast_eq_zero_iff z p).mp hz) ?_
    nlinarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n)]
  exact profile_le_of_primeConductorOnsets hP hL hb hC.1 hC.2.1 hC.2.2 hlabel
    (Certificates.Row0PrimeConductors.lower p) (fun _ hJ => primeRankLower_row0 hp hJ)
    (fun _ hJ => Certificates.Row0PrimeConductors.endpoints hp hJ)

end Erdos361.Row0
