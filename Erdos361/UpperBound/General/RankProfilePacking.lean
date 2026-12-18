module

public import Erdos361.UpperBound.General.RankLabelCost
public import Erdos361.UpperBound.General.RankAggregation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Packed label profiles and the half-support rank envelope -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

/-- The zero label and the positive nonzero labels account for all prefix mass. Packing each
positive label gives the aggregate input to the rank envelope. -/
theorem profileLabelMass_le_packing {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a a₀ s : ℝ} {e ν : ℕ} [NeZero e] {μ lam : ZMod e → ℝ}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s e μ lam) (hs : 0 ≤ s)
    (ha : a₀ ≤ a) (ha₀s : a₀ ≤ s) (r : ℕ → ZMod e)
    (hpos : ∀ j ∈ Finset.Icc 1 ν, r j ≠ 0 ∧ 0 < μ (r j))
    (hinj : Set.InjOn r (Finset.Icc 1 ν))
    (hexhaust : ∀ q, q ≠ 0 → 0 < μ q → ∃ j ∈ Finset.Icc 1 ν, r j = q) :
    (e : ℝ) * P s ≤ s - a₀ + ∑ j ∈ Finset.Icc 1 ν, (s - lam (r j)) := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  let I := Finset.Icc 1 ν
  let V := I.image r
  have hnot₀ : 0 ∉ V := by
    intro h
    obtain ⟨j, hj, hj₀⟩ := Finset.mem_image.mp h
    exact (hpos j hj).1 hj₀
  have hsum : (∑ q : ZMod e, μ q) = μ 0 + ∑ j ∈ I, μ (r j) := by
    calc
      _ = ∑ q ∈ insert 0 V, μ q := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        have hq₀ : q ≠ 0 := fun h => hq (Finset.mem_insert.mpr (Or.inl h))
        have hqpos : ¬ 0 < μ q := fun h => hq (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr (hexhaust q hq₀ h)))
        exact le_antisymm (le_of_not_gt hqpos) (labelMass_nonneg hL q)
      _ = _ := by rw [Finset.sum_insert hnot₀, show V = I.image r by rfl, Finset.sum_image hinj]
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  have hzero : μ 0 ≤ s - a₀ := (labelMass_le_width he hP hs hL 0).trans
    (max_le (sub_nonneg.mpr ha₀s) (by linarith))
  have hwidth : (∑ j ∈ I, μ (r j)) ≤ ∑ j ∈ I, (s - lam (r j)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hpacked := (labelPacking he hP hs hL (hpos j hj).2).1
    linarith
  exact hsum.trans_le (add_le_add hzero hwidth)

/-- The labels through a sorted positive rank yield the cost bound for any passing rank word. -/
theorem one_sub_tail_le_rankLabelScales {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e ν k : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} {b : ZMod e}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s e μ lam) (hs : 0 ≤ s)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (T : Finset (ZMod e))
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hC : 0 ≤ C) (htail : ∀ c ∈ T, LabelTail l S e c C)
    (r : ℕ → ZMod e) (hpos : ∀ j ∈ Finset.Icc 1 ν, r j ≠ 0 ∧ 0 < μ (r j))
    (hinj : Set.InjOn r (Finset.Icc 1 ν))
    (hsort : ∀ j ∈ Finset.Icc 1 ν, ∀ j' ∈ Finset.Icc 1 ν, j ≤ j' → lam (r j) ≤ lam (r j'))
    (j : Fin k → ℕ) (hj : ∀ i, j i ∈ Finset.Icc 1 ν)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
      halfSupportRank e d ≤ ∑ i, j i * d / e) : 1 - C ≤ ∑ i, lam (r (j i)) := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  let A (i : Fin k) := insert 0 ((Finset.Icc 1 (j i)).image r)
  have hsub (i : Fin k) : Finset.Icc 1 (j i) ⊆ Finset.Icc 1 ν := fun t ht =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (Finset.mem_Icc.mp (hj i)).2⟩
  have hzero (i : Fin k) : (0 : ZMod e) ∈ A i := Finset.mem_insert_self _ _
  have hcard (i : Fin k) : j i + 1 ≤ (A i).card := by
    have hnot : 0 ∉ (Finset.Icc 1 (j i)).image r := by
      intro hi
      obtain ⟨t, ht, htr⟩ := Finset.mem_image.mp hi
      exact (hpos t (hsub i ht)).1 htr
    have hinj' : Set.InjOn r (Finset.Icc 1 (j i)) := fun t ht u hu h =>
      hinj (hsub i ht) (hsub i hu) h
    change _ ≤ (insert 0 ((Finset.Icc 1 (j i)).image r)).card
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj', Nat.card_Icc]
    omega
  have hcost (i : Fin k) (z : ZMod e) (hz : z ∈ A i) : LabelCost l S e z (lam (r (j i))) := by
    have hmono {C C' : ℝ} {q : ZMod e} (hCC : C ≤ C') (hc : LabelCost l S e q C) :
        LabelCost l S e q C' := by
      obtain ⟨z, hz, hbound⟩ := hc
      refine ⟨z, hz, fun ε hε => (hbound ε hε).mono fun n hn => hn.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hnonneg : 0 ≤ lam (r (j i)) := ha.trans (labelPacking he hP hs hL (hpos _ (hj i)).2).2
      exact hmono hnonneg (labelCost_zero e)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have ht' := hsub i ht
      exact hmono (hsort t ht' (j i) (hj i) (Finset.mem_Icc.mp ht).2)
        (labelCost_of_leastScale hP.le_atTop hL (hpos t ht').2)
  linarith [one_le_of_halfSupportRankLabelCosts hP b hb T A j (fun i => lam (r (j i)))
    hT₀ hT hzero hcard hrank hC htail hcost]

/-- **Profile packing by rank.** Apply packing and the half-support word test to the sorted
label profile. The class-specific repeat and pair tests use the actual target divisors. -/
theorem profileLabelMass_le_rankEnvelope {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a a₀ s C : ℝ} {e ν Q : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} {b : ZMod e}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s e μ lam) (hs : 0 ≤ s)
    (ha : a₀ ≤ a) (ha₀s : a₀ ≤ s) (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hC : 0 ≤ C) (htail : ∀ c ∈ T, LabelTail l S e c C)
    (r : ℕ → ZMod e) (hpos : ∀ j ∈ Finset.Icc 1 ν, r j ≠ 0 ∧ 0 < μ (r j))
    (hinj : Set.InjOn r (Finset.Icc 1 ν))
    (hexhaust : ∀ q, q ≠ 0 → 0 < μ q → ∃ j ∈ Finset.Icc 1 ν, r j = q)
    (hsort : ∀ j ∈ Finset.Icc 1 ν, ∀ j' ∈ Finset.Icc 1 ν, j ≤ j' → lam (r j) ≤ lam (r j'))
    (hQ : ν + 1 ≤ Q) (arity : ℕ → ℕ)
    (hrepeat : ∀ j ∈ Finset.Icc 1 (unpairedRankCount ν Q), 0 < arity j →
      ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 → halfSupportRank e d ≤ arity j * (j * d / e))
    (hpair : ∀ j ∈ Finset.Icc 1 ν, ∀ j' ∈ Finset.Icc 1 ν, j + j' = Q →
      ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 → halfSupportRank e d ≤ j * d / e + j' * d / e) :
    (e : ℝ) * P s ≤ s - a₀ + ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
      (s - max a₀ ((1 - C) / (arity j : ℝ))) +
        ((ν - unpairedRankCount ν Q : ℕ) : ℝ) * (s - max a₀ ((1 - C) / 2)) := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have ha' : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hmass := profileLabelMass_le_packing hP hL hs ha ha₀s r hpos hinj hexhaust
  have hscale (j : ℕ) (hj : j ∈ Finset.Icc 1 ν) : a ≤ lam (r j) :=
    (labelPacking he hP hs hL (hpos j hj).2).2
  have hword {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ Finset.Icc 1 ν)
      (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
        halfSupportRank e d ≤ ∑ i, j i * d / e) : 1 - C ≤ ∑ i, lam (r (j i)) :=
    one_sub_tail_le_rankLabelScales hP hL hs hb T hT₀ hT hC htail r hpos hinj hsort j hj hrank
  refine labelMass_le_rankEnvelope (fun j => lam (r j)) (fun j => (1 - C) / (arity j : ℝ))
    hQ (fun j hj => ha.trans (hscale j hj)) ?_ ?_ hmass
  · intro j hj
    have hj' : j ∈ Finset.Icc 1 ν := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)⟩
    by_cases hk : 0 < arity j
    · have hbudget := hword (fun _ : Fin (arity j) => j) (fun _ => hj') (fun d hd hde hdb => by
        simpa using hrepeat j hj hk d hd hde hdb)
      apply (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr
      simpa [nsmul_eq_mul, mul_comm] using hbudget
    · simp only [Nat.eq_zero_of_not_pos hk, Nat.cast_zero, div_zero]
      exact ha'.trans (hscale j hj')
  · intro j hj j' hj' hjj'
    have hr : ∀ i : Fin 2, ![j, j'] i ∈ Finset.Icc 1 ν := by intro i; fin_cases i <;> assumption
    have hbudget := hword ![j, j'] hr (fun d hd hde hdb => by
      simpa [Fin.sum_univ_two] using hpair j hj j' hj' hjj' d hd hde hdb)
    simpa [Fin.sum_univ_two] using hbudget

end Erdos361
