module

public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.ConductorBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime conductor rows and rank certificates -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

/-- The normalized vacancy cost of a positive-mass nonzero label. An unused nonzero label
has cost one, and the zero label has cost zero. -/
noncomputable def primeConductorCost {p : ℕ} (s w : ℝ) (μ : ZMod p → ℝ) (r : ZMod p) : ℝ := by
  classical
  exact if r = 0 then 0 else if 0 < μ r then (s - μ r) / (1 - w) else 1

/-- **Word costs.** Below the two-slot conductor ceiling the normalized vacancy is nonnegative,
and every word reaching the nonzero target label costs at least one. -/
theorem primeConductor_wordCost {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {p : ℕ} {μ lam : ZMod p → ℝ} {b : ZMod p}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a)
    (hL : LabelProfile l S s p μ lam) (hp : 0 < p) (hs₃ : 1 / 3 ≤ s)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod p) = b) (hb₀ : b ≠ 0)
    (hC : 0 ≤ C) (hCs : C ≤ s) (hC₂ : C ≤ 1 - 2 * s) (htail : LabelTail l S p 0 C) :
    let w := s - μ 0
    (0 ≤ w ∧ w ≤ C) ∧ (∀ r, 0 ≤ primeConductorCost s w μ r) ∧
      ∀ (k : ℕ) (r : Fin k → ZMod p), (∑ i, r i) = b → 1 ≤ ∑ i, primeConductorCost s w μ (r i) := by
  classical
  let w := s - μ 0
  let δ := primeConductorCost s w μ
  have hs : 0 ≤ s := by linarith
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hmass (r : ZMod p) : μ r ≤ s :=
    (labelMass_le_width hp hP hs hL r).trans (max_le hs (by linarith))
  have hw : 0 ≤ w := sub_nonneg.mpr (hmass 0)
  have hwC : w ≤ C := by
    have hwidth := labelTail_lowerWidth hP.le_atTop hL hp hC htail
    dsimp [w]
    linarith [(le_max_right 0 (s - C)).trans hwidth]
  have hden : 0 < 1 - w := by linarith
  have hδ0 : δ 0 = 0 := by simp [δ, primeConductorCost]
  have hδactive (r : ZMod p) (hr : r ≠ 0) (hμ : 0 < μ r) : δ r = (s - μ r) / (1 - w) := by
    simp [δ, primeConductorCost, hr, hμ]
  have hδinactive (r : ZMod p) (hr : r ≠ 0) (hμ : ¬ 0 < μ r) : δ r = 1 := by
    simp [δ, primeConductorCost, hr, hμ]
  have hδ (r : ZMod p) : 0 ≤ δ r := by
    by_cases hr : r = 0
    · simp [hr, hδ0]
    by_cases hμ : 0 < μ r
    · rw [hδactive r hr hμ]
      exact div_nonneg (sub_nonneg.mpr (hmass r)) hden.le
    · simp [hδinactive r hr hμ]
  refine ⟨⟨hw, hwC⟩, hδ, ?_⟩
  intro k r hsum
  by_cases hbad : ∃ i, r i ≠ 0 ∧ ¬ 0 < μ (r i)
  · obtain ⟨i, hi, hμ⟩ := hbad
    have hi' := Finset.single_le_sum (f := fun j => δ (r j)) (fun j _ => hδ (r j)) (Finset.mem_univ i)
    rwa [hδinactive _ hi hμ] at hi'
  -- Delete zero slots before using positive-mass label rows.
  let I := Finset.univ.filter (fun i => r i ≠ 0)
  let E := (I.equivFinOfCardEq rfl).symm
  let u (i : Fin I.card) := r (E i).1
  have hnonzero (i : Fin I.card) : u i ≠ 0 := (Finset.mem_filter.mp (E i).2).2
  have hpos (i : Fin I.card) : 0 < μ (u i) := by
    by_contra hμ
    exact hbad ⟨(E i).1, hnonzero i, hμ⟩
  have hrestrict {α : Type} [AddCommMonoid α] (f : ZMod p → α) (hf : f 0 = 0) :
      (∑ i, f (u i)) = ∑ i, f (r i) := by
    calc
      _ = ∑ i : I, f (r i.1) := Equiv.sum_comp E _
      _ = ∑ i ∈ I, f (r i) := Finset.sum_coe_sort I (fun i : Fin k => f (r i))
      _ = _ := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        have hzero : r i = 0 := by simpa [I] using hi
        rw [hzero, hf]
  have husum : (∑ i, u i) = b := (hrestrict (fun x : ZMod p => x) rfl).trans hsum
  have hI₁ : 1 ≤ I.card := by
    by_contra! hI
    have h := show I.card = 0 by omega
    have hempty : I = ∅ := Finset.card_eq_zero.mp h
    have hz : (∑ i ∈ I, r i) = b := by
      exact ((Finset.sum_coe_sort I (fun i => r i)).symm.trans ((Equiv.sum_comp E
        (fun i : I => r i.1)).symm.trans husum))
    exact hb₀ (by simpa [hempty] using hz.symm)
  have hI₃ : 3 ≤ I.card := by
    by_contra! hI
    have htail' : LabelTail l S p (b - ∑ i, u i) C := by simpa only [husum, sub_self] using htail
    have hshort := labelTailRow hP hL hs hp hb u hpos hC htail'
    have htwo : (I.card : ℝ) ≤ 2 := by exact_mod_cast (show I.card ≤ 2 by omega)
    have hsumμ : 0 < ∑ i, μ (u i) :=
      Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith only [hshort, hC₂, hsumμ, mul_le_mul_of_nonneg_right htwo hs]
  have hcost : LabelCost l S p (b - ∑ i, u i) 0 := by
    simpa only [husum, sub_self] using labelCost_zero (l := l) (S := S) p
  have hdef := labelDeficitRow hGrowth hP hL hs hp hb hI₁ u hpos (by norm_num) hcost htail
  have hI₃' : (3 : ℝ) ≤ I.card := by exact_mod_cast hI₃
  have hbudget : 0 ≤ (I.card : ℝ) * s - 1 := by
    linarith only [mul_le_mul_of_nonneg_right hI₃' hs, hs₃]
  simp only [add_zero, max_eq_left (sub_nonpos.mpr hCs), max_eq_right hbudget] at hdef
  have hsumδ : (∑ i, δ (u i)) * (1 - w) = (I.card : ℝ) * s - ∑ i, μ (u i) := by
    simp_rw [hδactive _ (hnonzero _) (hpos _)]
    rw [← Finset.sum_div, div_mul_cancel₀ _ hden.ne', Finset.sum_sub_distrib]
    simp
  have hsumδ' : 1 ≤ ∑ i, δ (u i) := by
    apply (le_of_mul_le_mul_right · hden)
    rw [one_mul, hsumδ]
    dsimp [w]
    linarith only [hdef]
  rw [← hrestrict δ hδ0]
  exact hsumδ'

/-- Rational dual weights on rank words and monotonicity comparisons for `J` ranks. -/
structure PrimeRankDualData (J : ℕ) where
  words : ℕ
  arity : Fin words → ℕ
  rank : (i : Fin words) → Fin (arity i) → Fin J
  wordWeight : Fin words → ℚ
  orderWeight : Fin J → Fin J → ℚ

/-- A prime-rank dual uses only nonnegative valid rows. Its combined coefficient on each rank
is at most one, and the weights of the rank-word rows sum to at least `bound`. -/
def PrimeRankDualValid {J : ℕ} (d : PrimeRankDualData J) (p : ℕ) (bound : ℚ) : Prop :=
  (∀ i, 1 ≤ d.arity i ∧ p - 1 ≤ ∑ j, ((d.rank i j).val + 1) ∧ 0 ≤ d.wordWeight i) ∧
  (∀ i j, 0 ≤ d.orderWeight i j ∧ (¬ i ≤ j → d.orderWeight i j = 0)) ∧
  (∀ j, (∑ i, d.wordWeight i * ((List.ofFn (d.rank i)).count j : ℚ)) +
    (∑ i, d.orderWeight i j) - (∑ i, d.orderWeight j i) ≤ 1) ∧
  bound ≤ ∑ i, d.wordWeight i

/-- A valid rational dual bounds every monotone nonnegative real vector that passes the rank
word tests. -/
theorem PrimeRankDualValid.le_sum {p J : ℕ} {d : PrimeRankDualData J} {bound : ℚ}
    (hd : PrimeRankDualValid d p bound) (v : Fin J → ℝ) (hv : Monotone v)
    (hv₀ : ∀ j, 0 ≤ v j)
    (hword : ∀ (m : ℕ), 1 ≤ m → ∀ r : Fin m → Fin J,
      p - 1 ≤ ∑ i, ((r i).val + 1) → 1 ≤ ∑ i, v (r i)) : (bound : ℝ) ≤ ∑ j, v j := by
  classical
  let W (i : Fin d.words) := (d.wordWeight i : ℝ)
  let O (i j : Fin J) := (d.orderWeight i j : ℝ)
  let R := ∑ i, W i * ∑ j, v (d.rank i j)
  let M := ∑ i, ∑ j, O i j * (v j - v i)
  have hcoeff : ∀ j, (∑ i, W i * ((List.ofFn (d.rank i)).count j : ℝ)) +
      (∑ i, O i j) - (∑ i, O j i) ≤ 1 := by
    intro j
    dsimp only [W, O]
    exact_mod_cast hd.2.2.1 j
  have hval : (bound : ℝ) ≤ ∑ i, W i := by
    dsimp only [W]
    exact_mod_cast hd.2.2.2
  have hR : (∑ i, W i) ≤ R := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hi, hr, hWi⟩ := hd.1 i
    have hWi' : 0 ≤ W i := by dsimp only [W]; exact_mod_cast hWi
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hword _ hi _ hr) hWi'
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    by_cases hij : i ≤ j
    · exact mul_nonneg (by dsimp only [O]; exact_mod_cast (hd.2.1 i j).1) (sub_nonneg.mpr (hv hij))
    · simp only [O, (hd.2.1 i j).2 hij, Rat.cast_zero, zero_mul, le_refl]
  have hcount (i : Fin d.words) : (∑ j, v (d.rank i j)) =
      ∑ j : Fin J, ((List.ofFn (d.rank i)).count j : ℝ) * v j := by
    rw [← List.sum_ofFn]
    change (List.ofFn (v ∘ d.rank i)).sum = _
    rw [← List.map_ofFn, Finset.sum_list_map_count]
    simp only [nsmul_eq_mul]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hnot : j ∉ List.ofFn (d.rank i) := by simpa using hj
    simp [List.count_eq_zero.mpr hnot]
  have hR' : R = ∑ j, (∑ i, W i * ((List.ofFn (d.rank i)).count j : ℝ)) * v j := by
    dsimp only [R]
    simp_rw [hcount, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
  have hM' : M = ∑ j, ((∑ i, O i j) - (∑ i, O j i)) * v j := by
    dsimp only [M]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap : (∑ i, ∑ j, O i j * v j) = ∑ j, ∑ i, O i j * v j := Finset.sum_comm
    rw [hswap, ← Finset.sum_sub_distrib]
    simp_rw [sub_mul, Finset.sum_mul]
  calc
    (bound : ℝ) ≤ R := hval.trans hR
    _ ≤ R + M := le_add_of_nonneg_right hM
    _ = ∑ j, ((∑ i, W i * ((List.ofFn (d.rank i)).count j : ℝ)) +
        (∑ i, O i j) - (∑ i, O j i)) * v j := by
      rw [hR', hM', ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j, 1 * v j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcoeff j) (hv₀ j)
    _ = _ := by simp

/-- The lower bound on every nonnegative monotone vector satisfying the rank-word rows. -/
def PrimeRankLower (p J : ℕ) (L : ℚ) : Prop :=
  ∀ v : Fin J → ℝ, Monotone v → (∀ j, 0 ≤ v j) →
    (∀ (m : ℕ), 1 ≤ m → ∀ r : Fin m → Fin J,
      p - 1 ≤ ∑ i, ((r i).val + 1) → 1 ≤ ∑ i, v (r i)) →
    (L : ℝ) ≤ ∑ j, v j

/-- **Prime conductor reduction.** Check the lower rank bound and the two endpoint inequalities
for each possible number of positive nonzero labels. -/
theorem profile_le_of_primeConductorRanks {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C B : ℝ} {p : ℕ} [Fact p.Prime] {μ lam : ZMod p → ℝ} {b : ZMod p}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a) (hL : LabelProfile l S s p μ lam)
    (hs : 1 / 3 ≤ s) (hb : ∀ᶠ n : ℕ in l, (n : ZMod p) = b) (hb₀ : b ≠ 0)
    (hC : 0 ≤ C) (hCs : C ≤ s) (hC₂ : C ≤ 1 - 2 * s) (htail : LabelTail l S p 0 C)
    (L : ℕ → ℚ) (hlower : ∀ J ≤ p - 1, PrimeRankLower p J (L J))
    (hcheck : ∀ J ≤ p - 1, max (((J : ℝ) + 1) * s - (L J : ℝ))
      (((J : ℝ) + 1) * s - (L J : ℝ) + ((L J : ℝ) - 1) * C) ≤ (p : ℝ) * B) : P s ≤ B := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ : NeZero p := ⟨hp.ne'⟩
  let w := s - μ 0
  let δ := primeConductorCost s w μ
  obtain ⟨⟨hw, hwC⟩, hδ, hword⟩ :=
    primeConductor_wordCost hGrowth hP hL hp hs hb hb₀ hC hCs hC₂ htail
  have hδ0 : δ 0 = 0 := by simp [δ, primeConductorCost]
  have hden : 0 < 1 - w := by
    change w ≤ C at hwC
    linarith
  let Q := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ 0 < μ r)
  have hnot₀ : 0 ∉ Q := by simp [Q]
  have hJ : Q.card ≤ p - 1 := by
    have hsub : Q ⊆ Finset.univ.erase 0 := by
      intro r hr
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hr).2.1, Finset.mem_univ _⟩
    have h := Finset.card_le_card hsub
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      ZMod.card] using h
  let E := (Q.equivFinOfCardEq rfl).symm
  let raw (i : Fin Q.card) := δ (E i).1
  let σ := Tuple.sort raw
  let r (i : Fin Q.card) := (E (σ i)).1
  let v (i : Fin Q.card) := δ (r i)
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
    have hcost (i : Fin m) (z : ZMod p) (hz : z ∈ A i) : δ z ≤ v (j i) := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hδ0]
        exact hδ _
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        exact hmono (Finset.mem_Iic.mp ht)
    exact one_le_cost_of_primeRankWord A b (fun i => (j i).val + 1) δ (fun i => v (j i))
      hm hzero hcard hj hcost (hword m)
  have hlow := hlower Q.card hJ v hmono (fun i => hδ (r i)) hrank
  have hsumδ : ∑ q ∈ Q, δ q = ∑ i, v i := by
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp (σ.trans E) (fun q : Q => δ q.1)).symm
  have hbalance (q : ZMod p) (hq : q ∈ Q) : μ q = s - (1 - w) * δ q := by
    obtain ⟨hq₀, hqpos⟩ := (Finset.mem_filter.mp hq).2
    simp only [δ, primeConductorCost, hq₀, hqpos, ↓reduceIte]
    rw [mul_comm (1 - w), div_mul_cancel₀ _ hden.ne']
    ring
  have hmassQ : (∑ q ∈ Q, μ q) = (Q.card : ℝ) * s - (1 - w) * ∑ i, v i := by
    rw [Finset.sum_congr rfl hbalance, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumδ]
    simp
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
  rw [sum_labelMass hP.toIsProfile hL, hmassQ] at htotal
  have hmass : (p : ℝ) * P s ≤ ((Q.card : ℝ) + 1) * s - (L Q.card : ℝ) + ((L Q.card : ℝ) - 1) * w := by
    have hlow' := mul_le_mul_of_nonneg_left hlow hden.le
    have hμ0 : μ 0 = s - w := by dsimp [w]; ring
    nlinarith only [htotal, hlow', hμ0]
  have hfinal := hmass.trans ((primeConductorEnvelope (J := Q.card) hw hwC).trans (hcheck Q.card hJ))
  exact le_of_mul_le_mul_left hfinal (Nat.cast_pos.mpr hp)

/-- A family of rational dual witnesses supplies the lower bounds for the prime conductor
reduction. -/
theorem profile_le_of_primeConductor {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C B : ℝ} {p : ℕ} [Fact p.Prime] {μ lam : ZMod p → ℝ} {b : ZMod p}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a) (hL : LabelProfile l S s p μ lam)
    (hs : 1 / 3 ≤ s) (hb : ∀ᶠ n : ℕ in l, (n : ZMod p) = b) (hb₀ : b ≠ 0)
    (hC : 0 ≤ C) (hCs : C ≤ s) (hC₂ : C ≤ 1 - 2 * s) (htail : LabelTail l S p 0 C)
    (L : ℕ → ℚ) (hdual : ∀ J ≤ p - 1, ∃ d : PrimeRankDualData J, PrimeRankDualValid d p (L J))
    (hcheck : ∀ J ≤ p - 1, max (((J : ℝ) + 1) * s - (L J : ℝ))
      (((J : ℝ) + 1) * s - (L J : ℝ) + ((L J : ℝ) - 1) * C) ≤ (p : ℝ) * B) : P s ≤ B :=
  profile_le_of_primeConductorRanks hGrowth hP hL hs hb hb₀ hC hCs hC₂ htail L
    (fun J hJ => (hdual J hJ).elim fun _ h => h.le_sum) hcheck

/-- The triangular rank lower bound used in `Cert6A`. -/
def primeConductorRankBound (p J : ℕ) : ℚ :=
  (J : ℚ) * ((J : ℚ) + 1) / (2 * ((p : ℚ) - 1))

/-- **Prime ceilings at `11/26`.** Combine the lower rank bounds and the endpoint comparisons at
orders eleven and thirteen with the physical conductor reduction. -/
theorem profile_le_of_original_primeConductorRanks {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13)
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile U S P a)
    (htail : LabelTail U S p 0 (if p = 11 then 2 / 13 else 12 / 91))
    (hlower : ∀ J ≤ p - 1, PrimeRankLower p J (primeConductorRankBound p J))
    (hcheck : ∀ J ≤ p - 1, let L := (primeConductorRankBound p J : ℝ)
      max (((J : ℝ) + 1) * (11 / 26) - L)
        (((J : ℝ) + 1) * (11 / 26) - L + (L - 1) * (if p = 11 then 2 / 13 else 12 / 91))
        ≤ (p : ℝ) * (if p = 11 then 29 / 286 else 37 / 364)) :
    P (11 / 26) ≤ if p = 11 then 29 / 286 else 37 / 364 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  have hb₀ : b ≠ 0 := by
    intro hb₀
    subst b
    have h := one_le_of_labelTail_target hP hb htail
    rcases hp with rfl | rfl <;> norm_num at h
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 11 / 26) (by norm_num) p
  have hC : (0 : ℝ) ≤ (if p = 11 then 2 / 13 else 12 / 91) := by
    rcases hp with rfl | rfl <;> norm_num
  have hCs : (if p = 11 then 2 / 13 else 12 / 91 : ℝ) ≤ 11 / 26 := by
    rcases hp with rfl | rfl <;> norm_num
  have hC₂ : (if p = 11 then 2 / 13 else 12 / 91 : ℝ) ≤ 1 - 2 * (11 / 26) := by
    rcases hp with rfl | rfl <;> norm_num
  exact profile_le_of_primeConductorRanks hGrowth hP hL (by norm_num) hb hb₀ hC hCs hC₂ htail
    (primeConductorRankBound p) hlower hcheck

/-- The prime conductor bounds at `11/26` from rational rank duals. -/
theorem profile_le_of_original_primeConductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13)
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile U S P a)
    (htail : LabelTail U S p 0 (if p = 11 then 2 / 13 else 12 / 91))
    (hdual : ∀ J ≤ p - 1, ∃ d : PrimeRankDualData J,
      PrimeRankDualValid d p (primeConductorRankBound p J)) :
    P (11 / 26) ≤ if p = 11 then 29 / 286 else 37 / 364 := by
  apply profile_le_of_original_primeConductorRanks hp hGrowth hP htail
    (fun J hJ => (hdual J hJ).elim fun _ h => h.le_sum)
  intro J hJ
  rcases hp with rfl | rfl
  all_goals
    interval_cases J <;> norm_num [primeConductorRankBound]

end Erdos361
