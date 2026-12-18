module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.ConductorBounds
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import all Erdos361.Exact.FinalModElevenPrime

/-! # Equality at the prime conductor bounds on the first ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}


private theorem fifths_bridge_thirteen_rank {J : ℕ} (hJ : J = 5) (v : Fin J → ℝ)
    (hrank : ∀ m : ℕ, 1 ≤ m → ∀ j : Fin m → Fin J,
      12 ≤ ∑ i, ((j i).val + 1) → 1 ≤ ∑ i, v (j i))
    (hsum : ∑ i, v i ≤ 5 / 4) : ∃ i, v i ≤ 1 / 12 := by
  subst J
  have h₂ := hrank 6 (by decide) (fun _ => 1) (by decide)
  have h₃ := hrank 4 (by decide) (fun _ => 2) (by decide)
  have h₄ := hrank 3 (by decide) (fun _ => 3) (by decide)
  have h₅ := hrank 3 (by decide) ![4, 4, 1] (by decide)
  norm_num [Fin.sum_univ_three, Fin.sum_univ_succ] at h₂ h₃ h₄ h₅ hsum
  exact ⟨0, by linarith⟩

private theorem fifths_bridge_eleven_receiver (hP : StandingProfile U S P a)
    {μ lam : ZMod 11 → ℝ} (hL : LabelProfile U S s 11 μ lam)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    {b : ZMod 11} (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : LabelTail U S 11 0 (1 - 2 * s))
    (hword : ∀ (k : ℕ) (r : Fin k → ZMod 11), (∑ i, r i) = b →
      1 ≤ ∑ i, primeConductorCost s (s - μ 0) μ (r i))
    {r : ZMod 11} (hr : r ≠ 0) (hpos : 0 < μ r)
    (hcheap : primeConductorCost s (s - μ 0) μ r ≤ 1 / 10) : μ 0 = s := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let k := (b / r).val
  have hsum : ∑ _ : Fin k, r = b := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (k : ZMod 11) = b / r from ZMod.natCast_zmod_val _, div_mul_cancel₀ _ hr]
  have hw := hword k (fun _ => r) hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  have hk : k = 10 := by
    have h₁ : (10 : ℝ) ≤ k := by
      linarith [mul_le_mul_of_nonneg_left hcheap (Nat.cast_nonneg (α := ℝ) k)]
    exact le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt _)) (by exact_mod_cast h₁)
  rw [hk] at hsum
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hpack := labelPacking (by decide : 0 < 11) hP (by linarith) hL hpos
  have hl := labelTail_add_labelCost (by linarith) htail
    (labelCost_of_leastScale hP.le_atTop hL hpos)
  rw [zero_add] at hl
  have hc : LabelCost U S 11 (b - ∑ _ : Fin 10, r) 0 := by
    rw [hsum, sub_self]
    exact labelCost_zero 11
  have hrec := labelReceiverRow Shared.sumsetGrowth hP hL (by linarith) (by decide) hb
    (by decide : 2 ≤ 10) (fun _ => r) (fun _ => hpos) (by norm_num) hc hl le_rfl
  have hub : μ 0 ≤ s := (labelMass_le_width (by decide) hP (by linarith) hL 0).trans
    (max_le (by linarith) (by linarith))
  simp only [primeConductorCost, hr, hpos, ↓reduceIte] at hcheap
  rw [div_le_iff₀ (by linarith [labelMass_nonneg hL 0])] at hcheap
  norm_num at hrec
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hrec
  linarith

private theorem fifths_bridge_thirteen_receiver (hP : StandingProfile U S P a)
    {μ lam : ZMod 13 → ℝ} (hL : LabelProfile U S s 13 μ lam)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    {b : ZMod 13} (hb : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b)
    (htail : LabelTail U S 13 0 (1 - 2 * s))
    (hword : ∀ (k : ℕ) (r : Fin k → ZMod 13), (∑ i, r i) = b →
      1 ≤ ∑ i, primeConductorCost s (s - μ 0) μ (r i))
    {r : ZMod 13} (hr : r ≠ 0) (hpos : 0 < μ r)
    (hcheap : primeConductorCost s (s - μ 0) μ r ≤ 1 / 12) : μ 0 = s := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let k := (b / r).val
  have hsum : ∑ _ : Fin k, r = b := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (k : ZMod 13) = b / r from ZMod.natCast_zmod_val _, div_mul_cancel₀ _ hr]
  have hw := hword k (fun _ => r) hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  have hk : k = 12 := by
    have h₁ : (12 : ℝ) ≤ k := by
      linarith [mul_le_mul_of_nonneg_left hcheap (Nat.cast_nonneg (α := ℝ) k)]
    exact le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt _)) (by exact_mod_cast h₁)
  rw [hk] at hsum
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hpack := labelPacking (by decide : 0 < 13) hP (by linarith) hL hpos
  have hl := labelTail_add_labelCost (by linarith) htail
    (labelCost_of_leastScale hP.le_atTop hL hpos)
  rw [zero_add] at hl
  have hc : LabelCost U S 13 (b - ∑ _ : Fin 12, r) 0 := by
    rw [hsum, sub_self]
    exact labelCost_zero 13
  have hrec := labelReceiverRow Shared.sumsetGrowth hP hL (by linarith) (by decide) hb
    (by decide : 2 ≤ 12) (fun _ => r) (fun _ => hpos) (by norm_num) hc hl le_rfl
  have hub : μ 0 ≤ s := (labelMass_le_width (by decide) hP (by linarith) hL 0).trans
    (max_le (by linarith) (by linarith))
  simp only [primeConductorCost, hr, hpos, ↓reduceIte] at hcheap
  rw [div_le_iff₀ (by linarith [labelMass_nonneg hL 0])] at hcheap
  norm_num at hrec
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hrec
  linarith

set_option maxHeartbeats 1200000 in
theorem fifths_bridge_prime_bound (hP : StandingProfile U S P a)
    {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13)
    {μ lam : ZMod p → ℝ} (hL : LabelProfile U S s p μ lam)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (heq₁ : p = 11 → P s = (5 * s - 1) / 11)
    {C : ℝ} (hC : 0 ≤ C) (hc : C ≤ 1 - 2 * s)
    (h13 : p = 13 → ∃ c : ℝ, 0 < c ∧ C ≤ c ∧ c ≤ (3 - 4 * s) / 11 ∧
      6 * s - 5 / 4 + c / 4 ≤ 13 * P s)
    (ht : LabelTail U S p 0 C) :
    p = 11 ∧ μ 0 = s := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have htail : LabelTail U S p 0 (1 - 2 * s) := by
    intro ε hε
    filter_upwards [ht ε hε] with n hn z hz hzC
    exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzC)
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  have hb₀ : b ≠ 0 := by
    rintro rfl
    linarith [one_le_of_labelTail_target hP hb htail]
  let w := s - μ 0
  let δ := primeConductorCost s w μ
  obtain ⟨⟨hw, hwC⟩, hδ, hword⟩ :=
    primeConductor_wordCost Shared.sumsetGrowth hP hL (Fact.out : p.Prime).pos (by linarith) hb hb₀
      hC (by linarith) hc ht
  have hδ0 : δ 0 = 0 := by simp [δ, primeConductorCost]
  change w ≤ C at hwC
  have hwC' : w ≤ 1 - 2 * s := hwC.trans hc
  change 0 ≤ w at hw
  have hden : 0 < 1 - w := by linarith
  let Q := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ 0 < μ r)
  have hnot₀ : 0 ∉ Q := by simp [Q]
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
  have hμ0 : μ 0 = s - w := by dsimp [w]; ring
  have hbound : Q.card ≤ p - 1 := by
    have hsub : Q ⊆ Finset.univ.erase 0 := fun q hq =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).2.1, Finset.mem_univ _⟩
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      ZMod.card] using Finset.card_le_card hsub
  have hlow := primeRankLower_certified hp hbound v hmono (fun i => hδ (r i)) hrank
  have hle := mul_le_mul_of_nonneg_left hlow hden.le
  have hmax : (p : ℝ) * P s ≤ μ 0 + Q.card * s -
      (1 - w) * (primeConductorRankBound p Q.card : ℝ) := by
    linarith only [htotal, hle]
  rcases hp with rfl | rfl
  · have heq := heq₁ rfl
    refine ⟨rfl, ?_⟩
    norm_num at htotal hmax
    have hJ : Q.card ≤ 4 := by
      by_contra! h
      let i : Fin Q.card := ⟨4, h⟩
      have hh := hrank 2 (by decide) (fun _ => i) (by simp [i])
      norm_num at hh
      have hi : r i ∈ Q := (E (σ i)).2
      have hpos := (Finset.mem_filter.mp hi).2.2
      have he : μ (r i) = s - (1 - w) * v i := hbalance _ hi
      linarith only [hpos, he, hwC', mul_le_mul_of_nonneg_left hh hden.le]
    have hfour : Q.card = 4 := by
      by_contra hne
      have hlt : Q.card ≤ 3 := by omega
      generalize Q.card = J at hmax hlt
      interval_cases J <;> norm_num [primeConductorRankBound] at hmax <;>
        linarith only [heq, hμ0, hmax, hs₀, hs₁, hw]
    have hv : ∑ i, v i ≤ 1 := by
      have hc : (Q.card : ℝ) = 4 := by exact_mod_cast hfour
      rw [hc] at htotal
      apply le_of_mul_le_mul_left _ hden
      linarith only [heq, hμ0, htotal]
    obtain ⟨i, hi⟩ := eleven_first_rank hfour v hrank hv
    obtain ⟨hr, hpos⟩ := (Finset.mem_filter.mp (E (σ i)).2).2
    exact fifths_bridge_eleven_receiver hP hL hs₀ hs₁ hb htail hword hr hpos hi
  · obtain ⟨c, hc₀, hc₁, hc₂, heq⟩ := h13 rfl
    have hw₁₃ := hwC.trans hc₁
    norm_num at htotal hmax
    have hfive : Q.card = 5 := by
      by_contra hne
      generalize Q.card = J at hmax hbound hne
      interval_cases J <;> norm_num [primeConductorRankBound] at hmax <;>
        first | omega | linarith only [heq, hμ0, hmax, hs₀, hs₁, hw, hw₁₃, hc₀, hc₂]
    have hv : ∑ i, v i ≤ 5 / 4 := by
      have hc' : (Q.card : ℝ) = 5 := by exact_mod_cast hfive
      rw [hc'] at htotal
      apply le_of_mul_le_mul_left _ hden
      linarith only [heq, hμ0, htotal, hw₁₃]
    obtain ⟨i, hi⟩ := fifths_bridge_thirteen_rank hfive v hrank hv
    obtain ⟨hr, hpos⟩ := (Finset.mem_filter.mp (E (σ i)).2).2
    have hfull := fifths_bridge_thirteen_receiver hP hL hs₀ hs₁ hb htail hword hr hpos hi
    rw [hfive] at hmax
    norm_num [primeConductorRankBound] at hmax
    linarith only [hμ0, heq, hmax, hfull, hc₀]

theorem fifths_bridge_prime (hP : StandingProfile U S P a)
    {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13)
    {μ lam : ZMod p → ℝ} (hL : LabelProfile U S s p μ lam)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (heq : P s = (5 * s - 1) / 11)
    {C : ℝ} (hC : 0 ≤ C) (hc : C ≤ 1 - 2 * s) (h13 : p = 13 → C ≤ (3 - 4 * s) / 11)
    (ht : LabelTail U S p 0 C) :
    p = 11 ∧ μ 0 = s := by
  apply fifths_bridge_prime_bound hP hp hL hs₀ hs₁ (fun _ => heq) hC hc _ ht
  exact fun h => ⟨(3 - 4 * s) / 11, by linarith, h13 h, le_rfl, by linarith⟩

end Erdos361.Reciprocal
