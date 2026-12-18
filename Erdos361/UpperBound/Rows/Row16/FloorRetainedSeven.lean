module

public import Erdos361.UpperBound.Rows.Row16.G15RetainedNine
import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The late retained-prefix bound from an order-seven conductor -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

private theorem word_zero_reflection {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e h : ℕ} {b : ZMod e} {μ lam : ZMod e → ℝ} {r : Fin h → ZMod e}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (he : 0 < e) (hs : 0 ≤ s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hmass : ∀ i, 0 < μ (r i)) (hr : ∑ i, r i = b) :
    μ 0 ≤ max ((1 - ∑ i, lam (r i)) / 2) (s - (1 - ∑ i, lam (r i)) / 2) := by
  classical
  choose m hm hlim using fun i => hL.least (r i) (hmass i)
  let v : ℕ → ℤ := fun n => (n : ℤ) - ∑ i, (m i n : ℤ)
  apply Row17.zeroClass_reflection hP.le_atTop he hs hL (v := v)
  · filter_upwards [eventually_all.2 hm, hb, hP.omits] with n hmn hbn hn
    have hmem (i : Fin h) := (mem_labelMembers.mp (hmn i).1).2.2
    have hw : (∑ i, m i n) ∈ S n := (S n).sum_mem fun i _ => (hmem i).1
    refine ⟨?_, ?_⟩
    · simpa [v] using not_memInt_sub hn hw
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [v, Int.cast_sub, Int.cast_natCast, Int.cast_sum]
      rw [hbn, Finset.sum_congr rfl (fun i _ => (hmem i).2), hr, sub_self]
  · have ht : Tendsto (fun n : ℕ => ∑ i, (m i n : ℝ) / n) U (𝓝 (∑ i, lam (r i))) :=
      tendsto_finsetSum _ fun i _ => hlim i
    refine (tendsto_const_nhds.sub ht).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [v, sub_div, div_self hn', Finset.sum_div]

private theorem normalized_seven_support (E : Finset (ZMod 7))
    (h0 : 0 ∉ E) (hp : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, x + y ≠ (1 : ZMod 7)) :
    E ⊆ {2, 3} ∨ E ⊆ {2, 5} ∨ E ⊆ {6, 3} ∨ E ⊆ {6, 5} := by
  have hexact : ∀ E : Finset (ZMod 7), 0 ∉ E →
      (∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, x + y ≠ (1 : ZMod 7)) →
      E ⊆ {2, 3} ∨ E ⊆ {2, 5} ∨ E ⊆ {6, 3} ∨ E ⊆ {6, 5} := by decide +kernel
  exact hexact E h0 hp

/-- The order-seven conductor at height `4/35` forces the late cutoff ramp.
Pair omission leaves four pairs of companions. The residual of each relevant
target word reflects inside the zero label and pays for the remaining width. -/
theorem floor_retained_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60)
    (htail : LabelTail U S 7 0 (4 / 35)) : P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  let _ : NeZero (7 : ℕ) := ⟨by decide⟩
  have hs : 0 ≤ s := by linarith only [hs₀]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  have hb₀ : b ≠ 0 := by
    obtain ⟨n, hn, hno⟩ := (hb.and (r40_target_ne_zero_of_tail hP (by norm_num) htail)).exists
    rwa [hn] at hno
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
  let w (r : ZMod 7) := lam (b * r)
  let M (r : ZMod 7) := μ (b * r)
  let E := Finset.univ.filter fun r : ZMod 7 => r ≠ 0 ∧ 0 < M r
  have hzero := (labelMass_le_width (by decide : 0 < 7) hP hs hL 0).trans
    (max_le hs (sub_le_self _ ha))
  have hM₀ : M 0 = μ 0 := by simp [M]
  have hpacking {r : ZMod 7} (h : 0 < M r) : w r + M r ≤ s ∧ a ≤ w r :=
    labelPacking (by decide : 0 < 7) hP hs hL h
  have hcost {r : ZMod 7} (h : 0 < M r) : LabelCost U S 7 (b * r) (w r) :=
    labelCost_of_leastScale hP.le_atTop hL h
  let v (r : ZMod 7) := if r = 0 then 0 else w r
  have hslot (r : ZMod 7) (hr : r ∈ insert 0 E) : v r ≤ s ∧ LabelCost U S 7 (b * r) (v r) := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa [v] using And.intro hs (labelCost_zero 7 (l := U) (S := S))
    · obtain ⟨hr0, hpos⟩ := (Finset.mem_filter.mp hr).2
      simp only [v, ite_eq_right hr0]
      exact ⟨by linarith only [(hpacking hpos).1, hpos], hcost hpos⟩
  have hpair : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, x + y ≠ (1 : ZMod 7) := by
    intro x hx y hy hxy
    have hB := g15_word_budget hP hb (by norm_num : (0 : ℝ) ≤ 4 / 35) htail
      ![b*x, b*y] ![v x, v y] (by
        intro i
        fin_cases i
        · exact (hslot x hx).2
        · exact (hslot y hy).2)
      (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← mul_add, hxy, mul_one])
    simp [Fin.sum_univ_two] at hB
    linarith only [hB, (hslot x hx).1, (hslot y hy).1, hs₁]
  have hword {k : ℕ} (r : Fin k → ZMod 7) (hpos : ∀ i, 0 < M (r i))
      (hHit : ∑ i, r i = 1) :
      1 - 4 / 35 ≤ ∑ i, w (r i) ∧
      μ 0 ≤ max ((1 - ∑ i, w (r i)) / 2) (s - (1 - ∑ i, w (r i)) / 2) := by
    have hword : ∑ i, b * r i = b := by rw [← Finset.mul_sum, hHit, mul_one]
    exact ⟨g15_word_budget hP hb (by norm_num) htail (fun i => b * r i) _ (fun i => hcost (hpos i)) hword,
      word_zero_reflection (r := fun i => b * r i) hP hL (by decide) hs hb hpos hword⟩
  have hrepeat {r : ZMod 7} {h : ℕ} (hpos : 0 < M r) (hh : h • r = 1) :
      1 - 4 / 35 ≤ (h : ℝ) * w r ∧
      μ 0 ≤ max ((1 - (h : ℝ) * w r) / 2) (s - (1 - (h : ℝ) * w r) / 2) := by
    simpa [nsmul_eq_mul] using hword (fun _ : Fin h => r) (fun _ => hpos) (by simpa using hh)
  have hReflection {W : ℝ} (h₀ : 1 - 4 / 35 ≤ W)
      (hZ : μ 0 ≤ max ((1 - W) / 2) (s - (1 - W) / 2)) : μ 0 ≤ s - (1 - W) / 2 := by
    rwa [max_eq_right (by linarith only [h₀, hs₀])] at hZ
  have hsingle {r : ZMod 7} (hh : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • r = 1) :
      μ 0 + M r ≤ 2 * s - 1 / 6 := by
    by_cases hp : 0 < M r
    · obtain ⟨h, h₀, h₁, hhit⟩ := hh
      have hR₀ : (3 : ℝ) ≤ h := by exact_mod_cast h₀
      have hR₁ : (h : ℝ) ≤ 6 := by exact_mod_cast h₁
      have hR : (0 : ℝ) < h := by linarith only [hR₀]
      obtain ⟨hB, hZ⟩ := hrepeat hp hhit
      have hrec := one_div_le_one_div_of_le hR hR₁
      have hP1 := (hpacking hp).1
      by_cases hw : (h : ℝ) * w r ≤ 1
      · have hN := hReflection hB hZ
        have hPay : 1 / (h : ℝ) ≤ w r + (1 - (h : ℝ) * w r) / 2 := by
          apply (div_le_iff₀ hR).mpr
          nlinarith only [mul_nonneg (show (0 : ℝ) ≤ h - 2 by linarith only [hR₀]) (sub_nonneg.mpr hw)]
        linarith only [hN, hPay, hP1, hrec]
      · have hPay : 1 / (h : ℝ) ≤ w r := (div_le_iff₀ hR).mpr (by linarith only [le_of_not_ge hw])
        linarith only [hzero, hPay, hP1, hrec]
    · linarith only [hzero, le_of_not_gt hp, hs₀]
  have hMass {r t : ZMod 7} (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t)
      (hE : E ⊆ {r, t}) : 7 * P s = μ 0 + M r + M t := by
    have hsum := sum_labelMass hP.toIsProfile hL
    have heq : (∑ r : ZMod 7, M r) = ∑ r : ZMod 7, μ r :=
      Equiv.sum_comp (Equiv.mulLeft₀ b hb₀) μ
    rw [← heq] at hsum
    have ht' : t ∉ ({0, r} : Finset (ZMod 7)) := by simp [ht, hne.symm]
    have hr' : r ∉ ({0} : Finset (ZMod 7)) := by simp [hr]
    have hsum' : (∑ x : ZMod 7, M x) = ∑ x ∈ ({t, r, 0} : Finset (ZMod 7)), M x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx0 : x ≠ 0 := by
        intro h
        exact hx (by simp [h])
      have hxg : ¬ 0 < M x := by
        intro h
        have hm := hE (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, h⟩)
        rcases Finset.mem_insert.mp hm with rfl | ht₁
        · exact hx (by simp)
        · have ht₂ := Finset.mem_singleton.mp ht₁
          subst x
          exact hx (by simp)
      exact le_antisymm (le_of_not_gt hxg) (labelMass_nonneg hL _)
    rw [hsum', Finset.sum_insert (by simpa [Finset.pair_comm] using ht'), Finset.sum_insert hr',
      Finset.sum_singleton, hM₀] at hsum
    change M t + (M r + μ 0) = 7 * P s at hsum
    linarith only [hsum]
  have hBoth {r t : ZMod 7} (hr : 0 < M r) (ht : 0 < M t)
      (hHit : r + t + t = 1) : μ 0 + M r + M t ≤ 2 * s - 1 / 6 := by
    obtain ⟨hB, hZ⟩ := hword ![r,t,t] (by intro i; fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_succ, add_assoc] using hHit)
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero] at hB hZ
    have hN := hReflection hB hZ
    linarith only [hN, (hpacking hr).1, (hpacking ht).1, hs₁, ha.trans (hpacking hr).2]
  have hFinish {r t : ZMod 7} (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t) (hE : E ⊆ {r,t})
      (hrHit : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • r = 1)
      (htHit : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • t = 1)
      (hBoth : 0 < M r → 0 < M t → μ 0 + M r + M t ≤ 2*s-1/6) :
      P s ≤ (2*s-1/6)/7 := by
    have hsum := hMass hr ht hne hE
    by_cases hR : 0 < M r
    · by_cases hT : 0 < M t
      · linarith only [hsum, hBoth hR hT]
      · linarith only [hsum, hsingle hrHit, le_of_not_gt hT]
    · linarith only [hsum, hsingle htHit, le_of_not_gt hR]
  have h2 : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • (2 : ZMod 7) = 1 := ⟨4, by decide, by decide, by decide +kernel⟩
  have h3 : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • (3 : ZMod 7) = 1 := ⟨5, by decide, by decide, by decide +kernel⟩
  have h5 : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • (5 : ZMod 7) = 1 := ⟨3, by decide, by decide, by decide +kernel⟩
  have h6 : ∃ h : ℕ, 3 ≤ h ∧ h ≤ 6 ∧ h • (6 : ZMod 7) = 1 := ⟨6, by decide, by decide, by decide +kernel⟩
  rcases normalized_seven_support E (by simp [E]) hpair with h | h | h | h
  · exact hFinish (by decide) (by decide) (by decide) h h2 h3
      (fun hr ht => hBoth hr ht (by decide +kernel))
  · apply hFinish (by decide) (by decide) (by decide) h h2 h5
    intro hr ht
    have hR := (hrepeat (h := 4) hr (by decide +kernel)).1
    have hT := (hrepeat (h := 3) ht (by decide +kernel)).1
    norm_num at hR hT
    linarith only [hzero, (hpacking hr).1, (hpacking ht).1, hR, hT, hs₁]
  · exact hFinish (by decide) (by decide) (by decide) h h6 h3
      (fun hr ht => by linarith only [hBoth ht hr (by decide +kernel)])
  · apply hFinish (by decide) (by decide) (by decide) h h6 h5
    intro hr ht
    obtain ⟨hR, hZR⟩ := hrepeat (h := 6) hr (by decide +kernel)
    obtain ⟨hT, hZT⟩ := hrepeat (h := 3) ht (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at hR hZR hT hZT
    by_cases horder : w 5 / 2 ≤ w 6
    · have hN := hReflection (by linarith only [hT]) hZT
      linarith only [hN, (hpacking hr).1, (hpacking ht).1, horder, hs₁]
    · have hN := hReflection (by linarith only [hR]) hZR
      linarith only [hN, (hpacking hr).1, (hpacking ht).1, le_of_not_ge horder, hs₁]

end Erdos361.Row16
