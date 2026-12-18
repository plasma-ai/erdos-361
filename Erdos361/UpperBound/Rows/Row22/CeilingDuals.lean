module

public import Erdos361.Certificates.T7Ceilings.Rows
import Erdos361.Certificates.T7Ceilings.Sound
import Erdos361.Certificates.T7Ceilings.Supports8
import Erdos361.Certificates.T7Ceilings.Supports9
import Erdos361.Certificates.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Order-eight and order-nine conductor duals at the right endpoint of row 22 -/

@[expose] public section

namespace Erdos361.Row22

open Certificates (sum_le_of_dual_finset)
open Certificates.T7Ceilings
open Certificates.T7CapOrders (labels natCast_mem_of_mem_labels toFinset_labels
  sum_map_eq_sum_count word sum_word)

/-- The conductor rows weakened to the cutoff 27/70 and minimum scale zero. -/
structure TopRows (e : ℕ) (b : ZMod e) (μ : ZMod e → ℝ) : Prop where
  empty : μ b = 0
  pack : ∀ r, μ r ≤ 27 / 70
  tail : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
    ∑ i, w i = b → ∑ i, μ (w i) ≤ k * (27 / 70) - 1 + 7 / 20
  zero : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
    ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ 27 / 70 + max 0 ((k : ℝ) * (27 / 70) - 1)

private def topRhs : Family → ℕ → ℕ
  | .pack, _ => 54
  | .tail, k => 54 * k + 49 - 140
  | .zero, k => 54 + (54 * k - 140)

private def topCost : List Row → ℕ
  | [] => 0
  | r :: rs => r.weight * topRhs r.family r.word.length + topCost rs

private def topBranchOK (e b : ℕ) : Branch → Bool
  | .dual Q scale rows =>
    Nat.blt 0 scale && rows.all (Kernel.rowOK e b Q) &&
      (0 :: Q).all (fun t => Nat.ble scale (Kernel.load t rows)) &&
      Nat.ble (12 * topCost rows) (140 * (e * scale))
  | .reject _ _ => false

private theorem le_topRhs_tail (k : ℕ) :
    (k : ℝ) * (27 / 70) - 1 + 7 / 20 ≤ (topRhs .tail k : ℝ) / 140 := by
  have h : 54 * k + 49 ≤ topRhs .tail k + 140 := by
    change 54 * k + 49 ≤ (54 * k + 49 - 140) + 140
    omega
  have h' : 54 * (k : ℝ) + 49 ≤ topRhs .tail k + 140 := by exact_mod_cast h
  linarith

set_option maxRecDepth 8192 in
private theorem topRhs_zero (k : ℕ) :
    (topRhs .zero k : ℝ) / 140 = 27 / 70 + max 0 ((k : ℝ) * (27 / 70) - 1) := by
  change ((54 + (54 * k - 140) : ℕ) : ℝ) / 140 =
    27 / 70 + max 0 ((k : ℝ) * (27 / 70) - 1)
  by_cases h : 140 ≤ 54 * k
  · have h' : (140 : ℝ) ≤ 54 * (k : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
    have hn : 0 ≤ (k : ℝ) * (27 / 70) - 1 := by linarith
    rw [Nat.cast_add, Nat.cast_sub h, max_eq_right hn]
    push_cast
    ring
  · have h' : 54 * k ≤ 140 := by omega
    have h'' : 54 * (k : ℝ) ≤ 140 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h'
    have hn : (k : ℝ) * (27 / 70) - 1 ≤ 0 := by linarith
    rw [Nat.sub_eq_zero_of_le h', max_eq_left hn]
    norm_num

private theorem topCost_div (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) *
      ((topRhs r.family r.word.length : ℝ) / 140)).sum =
      (topCost rows : ℝ) / (140 * scale) := by
  induction rows with
  | nil => simp [topCost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, topCost]
    push_cast
    ring

variable {e : ℕ} [NeZero e]

private theorem row_sound_at_top {bn : ℕ} {μ : ZMod e → ℝ} (hrows : TopRows e bn μ) {r : Row}
    (hr : Kernel.rowOK e bn (labels (positiveLabels μ)) r = true) :
    ∑ t ∈ (0 :: labels (positiveLabels μ)).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      (topRhs r.family r.word.length : ℝ) / 140 := by
  obtain ⟨family, w, weight⟩ := r
  set Q := labels (positiveLabels μ) with hQ
  -- A word over the labels of the support has its masses as a sum over `0 :: Π`.
  have hsum : (∀ x ∈ w, x ∈ Q) →
      ∑ t ∈ (0 :: Q).toFinset, (w.count t : ℝ) * μ t = ∑ i, μ (word w i) := fun h => by
    rw [sum_word, sum_map_eq_sum_count (L := (0 :: Q).toFinset) fun x hx => by simp [h x hx]]
  cases family with
  | pack =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true,
      Certificates.T7CapOrders.Kernel.mem_iff] at hr
    obtain ⟨hlen, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := hmem u (List.mem_singleton_self u)
    have hP := hrows.pack (u : ZMod e)
    simp only [Kernel.coeff, Certificates.T7CapOrders.Kernel.count_eq]
    rw [← sum_map_eq_sum_count (L := (0 :: Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu]
    show _ ≤ ((54 : ℕ) : ℝ) / 140
    norm_num at hP ⊢
    linarith
  | tail =>
    simp only [Kernel.rowOK] at hr
    obtain ⟨h1, -, hw, hb⟩ := of_wordOK hr
    simp only [Kernel.coeff, Certificates.T7CapOrders.Kernel.count_eq]
    rw [hsum hw]
    exact (hrows.tail _ _ (by omega) (word_positive hw) hb).trans (le_topRhs_tail _)
  | zero =>
    simp only [Kernel.rowOK] at hr
    obtain ⟨h1, -, hw, hb⟩ := of_wordOK hr
    simp only [Kernel.coeff, Certificates.T7CapOrders.Kernel.count_eq, Nat.add_eq, Nat.cast_add,
      add_mul, Finset.sum_add_distrib]
    rw [hsum hw, topRhs_zero]
    have h0 : ∑ t ∈ (0 :: Q).toFinset, (((bif t.beq 0 then 1 else 0 : ℕ) : ℝ) * μ t) = μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by
        have hfalse : t.beq 0 = false := Bool.eq_false_iff.mpr fun h => ht (beq_iff_eq.mp h)
        simp [hfalse]]
      simp
    rw [h0]
    linarith [hrows.zero _ _ (by omega) (word_positive hw) hb]

private theorem topBranch_sound {bn : ℕ} {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hrows : TopRows e bn μ) {br : Branch} (hbr : topBranchOK e bn br = true)
    (hlabels : br.labels = labels (positiveLabels μ)) :
    μ 0 + ∑ r ∈ positiveLabels μ, μ r ≤ e / 12 := by
  classical
  cases br with
  | reject Q w => simp [topBranchOK] at hbr
  | dual Q scale rows =>
    simp only [topBranchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hbr
    obtain ⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, hcost⟩ := hbr
    rw [Branch.labels] at hlabels
    subst hlabels
    -- The objective is the total mass of the variables `0 :: Π`.
    have hobj : μ 0 + ∑ r ∈ positiveLabels μ, μ r =
        ∑ t ∈ (0 :: labels (positiveLabels μ)).toFinset, μ (t : ZMod e) := by
      have h0 : (0 : ℕ) ∉ (labels (positiveLabels μ)).toFinset := fun h =>
        (mem_positiveLabels.mp (natCast_mem_of_mem_labels (List.mem_toFinset.mp h))).1
          Nat.cast_zero
      rw [List.toFinset_cons, Finset.sum_insert h0, toFinset_labels,
        Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
      simp only [ZMod.natCast_zmod_val]
    have hscale' : (0 : ℝ) < scale := by exact_mod_cast hscale
    have hdual : ∑ t ∈ (0 :: labels (positiveLabels μ)).toFinset, μ (t : ZMod e) ≤
        (rows.map fun r =>
          ((r.weight : ℝ) / scale) * ((topRhs r.family r.word.length : ℝ) / 140)).sum :=
      sum_le_of_dual_finset rows _ (fun r => (r.weight : ℝ) / scale)
        (fun r t => (Kernel.coeff r t : ℝ))
        (fun r => (topRhs r.family r.word.length : ℝ) / 140)
        (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
        (fun r hr => row_sound_at_top hrows (hrowsOK r hr)) fun t ht => by
          rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
          exact_mod_cast hloads t (List.mem_toFinset.mp ht)
    rw [topCost_div] at hdual
    have hcost' : 12 * (topCost rows : ℝ) ≤ 140 * (e * scale) := by exact_mod_cast hcost
    rw [hobj]
    refine hdual.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hcost']

private theorem topBound_of_index {bn cn : ℕ} {branches : List Branch}
    (hok : indexOK e bn cn branches = true) (htop : branches.all (topBranchOK e bn) = true)
    {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hrows : TopRows e bn μ) : ∑ r, μ r ≤ e / 12 := by
  simp only [indexOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlist, -⟩ := hok
  have hmem : labels (positiveLabels μ) ∈ branches.map Branch.labels :=
    hlist ▸ labels_mem_allowed hrows.empty
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  rw [sum_eq_positiveLabels hμ]
  exact topBranch_sound hμ hrows (List.all_eq_true.mp htop br hbr) hlabels

/-- The existing order-eight support duals give the bound at the right endpoint. -/
theorem top_bound_eight {μ : ZMod 8 → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hrows : TopRows 8 4 μ) :
    ∑ r, μ r ≤ 8 / 12 :=
  topBound_of_index supports8_ok (by decide +kernel) hμ hrows

/-- The existing order-nine support duals give the bound at the right endpoint. -/
theorem top_bound_nine {μ : ZMod 9 → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hrows : TopRows 9 3 μ) :
    ∑ r, μ r ≤ 9 / 12 :=
  topBound_of_index supports9_ok (by decide +kernel) hμ hrows

end Erdos361.Row22
