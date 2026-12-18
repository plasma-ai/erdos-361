module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Certificates.Dual
import Erdos361.Certificates.T7CapOrders.Blocks
import Erdos361.Certificates.T7CapOrders.Sound
import all Erdos361.Certificates.T7CapOrders.WideThirteen
import Erdos361.Certificates.T7Ceilings.Sound
import Erdos361.UpperBound.Rows.T7.DenseZero
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict cost of the order-thirteen receiver at the plateau endpoint -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Certificates.T7CapOrders

/-- The costs of all order-thirteen branches are strictly below the plateau. -/
private theorem wideThirteen_strict (C Q : Finset (ZMod 13)) (μ : ZMod 13 → ℝ) (h0 : 0 ∈ C)
    (hcard : 2 * C.card + 1 = 13) (hC : Disjoint C (C.image fun c => 12 - c))
    (hQ : Disjoint Q (C.image fun c => 12 - c)) (h0Q : 0 ∉ Q)
    (hμ : ∀ r, 0 ≤ μ r) (hrows : WideThirteenRows C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / 13 < 1 / 12 := by
  classical
  have hwide : blocks13.all (fun blk => blk.branches.all fun br =>
      Nat.blt (Kernel.wideCost br.rows) (Nat.mul 260 br.scale)) = true := by decide +kernel
  have hc : labels C ∈ blocks13.map Block.core := blocks13_cores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hc
  have hblk' := List.all_eq_true.mp blocks13_ok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  have hchecked := hbranches br hbr
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hchecked
  obtain ⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, -⟩ := hchecked
  rw [hlabels] at hrowsOK hloads
  have hcost := List.all_eq_true.mp (List.all_eq_true.mp hwide blk hblk) br hbr
  have hcost' : (Kernel.wideCost br.rows : ℝ) < 260 * br.scale := by
    exact_mod_cast Nat.blt_eq.mp hcost
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod 13) := by
    have hzero : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert hzero, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective 13 h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod 13) ≤ (br.rows.map fun r =>
      ((r.weight : ℝ) / br.scale) * ((Kernel.wideRhs r.family r.word.length : ℝ) / 240)).sum :=
    sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset (fun r => (r.weight : ℝ) / br.scale)
      (fun r t => (Kernel.coeff r t : ℝ))
      (fun r => (Kernel.wideRhs r.family r.word.length : ℝ) / 240)
      (fun t => μ (t : ZMod 13)) (fun t _ => hμ _) (fun r _ => by positivity)
      (fun r hr => wideRow_sound hrows (hrowsOK r hr)) fun t ht => by
        rw [Kernel.realLoad_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  rw [Kernel.wideCost_div, le_div_iff₀ (by positivity)] at hdual
  rw [hobj, div_lt_iff₀ (by norm_num)]
  nlinarith

end Erdos361.Certificates.T7CapOrders

namespace Erdos361.Reciprocal

open Shared Certificates.T7CapOrders Certificates.T7Ceilings

/-- At equality the absence of the short zero tail supplies the
dense-zero bound for the normalized order-thirteen receiver. -/
theorem eighth_join_tiny_thirteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {b : ZMod 13} {C : Finset (ZMod 13)} {θ : ℕ → ℝ}
    (D : EighthJoinData U S P a) (hf : EighthJoinFree U S)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b) (hb₀ : b ≠ 0) (h0C : 0 ∈ C)
    (hcard : 2 * C.card + 1 = 13) (hmiss : b ∉ C + C)
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 13) ∈ C → (37 / 80 : ℝ) * n + θ n ≤ z → z ∈ S n) :
    False := by
  have hP := D.hP
  have ha := D.ha
  have hH := D.hm
  have has : a ≤ 23 / 60 := by
    by_contra! h
    have := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (23 / 60) h.le
    linarith
  obtain ⟨μ, lam, hprofile⟩ := exists_labelProfile U (S := S) (s := 23 / 60) (by norm_num) 13
  obtain ⟨hempty, hpack, htailRow, hzero, hreceiver⟩ :=
    pairCapRows U S P a (23 / 60) (37 / 80) 13 b C θ μ hP (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) has h0C hθ hb htail hprofile.mass
  have hdense := T7.labelMass_zero_le hP (by decide) (by norm_num) has hprofile hf.2.2
  -- Multiplication by a unit carries the target to the checked label, twelve.
  obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit 13 (by simp) b hb₀ (by norm_num)
  have hub' : u * b = 12 := by simpa using hub
  have hcancel (x : ZMod 13) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hinj : Function.Injective (fun x : ZMod 13 => u * x) := fun x y h => by
    simpa only [hcancel] using congrArg (u' * ·) h
  have hu'b : u' * 12 = b := by rw [← hub', hcancel]
  let D := C.image (fun x => u * x)
  let m (r : ZMod 13) := μ (u' * r)
  let Q := positiveLabels m
  have hpre {r : ZMod 13} (hr : r ∈ D) : u' * r ∈ C := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    rwa [hcancel]
  have hpos {r : ZMod 13} (hr : r ∈ Q) : u' * r ≠ 0 ∧ 0 < μ (u' * r) := by
    obtain ⟨hr₀, hrpos⟩ := mem_positiveLabels.mp hr
    exact ⟨fun h => hr₀ (by rw [← one_mul r, ← huu, mul_assoc, h, mul_zero]), hrpos⟩
  have hsum {k : ℕ} (w : Fin k → ZMod 13) :
      ∑ i, u' * w i = u' * ∑ i, w i := by rw [Finset.mul_sum]
  have hword {k : ℕ} {w : Fin k → ZMod 13} (hw : ∑ i, w i = 12) :
      ∑ i, u' * w i = b := by rw [hsum, hw, hu'b]
  have hD : Disjoint D (D.image fun c => 12 - c) := by
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr'
    have h := hpre hr
    rw [mul_sub, hu'b] at h
    exact hmiss (Finset.mem_add.mpr ⟨_, h, _, hpre ht, sub_add_cancel _ _⟩)
  have hQ : Disjoint Q (D.image fun c => 12 - c) := by
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr'
    have h := (hpos hr).2
    rw [mul_sub, hu'b, hempty _ (hpre hc)] at h
    exact lt_irrefl _ h
  have hrows : WideThirteenRows D Q m := by
    refine ⟨fun r _ => (hpack (u' * r)).trans (by linarith), ?_, ?_, ?_, ?_⟩
    · change μ (u' * 0) ≤ 19 / 60
      rw [mul_zero]
      exact hdense.trans (max_le (by norm_num) (by linarith))
    · intro k w hk _ hw hc
      have hc' := hpre hc
      rw [mul_sub, hu'b, ← hsum] at hc'
      exact htailRow k (fun i => u' * w i) hk (fun i => hpos (hw i)) hc'
    · intro k w hk _ hw hb'
      have h := hzero k (fun i => u' * w i) hk (fun i => hpos (hw i)) (hword hb')
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 37 / 80 - 23 / 60)] at h
      simpa only [m, mul_zero] using h
    · intro k w hk _ hw hb' hc
      obtain ⟨i, hi⟩ := hc
      have h := hreceiver k (fun i => u' * w i) hk (fun i => hpos (hw i)) (hword hb') ⟨i, hpre hi⟩
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 37 / 80 - 23 / 60)] at h
      have hm : max 0 (1 - ((k : ℝ) - 1) * (23 / 60) - a) ≤
          max 0 (1 - ((k : ℝ) - 1) * (23 / 60)) := max_le_max le_rfl (by linarith)
      exact h.trans (by linarith)
  have hm : ∀ r, 0 ≤ m r := fun r => labelMass_nonneg hprofile (u' * r)
  have hbound := wideThirteen_strict D Q m (Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩)
    (by rw [Finset.card_image_of_injective _ hinj]; exact hcard) hD hQ
    (fun h => (mem_positiveLabels.mp h).1 rfl) hm hrows
  have hsumMass : ∑ r, m r = ∑ r, μ r := by
    refine Fintype.sum_bijective (fun x => u' * x) ⟨fun x y h => ?_, fun y => ⟨u * y, hcancel y⟩⟩
      _ _ (fun _ => rfl)
    simpa only [← mul_assoc, huu, one_mul] using congrArg (u * ·) h
  have htotal := sum_labelMass hP.toIsProfile hprofile
  rw [← sum_eq_positiveLabels hm, hsumMass, htotal] at hbound
  linarith

end Erdos361.Reciprocal
