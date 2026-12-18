module

public import Erdos361.Certificates.Row24CapOrders.Rows
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
public import Erdos361.Exact.FinalModEleven
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCapAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict certificate rows at small orders

A smaller tail ceiling leaves room to increase the zero mass in every
zero-class row. The conductor estimates leave room in the dense-zero
rows as well. The unchanged certificate then gives strictness.
-/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Reciprocal

open Certificates.Row24CapOrders

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At equality in the height estimate, tails at slightly larger
heights imply a tail at the limiting height. -/
private theorem dense_tail {e : ℕ} {μ lam : ZMod e → ℝ} {C : ℝ}
    (hP : StandingProfile U S P a) (he : 0 < e) (hs : 0 ≤ s) (has : a ≤ s)
    (hdvd : ∀ᶠ n in U, e ∣ leastPositive (S n)) (hL : LabelProfile U S s e μ lam)
    (hw : s / 2 - a / 4 < μ 0) (hh : s - C / 2 ≤ μ 0) : LabelTail U S e 0 C := by
  intro ε hε
  have ht : LabelTail U S e 0 (C + ε / 2) := by
    by_contra h
    exact (max_lt (by linarith) hw).not_ge
      (denseZeroClass_labelMass_le hP he hs has hdvd hL h)
  simpa only [show C + ε / 2 + ε / 2 = C + ε by ring] using ht (ε / 2) (by linarith)

set_option maxHeartbeats 500000 in
/-- At a strict scale and tail ceiling the certificate admits a larger objective. -/
theorem final_eleven_capRows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (hEq : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s)) (has : a ≤ s)
    {a₀ c C : ℝ} (ha : 0 < a) (ha₀ : a₀ < a) (hC : 0 ≤ C) (hCc : C < c)
    (hsc : s < c) (hCs : C < 1 - s)
    {e : ℕ} (he : e ∈ ({9, 11, 13} : Finset ℕ)) {b : ZMod e} (hb₀ : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hdvd : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n))
    {W : Finset (ZMod e)} (hW₀ : 0 ∈ W) (hW : 2 * W.card + 1 = e) (hWb : b ∉ W + W)
    (htails : ∀ c ∈ W, LabelTail U S e c C) :
    ∃ (T Q : Finset (ZMod e)) (μ : ZMod e → ℝ), 0 ∈ T ∧ 2 * T.card + 1 = e ∧
      Disjoint T (T.image fun t => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - t) ∧
      Disjoint Q (T.image fun t => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - t) ∧
      0 ∉ Q ∧ (∀ r, 0 ≤ μ r) ∧
      BranchRows e (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) T Q s c a₀ μ ∧
      e * P s < μ 0 + ∑ r ∈ Q, μ r := by
  classical
  have he0 : 0 < e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    omega
  let _ : NeZero e := ⟨he0.ne'⟩
  have hs : 0 < s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs.le e
  have hdense11 : e = 11 → μ 0 < s - (1 - 2 * s) / 2 := by
    rintro rfl
    by_contra! h
    exact hNo (dense_tail hP (by decide) hs.le has hdvd hL (by linarith) h)
  have hdense13 : e = 13 → μ 0 < s - (3 - 4 * s) / 11 / 2 := by
    rintro rfl
    by_contra! h
    have ht := dense_tail (C := 1 - 2 * s) hP (by decide) hs.le has hdvd hL
      (by linarith) (by linarith)
    exact h.not_gt (final_thirteen_deficit hP hL hs₀ hs₁ hEq ht)
  obtain ⟨δ, hδ, hpack, hgap, hd11, hd13⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a - a₀ ∧
      δ ≤ max 0 (c - s) - max 0 (C - s) ∧
      (e = 11 → μ 0 + δ ≤ s - (1 - 2 * s) / 2) ∧
      (e = 13 → μ 0 + δ ≤ s - (3 - 4 * s) / 11 / 2) := by
    have hgap : 0 < max 0 (c - s) - max 0 (C - s) := by
      rw [max_eq_right (sub_pos.mpr hsc).le]
      exact sub_pos.mpr (max_lt (by linarith) (by linarith))
    let d := min (a - a₀) (max 0 (c - s) - max 0 (C - s))
    have hd : 0 < d := lt_min (by linarith) hgap
    have h₁ : d ≤ a - a₀ := min_le_left _ _
    have h₂ : d ≤ max 0 (c - s) - max 0 (C - s) := min_le_right _ _
    by_cases h : e = 11
    · refine ⟨min d (s - (1 - 2 * s) / 2 - μ 0), lt_min hd (sub_pos.mpr (hdense11 h)),
        (min_le_left _ _).trans h₁, (min_le_left _ _).trans h₂, fun _ => ?_, by omega⟩
      linarith [min_le_right d (s - (1 - 2 * s) / 2 - μ 0)]
    by_cases h' : e = 13
    · refine ⟨min d (s - (3 - 4 * s) / 11 / 2 - μ 0), lt_min hd (sub_pos.mpr (hdense13 h')),
        (min_le_left _ _).trans h₁, (min_le_left _ _).trans h₂, by omega, fun _ => ?_⟩
      linarith [min_le_right d (s - (3 - 4 * s) / 11 / 2 - μ 0)]
    exact ⟨d, hd, h₁, h₂, by omega, by omega⟩
  -- A unit `u` with inverse `u'` takes `b` to the target.
  obtain ⟨u, u', huu, hub⟩ := Shared.exists_normalizingUnit e he b hb₀ fun h9 => by
    subst h9
    obtain ⟨n, hn, h420n⟩ := (hb.and h420).exists
    obtain ⟨k, rfl⟩ := (by decide : 3 ∣ 420).trans h420n
    exact ⟨k, by rw [← hn, Nat.cast_mul, Nat.cast_ofNat]⟩
  set bT := (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) with hbT
  have hback (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hinj : Function.Injective (u * · : ZMod e → ZMod e) := fun x y h => by
    simpa only [hback] using congrArg (u' * ·) h
  let Qphys := (Finset.univ : Finset (ZMod e)).filter fun r => r ≠ 0 ∧ 0 < μ r
  have hpos {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ∈ Qphys.image (u * ·)) (i : Fin k) :
      0 < μ (u' * w i) := by
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp (hw i)
    rw [← hqe, hback]
    exact (Finset.mem_filter.mp hq).2.2
  have hsum {k : ℕ} (w : Fin k → ZMod e) : ∑ i, u' * w i = u' * ∑ i, w i :=
    (Finset.mul_sum _ _ _).symm
  have htarget {k : ℕ} (w : Fin k → ZMod e) (h : ∑ i, w i = bT) : b - ∑ i, u' * w i = 0 := by
    rw [hsum, h, ← hub, hback, sub_self]
  have hwidth : max 0 (C - s) ≤ max 0 (c - s) := max_le_max le_rfl (by linarith)
  let ν (r : ZMod e) := μ (u' * r) + if r = 0 then δ else 0
  have hzeroQ : 0 ∉ Qphys.image (u * ·) := by
    intro h0
    obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp h0
    exact (Finset.mem_filter.mp hq).2.1 (hinj (hq0.trans (mul_zero u).symm))
  have hν (r : ZMod e) (hr : r ∈ Qphys.image (u * ·)) : ν r = μ (u' * r) := by
    have hr₀ : r ≠ 0 := fun h => hzeroQ (h ▸ hr)
    simp [ν, hr₀]
  have hν₀ : ν 0 = μ 0 + δ := by simp [ν]
  refine ⟨W.image (u * ·), Qphys.image (u * ·), ν, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact Finset.mem_image.mpr ⟨0, hW₀, mul_zero u⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hW
  · rw [Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hy
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp ht
    have h' : u * (b - w₂) = u * w₁ := by
      rw [mul_sub, hub]
      exact heq
    exact hWb (Finset.mem_add.mpr ⟨w₂, hw₂, w₁, hw₁, by rw [← hinj h']; ring⟩)
  · rw [Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    have h' : u * (b - w) = u * q := by
      rw [mul_sub, hub]
      exact heq
    have hq' := (Finset.mem_filter.mp hq).2.2
    rw [← hinj h', labelMass_zero_of_complementTail hP hs.le (by linarith) hCs hb hL
      (htails w hw)] at hq'
    exact lt_irrefl 0 hq'
  · exact hzeroQ
  · intro r
    exact add_nonneg (labelMass_nonneg hL _) (by split <;> linarith)
  · refine ⟨fun r _ => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_⟩
    · have h := (labelMass_le_width he0 hP hs.le hL (u' * r)).trans
        (max_le (show 0 ≤ s - a by linarith) le_rfl)
      dsimp [ν]
      split <;> linarith
    · rw [hν₀]
      exact (hd11 h).trans (le_max_left _ _)
    · rw [hν₀]
      exact (hd13 h).trans (le_max_left _ _)
    · intro k w _ _ hw hwT
      rw [Finset.sum_congr rfl (fun i _ => hν (w i) (hw i))]
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hwT
      have hbt : b - ∑ i, u' * w i = t := by
        rw [← hback t, hte, mul_sub, ← hub, hback, hsum]
      have h := labelTailRow hP hL hs.le he0 hb (fun i => u' * w i) (hpos w hw) hC
        (by rw [hbt]; exact htails t ht)
      linarith
    · intro k w hk _ hw hwb
      rw [hν₀, Finset.sum_congr rfl (fun i _ => hν (w i) (hw i))]
      have h := labelDeficitRow Shared.sumsetGrowth hP hL hs.le he0 hb hk (fun i => u' * w i)
        (hpos w hw) (by norm_num : (0 : ℝ) < 1)
        (by rw [htarget w hwb]; exact labelCost_zero e) (htails 0 hW₀)
      simp only [add_zero] at h ⊢
      linarith
    · rintro k w hk _ hw hwb ⟨i, hi⟩
      rw [Finset.sum_congr rfl (fun i _ => hν (w i) (hw i))]
      -- Put the letter of the half support first.
      let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ i
      have hσ : σ ⟨0, by omega⟩ = i := Equiv.swap_apply_left _ _
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hi
      have hfirst : u' * w (σ ⟨0, by omega⟩) = t := by rw [hσ, ← hte, hback]
      have h := labelReceiverRow Shared.sumsetGrowth hP hL hs he0 hb hk
        (fun j => u' * w (σ j)) (fun j => hpos w hw (σ j)) (by norm_num : (0 : ℝ) < 1)
        (by rw [Equiv.sum_comp σ (fun j => u' * w j), htarget w hwb]; exact labelCost_zero e)
        (by rw [hfirst]; exact htails t ht) (o := a₀)
        (by rw [hfirst]; exact ha₀.le.trans (labelPacking he0 hP hs.le hL
          (hfirst ▸ hpos w hw (σ ⟨0, by omega⟩))).2)
      rw [Equiv.sum_comp σ (fun j => μ (u' * w j))] at h
      simp only [add_zero, sub_zero] at h
      linarith
  · rw [hν₀, Finset.sum_congr rfl hν]
    have hmap : ∑ r ∈ Qphys.image (u * ·), μ (u' * r) = ∑ r ∈ Qphys, μ r := by
      rw [Finset.sum_image fun x _ y _ h => hinj h]
      simp only [hback]
    have hzeroQ : 0 ∉ Qphys := by simp [Qphys]
    have hsumQ : ∑ r ∈ insert 0 Qphys, μ r = ∑ r, μ r := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      apply le_antisymm _ (labelMass_nonneg hL r)
      by_contra! hp
      have hr₀ : r ≠ 0 := fun heq => hr (heq ▸ Finset.mem_insert_self 0 Qphys)
      exact hr (Finset.mem_insert_of_mem (by simp [Qphys, hr₀, hp]))
    rw [hmap, add_right_comm, ← Finset.sum_insert hzeroQ, hsumQ, sum_labelMass hP.toIsProfile hL]
    linarith

end Erdos361.Reciprocal
