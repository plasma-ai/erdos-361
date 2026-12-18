module

public import Erdos361.Certificates.Row24CapOrders.Rows
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row24.Small
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCapAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The rows of a saturated pair of the row 24 gap-4 cap

`exists_capBranchRows`: at a saturated pair of order `e ∈ {9, 11, 13}` with half support `W`,
whose labels have tails from `C ≤ c`, the label masses at a cutoff `s` of the ramp, carried by
a unit that takes the physical target `b` to `3` (`e = 9`) or `e - 1`, form a branch of
`Row24CapOrders` whose rows `BranchRows` hold at the cell `(c, a₀)`. The dense-zero rows at
`11` and `13` come from the conductor ceilings `1 - 2s` and `(3 - 4s)/11` of
`conductors_excluded`.
-/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row24

open Certificates.Row24CapOrders

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A tail from a lower height is a tail from a higher one. -/
private theorem labelTail_raise {e : ℕ} {c : ZMod e} {C C' : ℝ} (hCC : C ≤ C')
    (h : LabelTail U S e c C) : LabelTail U S e c C' := by
  intro ε hε
  exact (h ε hε).mono fun n hn z hz hcut =>
    hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcut)

/-- **The rows of a saturated pair of the gap-4 cap at the small orders.** On multiples of
`420`, under excess at `s ∈ [61/140, 4/9]`, the masses of the labels of a saturated pair of order
`e ∈ {9, 11, 13}`, relabeled by a unit, satisfy the rows of a branch of `Row24CapOrders` at the
cell `(c, a₀)` and total `e P(s)`. -/
theorem exists_capBranchRows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (hB : (5 * s - 1) / 11 < P s) (has : a ≤ s)
    {a₀ c C : ℝ} (ha₀ : a₀ ≤ a) (hC : 0 ≤ C) (hCc : C ≤ c) (hCs : C < 1 - s)
    {e : ℕ} (he : e ∈ ({9, 11, 13} : Finset ℕ)) {b : ZMod e} (hb₀ : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hdvd : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n))
    {W : Finset (ZMod e)} (hW₀ : 0 ∈ W) (hW : 2 * W.card + 1 = e) (hWb : b ∉ W + W)
    (htails : ∀ c ∈ W, LabelTail U S e c C) :
    ∃ (T Q : Finset (ZMod e)) (μ : ZMod e → ℝ), 0 ∈ T ∧ 2 * T.card + 1 = e ∧
      Disjoint T (T.image fun t => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - t) ∧
      Disjoint Q (T.image fun t => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - t) ∧
      0 ∉ Q ∧ (∀ r, 0 ≤ μ r) ∧
      BranchRows e (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) T Q s c a₀ μ ∧
      μ 0 + ∑ r ∈ Q, μ r = e * P s := by
  classical
  have he0 : 0 < e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    omega
  let _ : NeZero e := ⟨he0.ne'⟩
  have hs : 0 < s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs.le e
  -- The dense-zero rows, from the conductor ceilings.
  have hdense11 : e = 11 → μ 0 ≤ max (s - (1 - 2 * s) / 2) (s / 2 - a₀ / 4) := by
    rintro rfl
    obtain ⟨-, -, hNo, -⟩ := conductors_excluded hP h420 hs₀ hs₁ hB
    exact (denseZeroClass_labelMass_le hP (by decide) hs.le has hdvd hL hNo).trans
      (max_le_max le_rfl (by linarith))
  have hdense13 : e = 13 → μ 0 ≤ max (s - (3 - 4 * s) / 11 / 2) (s / 2 - a₀ / 4) := by
    rintro rfl
    obtain ⟨-, -, -, hNo⟩ := conductors_excluded hP h420 hs₀ hs₁ hB
    exact (denseZeroClass_labelMass_le hP (by decide) hs.le has hdvd hL hNo).trans
      (max_le_max le_rfl (by linarith))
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
  refine ⟨W.image (u * ·), Qphys.image (u * ·), fun r => μ (u' * r), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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
  · intro h0
    obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp h0
    have hq0' : q = 0 := by simpa only [hback, mul_zero] using congrArg (u' * ·) hq0
    exact (Finset.mem_filter.mp hq).2.1 hq0'
  · exact fun r => labelMass_nonneg hL _
  · refine ⟨fun r _ => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_⟩
    · exact (labelMass_le_width he0 hP hs.le hL _).trans (max_le (by linarith) (by linarith))
    · simpa only [mul_zero] using hdense11 h
    · simpa only [mul_zero] using hdense13 h
    · intro k w _ _ hw hwT
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hwT
      have hbt : b - ∑ i, u' * w i = t := by
        rw [← hback t, hte, mul_sub, ← hub, hback, hsum]
      have h := labelTailRow hP hL hs.le he0 hb (fun i => u' * w i) (hpos w hw) hC
        (by rw [hbt]; exact htails t ht)
      linarith
    · intro k w hk _ hw hwb
      have h := labelDeficitRow Shared.sumsetGrowth hP hL hs.le he0 hb hk (fun i => u' * w i)
        (hpos w hw) (by norm_num : (0 : ℝ) < 1)
        (by rw [htarget w hwb]; exact labelCost_zero e) (htails 0 hW₀)
      simp only [mul_zero, add_zero] at h ⊢
      linarith
    · rintro k w hk _ hw hwb ⟨i, hi⟩
      -- Put the letter of the half support first.
      let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ i
      have hσ : σ ⟨0, by omega⟩ = i := Equiv.swap_apply_left _ _
      obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hi
      have hfirst : u' * w (σ ⟨0, by omega⟩) = t := by rw [hσ, ← hte, hback]
      have h := labelReceiverRow Shared.sumsetGrowth hP hL hs he0 hb hk
        (fun j => u' * w (σ j)) (fun j => hpos w hw (σ j)) (by norm_num : (0 : ℝ) < 1)
        (by rw [Equiv.sum_comp σ (fun j => u' * w j), htarget w hwb]; exact labelCost_zero e)
        (by rw [hfirst]; exact htails t ht) (o := a₀)
        (by rw [hfirst]; exact ha₀.trans (labelPacking he0 hP hs.le hL
          (hfirst ▸ hpos w hw (σ ⟨0, by omega⟩))).2)
      rw [Equiv.sum_comp σ (fun j => μ (u' * w j))] at h
      simp only [add_zero, sub_zero] at h
      linarith
  · show μ (u' * 0) + ∑ r ∈ Qphys.image (u * ·), μ (u' * r) = e * P s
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
    rw [mul_zero, hmap, ← Finset.sum_insert hzeroQ, hsumQ, sum_labelMass hP.toIsProfile hL]

end Erdos361.Row24
