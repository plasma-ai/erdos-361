module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Rows.T7.TwoFibers
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extending the support of a saturated triple to the switch

Keep the support obtained by filling two fibers. At the switch
the estimate by one third of the prefix width may be an equality,
so we need the labels themselves for the final count.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- The sum of a triple of windows exceeds one period only if
the entire prefix has labels in a set of rank one above a third. -/
theorem eighth_join_triple_cover {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (D : EighthJoinData U S P a) (ha : 0 < a)
    (ht : 0 ≤ t) (hbud : 3 * t ≤ 1 + a) (hcover : 2 * t - 4 * a / 3 < 1 - 23 / 60)
    (hsat : a < 3 * windowMass P a t) :
    ∃ (e : ℕ) (A : Finset (ZMod e)), 8 ≤ e ∧ 0 ∈ A ∧ 3 * A.card = e + 1 ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) ∉ A + A + A ∧
        ∀ z ∈ S n, z ≤ ⌊(23 : ℝ) / 60 * n⌋₊ → (z : ZMod e) ∈ A := by
  classical
  let y := fun n => leastPositive (S n)
  have hy : IsActualPeriod U S y a := leastPositive_actualPeriod D.hP ha
  have h420 := D.hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  let tt : Fin 3 → ℝ := fun _ => t
  obtain ⟨T, -, hT, hbudget, hnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 3 tt
    D.hP.toIsProfile hy (tendsto_natCast_div_self D.hP.le_atTop) (by linarith)
    (fun _ => ht) (by simpa [tt] using hbud)
  let δ := 3 * windowMass P a t - a
  have hδ : 0 < δ := sub_pos.mpr hsat
  have hsum : ∑ i, windowMass P a (tt i) = a + δ := by
    simp only [tt, Fin.sum_univ_three, δ]
    ring
  obtain ⟨e, b, A, -, he, -, -, hev, ⟨-, he8⟩, ⟨h0, hcard, h3, hsub⟩, ⟨hholes, -⟩, -, -⟩ :=
    saturatedTriple U S P a y a δ tt T D.hP h420 hy hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) hsum hδ
  let _ : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hA (i : Fin 3) : A i = A 0 := (hsub i 0 le_rfl).antisymm (hsub 0 i le_rfl)
  have hsame (i : Fin 3) (n : ℕ) : T i n = T 0 n :=
    le_antisymm (hnest i 0 le_rfl n) (hnest 0 i le_rfl n)
  rw [show A = fun _ => A 0 from funext hA] at h3
  rw [Fin.sum_univ_three, hA 1, hA 2] at hcard
  have hsize : 3 * (A 0).card = e + 1 := by omega
  let H (n : ℕ) := ∑ r ∈ A 0, windowHoles (S n) (y n) e (T 0 n) r
  have hH : Tendsto (fun n => (H n : ℝ) / n) U (𝓝 ((a / e - δ) / 3)) := by
    refine (hholes.div_const 3).congr fun n => ?_
    simp only [H, hsame, hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hH' := (hH.const_mul 2).const_mul (e : ℝ)
  have hval : (e : ℝ) * (2 * ((a / e - δ) / 3)) < 2 * a / 3 := by
    rw [show (e : ℝ) * (2 * ((a / e - δ) / 3)) = 2 * a / 3 - 2 * e * δ / 3 by field_simp]
    linarith [mul_pos he' hδ]
  have hgap := hH'.eventually_lt hy.tendsto (by linarith only [ha, hval])
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left D.hP.le_atTop
  have hlim := ((((hT 0).sub hy.tendsto).add herr).const_mul 2).add hH'
  have hbound := hlim.eventually (gt_mem_nhds (show
      2 * (tt 0 - a + 0) + e * (2 * ((a / e - δ) / 3)) < 1 - 23 / 60 by
    unfold tt
    linarith))
  refine ⟨e, A 0, he8, h0 0, hsize, ?_⟩
  filter_upwards [hev, hgap, hbound, D.hP.omits, hy.mem, D.hP.le_atTop (eventually_gt_atTop 0)]
    with n hn hg hb hmiss hyS hn₀
  obtain ⟨hey, hnb, -, -⟩ := hn
  constructor
  · rw [hnb]
    intro h
    refine (h3 b).mp ?_ rfl
    change b ∈ 0 + A 0 + A 0 + A 0
    rwa [zero_add]
  intro z hz hzc
  by_contra hzA
  obtain ⟨r, hr, q, hq, hsum⟩ := T7.exists_two_of_not_mem h3 hsize hzA
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hzn' : (z : ℝ) ≤ 23 / 60 * n :=
    (Nat.cast_le.mpr hzc).trans (Nat.floor_le (by positivity))
  have hzn : z ≤ n := by exact_mod_cast (show (z : ℝ) ≤ n by linarith)
  have hle : windowHoles (S n) (y n) e (T 0 n) r + windowHoles (S n) (y n) e (T 0 n) q
      ≤ 2 * H n := by
    rw [two_mul]
    exact Nat.add_le_add (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
  have hsmall : 2 * H n < y n / e := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_div hey he'.ne', lt_div_iff₀ he']
    push_cast
    change (e : ℝ) * (2 * ((H n : ℝ) / n)) < (y n : ℝ) / n at hg
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at hg
    linarith
  have hmem := T7.mem_of_twoFibers (z := n - z) hyS he hey (hle.trans_lt hsmall) (by
    rw [Nat.cast_sub hzn, hnb, ← hsum, add_sub_cancel_left]) (by
      change 2 * ((T 0 n : ℝ) / n - (y n : ℝ) / n + (e : ℝ) / n) +
        e * (2 * ((H n : ℝ) / n)) < 1 - 23 / 60 at hb
      rw [← sub_div, ← add_div, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, div_lt_iff₀ hn'] at hb
      have hmain : 2 * ((T 0 n : ℤ) - y n + e) + e * (2 * (H n : ℤ)) ≤ ((n - z : ℕ) : ℤ) := by
        apply (Int.cast_le (R := ℝ)).mp
        push_cast
        rw [Nat.cast_sub hzn]
        linarith
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hle) (Int.natCast_nonneg _))) hmain)
  exact hmiss (by simpa [Nat.add_sub_cancel' hzn] using (S n).add_mem hz hmem)

end Erdos361.Reciprocal
