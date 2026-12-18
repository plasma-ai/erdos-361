module

public import Erdos361.Exact.OuterSparseSupportData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short words for an accessible sparse support -/

@[expose] public section

namespace Erdos361.Reciprocal

set_option maxHeartbeats 800000 in
private theorem short32 : ∀ t a : Fin 32, 8 ∣ t.val * a.val → ¬32 ∣ t.val * a.val →
    (∃ j : Fin 25, j.val * a.val ≡ t.val * a.val [MOD 32]) ∧
    (∃ j : Fin 25, (j.val + 2) * a.val ≡ t.val * a.val [MOD 32]) := by
  decide +kernel

/-- At order 32 the target is a nonzero multiple of eight. Removing either
possible doubled reserve leaves at most 24 copies of the accessible label. -/
theorem outer_sparse_single {S : AddSubmonoid ℕ} {E d x n : ℕ}
    {a r : ZMod d} (hd : 0 < d) (hdx : d ∣ x)
    (hx : 0 < x) (hxS : x ∈ S) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hn : n ∉ S) (hdense : 2 * topLabelDeficit S E d r ≤ E)
    (ha : (labelMembers S E d a).Nonempty)
    (h8 : 8 ∣ n) (hdn : ¬ d ∣ n) (hr : r = 0 ∨ r = a)
    (hacc : ∃ t : ℕ, t • a = (n : ZMod d))
    (hres : ∃ t : ℕ, t • a = (n : ZMod d) - (r + r)) :
    n < outerSparseSteps d * topLabelDeficit S E d a + 2 * topLabelDeficit S E d r := by
  by_cases he : d = 32
  · subst d
    obtain ⟨t, ht⟩ := hacc
    have hm : t % 32 * a.val ≡ n [MOD 32] := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, ← nsmul_eq_mul, ht]
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := short32 ⟨_, Nat.mod_lt t (by decide)⟩ ⟨_, ZMod.val_lt a⟩
      ((hm.dvd_iff (by decide : 8 ∣ 32)).mpr h8) (fun h => hdn ((hm.dvd_iff dvd_rfl).mp h))
    have hw : ∃ l : Fin 25, (l.val : ZMod 32) * a + (r + r) = n := by
      rcases hr with rfl | rfl
      · refine ⟨i, ?_⟩
        have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hi.trans hm)
        simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, add_zero] using hh
      · refine ⟨j, ?_⟩
        have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hj.trans hm)
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hh
        rw [← hh]
        ring
    obtain ⟨l, hl⟩ := hw
    by_contra! hbudget
    obtain ⟨m, hm, hmY⟩ := exists_mem_le_topLabelDeficit hd ha
    obtain ⟨_, _, hmS, hma⟩ := mem_labelMembers.mp hm
    have hword : l.val * m ∈ S := by simpa only [smul_eq_mul] using S.nsmul_mem hmS l.val
    apply hn (mem_of_word_topLabelReserve hd hdx hx hxS hxmin hdense hword ?_ ?_)
    · rw [Nat.cast_mul, hma, hl]
    · have h := Nat.mul_le_mul (show l.val ≤ outerSparseSteps 32 from
        show l.val ≤ 24 by omega) hmY
      omega
  · simp only [outerSparseSteps, he, ↓reduceIte]
    exact lt_single_word_topLabelReserve_of_notMem hd hdx hx hxS hxmin hn hdense ha hres

/-- The two short-word obstructions at the same reserve force the total physical deficit
above the join budget. All deficits here are measured in integer units of the target. -/
theorem outer_sparse_budget {n j d R U V H : ℕ} (hd : 2 ≤ d) (hj : 2 ≤ j)
    (hreserve : j * R ≤ H) (hrest : U + (j - 2) * V ≤ H)
    (hfirst : n ≤ outerSparseSteps d * U + 2 * R) (hsecond : n ≤ d / 2 * V + 2 * R) :
    (n : ℝ) * (outerSparseRate j d / (1 + 2 * outerSparseRate j d / j)) ≤ H := by
  have hdR : (0 : ℝ) < outerSparseSteps d := by
    exact_mod_cast (show 0 < outerSparseSteps d by unfold outerSparseSteps; split <;> omega)
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have heR : (0 : ℝ) < (d / 2 : ℕ) := by exact_mod_cast (show 0 < d / 2 by omega)
  have hR : (j : ℝ) * R ≤ H := by exact_mod_cast hreserve
  have hUV : (U : ℝ) + ((j : ℝ) - 2) * V ≤ H := by
    have h : (U : ℝ) + ((j - 2 : ℕ) : ℝ) * V ≤ H := by exact_mod_cast hrest
    simpa only [Nat.cast_sub hj, Nat.cast_ofNat] using h
  have h₁ : (n : ℝ) ≤ (outerSparseSteps d : ℝ) * U + 2 * R := by exact_mod_cast hfirst
  have h₂ : (n : ℝ) ≤ ((d / 2 : ℕ) : ℝ) * V + 2 * R := by exact_mod_cast hsecond
  let c := outerSparseRate j d
  have hc : 0 ≤ c := add_nonneg (div_nonneg (by norm_num) hdR.le)
    (div_nonneg (by linarith) heR.le)
  have hu : ((n : ℝ) - 2 * R) / outerSparseSteps d ≤ U :=
    (div_le_iff₀ hdR).mpr (by linarith)
  have hv : ((n : ℝ) - 2 * R) / (d / 2 : ℕ) ≤ V :=
    (div_le_iff₀ heR).mpr (by linarith)
  have hsum : ((n : ℝ) - 2 * R) * c ≤ H := calc
    _ = ((n : ℝ) - 2 * R) / outerSparseSteps d + ((j : ℝ) - 2) * (((n : ℝ) - 2 * R) / (d / 2 : ℕ)) := by
      unfold c outerSparseRate
      ring
    _ ≤ (U : ℝ) + ((j : ℝ) - 2) * V := add_le_add hu (mul_le_mul_of_nonneg_left hv (by linarith))
    _ ≤ H := hUV
  have hR' : (R : ℝ) ≤ H / j := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hfactor : 0 < 1 + 2 * c / (j : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hfactor
  calc (n : ℝ) * (c / (1 + 2 * c / j)) * (1 + 2 * c / j) = n * c := by
         rw [mul_assoc, div_mul_cancel₀ _ hfactor.ne']
       _ ≤ (H : ℝ) + 2 * (H / j) * c := by
         nlinarith [mul_le_mul_of_nonneg_right hR' hc]
       _ = (H : ℝ) * (1 + 2 * c / j) := by ring

end Erdos361.Reciprocal
