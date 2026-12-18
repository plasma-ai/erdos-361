module

public import Erdos361.Exact.FifthStableData
public import Erdos361.Exact.FifthStableLabel
public import Erdos361.Exact.FinalTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite tolerances in the fifth band

The two missing progressions share one sublinear budget. At the
modulo-nine tie, the first short segment already supplies six terms.
For the terminal interval we also control terms below the threshold.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

theorem fifth_stable_budget {U : Ultrafilter ℕ} {x y : ℕ → ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 0))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 0)) (c d : ℕ) :
    Tendsto (fun n => ((c * (x n + y n + d) : ℕ) : ℝ) / n) U (𝓝 0) := by
  have hd := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hU
  have h := ((hx.add hy).add hd).const_mul (c : ℝ)
  simp only [zero_add, mul_zero] at h
  apply h.congr
  intro n
  simp only [Nat.cast_mul, Nat.cast_add, mul_div_assoc, add_div]

/-- An empty initial prefix of the monoid leaves only the discarded terms. -/
theorem fifth_stable_empty {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {N J : ℕ → ℕ} {A B : ℕ → Finset ℕ} {f : ℕ → ℝ}
    (H : FifthStableData U S P a s N J A B f) (he : P (1 / 6) = 0) :
    ∀ᶠ n in U, 100000000 * (A n ∩ Icc 1 (n / 6)).card ≤ n := by
  have hU := H.D.hP.le_atTop
  have h6 : Tendsto (fun n : ℕ => ((n / 6 : ℕ) : ℝ) / n) U (𝓝 (1 / 6)) := by
    simpa using (final_ratio_limit (i := 1) (j := 6) (by decide)).mono_left hU
  have hY := Shared.profileAlongCutoffs U S P H.D.hP.toIsProfile _ _ h6
  rw [he] at hY
  have hlim := H.hloss.add hY
  rw [zero_add] at hlim
  have hsmall : Tendsto (fun n => ((A n ∩ Icc 1 (n / 6)).card : ℝ) / n) U (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
    filter_upwards [H.hB] with n hb
    classical
    let C := A n ∩ Icc 1 (n / 6)
    have hsub : C ∪ B n ⊆ A n := union_subset inter_subset_left hb.1
    have hmem : C ∩ B n ⊆ (Icc 1 (n / 6)).filter (· ∈ S n) := by
      intro x hx
      obtain ⟨hc, h⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨(mem_inter.mp hc).2, hb.2 x h⟩
    have hle : C.card + (B n).card ≤ (A n).card + semigroupPrefixCard (S n) (n / 6) :=
      (card_union_add_card_inter C (B n)).symm.trans_le
        (Nat.add_le_add (card_le_card hsub) (card_le_card hmem))
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := Nat.cast_le (α := ℝ) |>.mpr hle
    rw [Nat.cast_add, Nat.cast_add] at h
    change (C.card : ℝ) ≤ _
    linarith only [h]
  simpa using eventual_linear_bound one_pos hU hsmall 100000000 0

/-- Six members of a dense class appear just above the threshold n/6. -/
theorem fifth_stable_nine {N n u : ℕ} {A : Finset ℕ} (hu : u < 9)
    (hn : 100000000 ≤ n) (hN : 9 * n < 50 * N)
    (hh : 100000000 * (((Ioc (n / 6) N).filter fun x => x ≡ u [MOD 9]) \ A).card ≤ n) :
    6 ≤ (A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000).card := by
  let H := ((Ioc (n / 6) N).filter fun x => x ≡ u [MOD 9]) \ A
  let T := A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000
  let f (i : ℕ) := 9 * (n / 54 + i) + u
  have hi : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  have hs : (Icc 1 (n / 100000)).image f ⊆ T ∪ H := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    obtain ⟨hil, hiu⟩ := mem_Icc.mp hi'
    have hmod : f i ≡ u [MOD 9] := by unfold f Nat.ModEq; omega
    by_cases ha : f i ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, hmod, by unfold f; omega⟩)
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by unfold f; omega), hmod⟩, ha⟩)
  have hcount := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ hi, Nat.card_Icc] at hcount
  change 100000000 * H.card ≤ n at hh
  change 6 ≤ T.card
  omega

end Erdos361.Reciprocal
