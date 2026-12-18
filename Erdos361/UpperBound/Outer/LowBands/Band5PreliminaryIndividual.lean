module

public import Erdos361.UpperBound.Outer.LowBands.Band5PreliminaryWords
public import Erdos361.UpperBound.Outer.LowBands.Band5PureRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Individual label bounds for a normalized Band 5 profile -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.Band5Onset (Physical u)
open Certificates.Band5Transport (Word label)
open Certificates.LowBandsDense Certificates.LowBandsDense.Kernel
open Certificates.LowBandsDense.Band5ShiftedScan

/-- A normalized label satisfies the span, shifted-word, Lev, and self-pair caps. -/
theorem band5_individualUpper_of_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d b r : ℕ} [NeZero d] {A : Finset (ZMod d)}
    {μ z : ZMod d → ℝ} {c : ZMod d} {σ : ZMod d ≃+ ZMod d} (hσ : σ c = b)
    (hP : StandingProfile U S P a) (hL : LabelProfile U S u d μ z)
    (hA0 : 0 ∈ A) (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = c) (hbd : b < d) (hr : r < d)
    (hdvd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n))
    (hphys : Physical d b r (0 :: labelList (A.image σ)) a
      (fun j => μ (σ.symm (j : ZMod d))) (fun j => z (σ.symm (j : ZMod d))))
    {i : ℕ} (hi : i ∈ 0 :: labelList (A.image σ)) :
    (massScale : ℝ) * μ (σ.symm (i : ZMod d)) ≤
      (individualUpper d b r (reach d (labelList (A.image σ)) 1)
        (reach d (labelList (A.image σ)) 3) i : ℝ) := by
  let B := A.image σ
  let f := σ.symm (i : ZMod d)
  let span := spanUpper d (reach d (labelList B) 1) i
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hB0 : (0 : ZMod d) ∈ B := by simpa [B] using Finset.mem_image_of_mem σ hA0
  have hi' : i < d := (cast_mem hB0 hi).2
  have hfit : μ f + z f ≤ u := hphys.box i hi
  have hz : 0 ≤ z f := hphys.scale_nonneg.trans (hphys.onset i hi)
  have hu : 0 ≤ u := by norm_num [u]
  have hletters (h : ℕ) : ∀ j ∈ List.replicate h i, j ∈ 0 :: labelList B :=
    fun _ hj => (List.eq_of_mem_replicate hj).symm ▸ hi
  have hspan : (massScale : ℝ) * (u - z f) ≤ (span : ℝ) := by
    apply spanUpper_sound
    · norm_num [massScale, units, u]
      linarith
    intro h hh hmiss
    have hout : label d (List.replicate h i) ∉ 0 :: labelList B := by
      rw [label, List.sum_replicate_nat]
      exact fun hin => Bool.false_ne_true (hmiss.symm.trans
        ((band5_hit_one_iff B (Nat.mod_lt _ hd)).mpr hin))
    have hi0 : i ≠ 0 := by
      intro heq
      subst i
      exact hout (by simp [label])
    have hW : Word (0 :: labelList B) (List.replicate h i) := by
      refine ⟨by simp [hh.ne'], fun j hj => ⟨?_, hletters h j hj⟩⟩
      exact (List.eq_of_mem_replicate hj).symm ▸ hi0
    have hrow := hphys.closure (List.replicate h i) hW
    have hmissing : label d (List.replicate h i) ∉ 0 :: labelList (A.image σ) := by
      simpa only [B] using hout
    rw [ite_eq_right hmissing] at hrow
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hrow
    change u ≤ (h : ℝ) * z f at hrow
    rw [le_div_iff₀ (Nat.cast_pos.mpr hh)]
    norm_num [massScale, units, u] at hrow ⊢
    nlinarith only [hrow]
  refine individualUpper_sound ((mul_le_mul_of_nonneg_left
    (show μ f ≤ u - z f by linarith) (Nat.cast_nonneg massScale)).trans hspan) ?_ ?_ ?_
  · intro h hh htarget hi0
    have hW : Word (0 :: labelList B) (List.replicate h i) := by
      refine ⟨by simp [hh.ne'], fun j hj => ⟨?_, hletters h j hj⟩⟩
      exact (List.eq_of_mem_replicate hj).symm ▸ hi0
    have hlabel : label d (List.replicate h i) = Certificates.Band5Onset.shiftedTarget d b r := by
      simpa [label, List.sum_replicate_nat, band5_shiftedTarget_eq hr] using htarget
    have hrow := hphys.shifted (List.replicate h i) hW hlabel
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hrow
    have hfit' := mul_le_mul_of_nonneg_left hfit (Nat.cast_nonneg (α := ℝ) h)
    have hbudget := band5_shifted_mass_scaled hphys.scale_nonneg h
    refine le_trans ?_ (band5_div_le_ceilDiv (show 0 < 4 * h by omega))
    rw [le_div_iff₀ (Nat.cast_pos.mpr (show 0 < 4 * h by omega)), Nat.cast_mul, Nat.cast_mul]
    norm_num [massScale, units] at hbudget ⊢
    nlinarith only [hrow, hfit', hbudget]
  · intro h hh hhit
    have htarget : h • f = c := by
      apply σ.injective
      rw [map_nsmul, show σ f = i from σ.apply_symm_apply _, hσ, nsmul_eq_mul,
        ← Nat.cast_mul, ← ZMod.natCast_mod, hhit]
    have hscale : 0 < (massScale : ℝ) := by norm_num [massScale]
    have hspan' : u - z f ≤ (span : ℝ) / massScale :=
      (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hspan)
    exact band5_pureLevUpper_sound hh
      (band5_mass_le_of_pure_word hP hu hphys.scale_le hd hdvd hL hA hb
        (div_nonneg (Nat.cast_nonneg _) hscale.le) hspan' hh htarget)
  · intro hhit
    have hshift : (b + 2 * d - i - i) % d = shiftedTarget d b i := by
      unfold shiftedTarget
      congr 1
      omega
    rw [← hshift] at hhit
    have hpair := hphys.pair i hi i hi (Or.inr (band5_completes_of_hit B hbd hi' hi' hhit))
    norm_num [massScale, units, u] at hpair ⊢
    linarith

end Erdos361
