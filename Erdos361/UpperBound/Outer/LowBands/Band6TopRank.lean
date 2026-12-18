module

public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsResidual.Rank
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The large top rank of band six

At order 44 or larger, a sixfold aperiodic support missing a target divisible by 420
occupies at most `8/45` of the quotient. At even orders the sum of three copies and its
reflection also avoid the two reflection fixed points. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361

open Certificates (NQ)
open Certificates.BandsScalar (real)
open Certificates.LowBandsDense Certificates.LowBandsResidual
open OpenMathAgents (sumFinset)

private theorem band6_topRank_ok : largeCapOK 420 44 6 (NQ.ofFrac 8 45) = true := by
  decide +kernel

/-- The density bound at the supplied aperiodic sixfold quotient whose sums miss the target. -/
theorem band6_topRank_le {d n : ℕ} {A : Finset (ZMod d)} (hd : 44 ≤ d)
    (hdiv : 420 ∣ n) (hA : Support d 6 A) (hmiss : ¬ WordSum A 6 (n : ZMod d)) :
    (A.card : ℝ) / d ≤ 8 / 45 := by
  let : NeZero d := ⟨by omega⟩
  have hdn : ¬ d ∣ n := fun h => hmiss ⟨[], by simp, by simp, by
    rw [List.sum_nil, (ZMod.natCast_eq_zero_iff _ _).mpr h]⟩
  have hj : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, hA.zero_mem⟩
  suffices hr : 6 * (A.card - 1) + 2 + evenSaving 6 d ≤ d by
    have hcap := largeCapOK_sound band6_topRank_ok (fun h => hdn (h.trans hdiv))
      (by norm_num) hd hj hr
    simpa [real, NQ.val_ofFrac 8 (by decide : 0 < 45)] using hcap
  rw [evenSaving_eq]
  by_cases hev : d % 2 = 0
  · let C := sumFinset (fun _ : Fin 3 => A)
    have hCC : sumFinset (fun _ : Fin 6 => A) = C + C := by
      simp [C, sumFinset, Finset.singleton_zero, add_assoc]
    have hmiss' : (n : ZMod d) ∉ C + C := by
      rwa [← hCC, mem_sumFinset_iff_wordSum hA.zero_mem]
    have hap : Aperiodic (C + C) := by
      rw [← hCC]
      intro g hg
      apply hA.aperiodic g
      intro y hy
      rw [← mem_sumFinset_iff_wordSum hA.zero_mem] at hy ⊢
      rw [← hg]
      exact Finset.vadd_mem_vadd_finset hy
    have hK := Shared.sum_card_le_of_aperiodic (by norm_num : 1 ≤ 3) (fun _ => A)
      (fun _ => ⟨0, hA.zero_mem⟩) (Shared.Aperiodic.of_add hap)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hK
    have hn : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv)
    have hhalf := (Shared.halfWordZMod d n C hmiss').2 (Nat.even_iff.mpr hev) hn
    simp [hev]
    change 3 * A.card ≤ C.card + (3 - 1) at hK
    omega
  · simpa [hev] using hA.card

/-- The top projected row has the same rank as the supplied aperiodic support at its order. -/
theorem band6_projectedTopRank_le {S : AddSubmonoid ℕ} {n x E d : ℕ} (hd : 44 ≤ d)
    (hdiv : 420 ∣ n) (hdx : d ∣ x) (hA : Support d 6 (rowResidues S d E))
    (hmiss : ¬ WordSum (rowResidues S d E) 6 (n : ZMod d)) :
    ((projectedBandRow S x E d).card : ℝ) / d ≤ 8 / 45 := by
  change (((rowResidues S x E).image (ZMod.cast : ZMod x → ZMod d)).card : ℝ) / d ≤ 8 / 45
  rw [image_cast_rowResidues hdx]
  exact band6_topRank_le hd hdiv hA hmiss

/-- Every corrected row mass is bounded by the large top rank times the normalized spacing. -/
theorem correctedBandRowMass_le_band6TopRank {S : AddSubmonoid ℕ} {n x E d D i : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hd : 44 ≤ d) (hdiv : 420 ∣ n) (hdx : d ∣ x)
    (hA : Support d 6 (rowResidues S d E)) (hmiss : ¬ WordSum (rowResidues S d E) 6 (n : ZMod d)) :
    correctedBandRowMass S 6 n x E D i ≤ ((x : ℝ) / n) * (8 / 45) := by
  have hcard := Finset.card_le_card (projectedBandRow_mono S x d (Nat.sub_le E (i * x)))
  have hrank := band6_projectedTopRank_le hd hdiv hdx hA hmiss
  have hmass := (bandRowMass_le_rank hn hx (by omega) hdx hcard).trans
    (mul_le_mul_of_nonneg_left hrank (by positivity))
  unfold correctedBandRowMass
  exact max_le (by positivity) ((sub_le_self _ (by split_ifs <;> positivity)).trans hmass)

end Erdos361
