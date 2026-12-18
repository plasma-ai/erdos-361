module

public import Erdos361.Exact.FinalParityCount
import Erdos361.Exact.FinalParityGaps
import Erdos361.Exact.FinalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness at the two possible O1 equality types -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row6 Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem final_parity_edge (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (D : O1Donor U S P a) (ha : a ≤ 4 / 49)
    (hd₂ : D.d = 2) (hk : D.k = 1 ∨ D.k = 2)
    (hlev : ∀ r ∈ levCons D.d D.k 1 10, 0 ≤ r.real a (P (37 / 84 - 4 * a)) (D.b - a)) :
    0 < 3 / 28 - 5 / 4 * a - P (37 / 84 - 4 * a) := by
  by_contra! h
  have hs := D.span_lo
  rw [hd₂] at hlev hs
  have hcorner : a = 4 / 49 ∧ D.b = 5 / 49 ∧ P (37 / 84 - 4 * a) = 1 / 196 := by
    rcases hk with hk | hk <;> rw [hk] at hlev hs
    · have h₁ := hlev _ (List.mem_map.mpr ⟨10, by decide, rfl⟩)
      have h₂ := hlev _ (List.mem_map.mpr ⟨12, by decide, rfl⟩)
      norm_num [Aff3.real, con, one, neg1, SQ.val_ofNat, SQ.val_negate, SQ.val_sub] at h₁ h₂
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h₁ := hlev _ (List.mem_map.mpr ⟨10, by decide, rfl⟩)
      norm_num [Aff3.real, con, one, SQ.val_ofNat, SQ.val_negate, SQ.val_sub] at h₁ hs
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨ha', hb, hp⟩ := hcorner
  have hcaps : Row6Mid.ShortCaps U S P :=
    fun _ _ hy _ => final_windowPairCap hP hd hm (by linarith) hy
  have hgap := o1_forbidden_family3t_eq hP (by linarith) hcaps hm.ge 1 1
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  refine hp.not_lt (final_parity_count hP hd D ha' hb hd₂ ?_)
  apply le_trans _ hz.le
  apply profile_le_of_forbidden hP.toIsProfile (by linarith)
  exact hgap.mono (by norm_num [ha', max_le_iff]) (by norm_num [ha', le_min_iff])

end Erdos361.Reciprocal
