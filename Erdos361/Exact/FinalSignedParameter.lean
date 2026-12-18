module

public import Erdos361.Exact.FinalPackingExceptional
public import Erdos361.UpperBound.Rows.Row24.X7Lower
import all Erdos361.UpperBound.Rows.Row24.ParameterFourArchive
import all Erdos361.UpperBound.Rows.Row24.ParameterFourSigned
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.FinalNumericParameter
import Erdos361.Exact.FinalSignedParameterRows
import Erdos361.Exact.FinalSignedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness for the signed parameter-four donor -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Shared Certificates.Row24Signed

/-- The physical prefix selects a checked box. At equality the cost reaches
the ramp, leaving only two possible certificates. Both force the gap
and triple growth equalities excluded by the short prefix tests. -/
theorem final_signed_parameter {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (hsli : (4 * s - 1) / 8 < a) (haβ : a ≤ (24 * s - 7) / 33) (haMax : a < 27 / 250)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 4)
    (hp : 0 < P (s - 3 * a)) (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hstrict : FinalPackingStrict D) (hR : RArchiveCover a s) (heq : P s = (5 * s - 1) / 11) :
    False := by
  obtain ⟨slab, hslab, hmem⟩ := hR.parameterFour
  obtain ⟨cell, hcell, hc⟩ :=
    Slab.coverCells (List.all_eq_true.mp parameterFourRSlabs_ok slab hslab) hmem
  obtain ⟨strip, hstrip, rfl⟩ := List.mem_map.mp hcell
  have ha : 0 < a := by linarith
  have hdvd : D.d ∣ 420 := by rw [hd]; exact one_dvd _
  obtain ⟨q, hq, hleft, hright⟩ :=
    packingDonor_threshold hP D.toPrefixDonor h420 hdvd (by linarith) hp
  let h := max 7 (q - 1)
  let c := strip.cell.withThreshold h
  have hh₀ : 7 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  obtain ⟨box, e, hm, hcheck, ht⟩ :=
    parameterFour_cover_tight hstrip hh₀ hh₁ (P (s - 3 * a)) (D.b - a)
  have hcs := parameterFour_constraints D hd hk ha (by linarith) hp hf (c := c) hc
    (fun k hk' hkh => by
      change k ≤ h at hkh
      have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
      exact hright k (by omega) (by simpa [hk] using hk') (Subsingleton.elim _ _))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega)) hm
  cases e with
  | empty ws =>
    have h := witness_sound (cs := box.constraints c) (f := Form.const (-1)) (ws := ws)
      hcheck hcs
    norm_num at h
  | rows cert =>
    change cert.okWith (box.constraints c) Row.shapeParameterFourOK = true at hcheck
    let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    have he : cert.Tight x P := by
      refine Certificate.tightWith hcheck hcs (fun t ht => hz t (by linarith)) ?_ ?_
      · retain_signed_rows
          (profile_le_of_parameterFour_signed hP h420 ha hs₁.le D hd hk hp hcheck hcs)
      · simpa only [val_cutoff, val_ramp, x] using heq
    obtain ⟨hc, hw, hs, hl, hlo, hhi⟩ := ht cert rfl x
      ⟨hs₀, hs₁, hsli.le, haβ, haMax.le, ha₀⟩ hcs he.1
    obtain ⟨hmass, hgap, htriple⟩ := final_parameter_rows D hc he
    exact hstrict.2 hd hk hw hs hl hlo hhi hmass hgap htriple

end Erdos361.Reciprocal
