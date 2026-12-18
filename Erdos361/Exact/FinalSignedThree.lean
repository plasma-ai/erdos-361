module

public import Erdos361.UpperBound.Rows.Row24.X7Lower
import all Erdos361.UpperBound.Rows.Row24.DonorThreeArchive
import all Erdos361.UpperBound.Rows.Row24.DonorThreeSigned
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.FinalNumericThree
import Erdos361.Exact.FinalSignedRows
import Erdos361.Exact.FinalSignedTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness for the parameter-three packing prefix -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row24 Certificates.Row24Signed

/-- A prefix of step one and parameter three selects a checked width slice.
Equality forces its cost to reach the ramp, excluded throughout the archive. -/
theorem final_signed_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (ha₀ : (18 - 24 * s) / 77 ≤ a) (ha₁ : a ≤ (24 * s - 7) / 33)
    (has : (4 * s - 1) / 8 < a) (ham : a < 27 / 250)
    (hR : RArchiveCover a s) (D : PackingPrefix U S P a (s - 3 * a))
    (hd : D.d = 1) (hk : D.k = 3) (hp : 0 < P (s - 3 * a))
    (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a)) (heq : P s = (5 * s - 1) / 11) :
    False := by
  obtain ⟨slab, hslab, hmem⟩ := hR.three
  obtain ⟨cell, hcell, hc⟩ := Slab.coverCells (List.all_eq_true.mp threeRSlabs_ok slab hslab) hmem
  obtain ⟨strip, hst, rfl⟩ := List.mem_map.mp hcell
  have ha : 1 / 11 ≤ a := by linarith only [hs₁, ha₀]
  have ha' : 0 < a := by linarith only [ha]
  have hw := D.span_hi
  norm_num [hd, hk] at hw
  have hdvd : D.d ∣ 420 := by rw [hd]; exact one_dvd _
  obtain ⟨q, hq, hleft, hright⟩ :=
    packingDonor_threshold hP D.toPrefixDonor h420 hdvd ha hp
  let h := max 5 (q - 1)
  let c := strip.cell.withThreshold h
  have hh₀ : 5 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  obtain ⟨slice, hsl, hchecked, hlo, hhi⟩ :=
    widthChain_cover (w := D.b - a) (strip.checked h hh₀ hh₁) (by simp)
  have hcs := threeCell_constraints D.toPrefixDonor hd hk ha' (by linarith only [hs₁])
    hp hf (sub_le_iff_le_add.mpr hw) (c := c) hc (fun k hk' hkh => by
      change k ≤ h at hkh
      have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
      exact hright k (by omega) (by simpa [hk] using hk') (Subsingleton.elim _ _))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega)) hlo hhi
  cases he : slice.evidence with
  | empty ws =>
    have hz := witness_sound (cs := c.threeConstraints slice.lower slice.upper)
      (f := Form.const (-1)) (ws := ws) (by simpa only [WidthSlice.ok, he] using hchecked) hcs
    norm_num at hz
  | rows cert =>
    let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
    simp only [WidthSlice.ok, he] at hchecked
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    refine final_numeric_three hst hh₀ hh₁ hsl he (x := x) hs₀ hs₁ ha₀ ha₁ has ham hcs ?_
    refine (Certificate.tightWith (x := x) (P := P) hchecked hcs
      (fun t ht => hz t (ht.trans ha'.le)) ?_
      (by simpa only [val_cutoff, val_ramp, x] using heq)).1
    retain_signed_rows (profile_le_of_three_signed hP h420 ha' hs₁.le D.toPrefixDonor hd hk hp
      (sub_le_iff_le_add.mpr hw) D.top_limit
      ((D.members.and D.step_const).mono fun _ h => ⟨h.1.2.2, h.2.trans hd⟩) hchecked hcs)

end Erdos361.Reciprocal
