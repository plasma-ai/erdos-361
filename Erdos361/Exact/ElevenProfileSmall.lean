module

public import Erdos361.Exact.ElevenProfileDefs
public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.Exact.ElevenProfileSmallCaps
import Erdos361.Exact.ElevenProfileSmallWindows
import Erdos361.Certificates.Row20SmallMesh.Data
import Erdos361.UpperBound.Anchors.A15.PureSixGates
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding small minimum scales at the order-eleven tie

Below 1/135 a finite reversal suffices, even at zero limiting scale.
Above it the checked mesh gives the same comparison at the anchor.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

/-- At small scales a profile reaching the three-tenths bound either
obeys the anchor bound or has full density in the zero class. -/
theorem eleven_profile_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hex : benchmark < P anchor)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ right → P t ≤ sparseScore t)
    (har : a ≤ shortStart) (hloss : ¬ElevenFull U S 11) : False := by
  apply hex.not_ge
  rcases le_total a (1 / 135) with ha | ha
  · have hpos : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun _ => by positivity)
    have hprefix := hsparse (1 / 3 - anchor) (by norm_num [anchor]) (by norm_num [anchor, right])
    have hrem := eleven_tiny_remainder eleven_profile_small_caps_tiny hP hS hm hloss hex hpos ha
    linarith only [tiny_score_lt, hprefix, hrem]
  · obtain ⟨k, d, price, hk, hd₀, hd₁, hbud, hprice, hq, hscore⟩ :=
      Erdos361.Certificates.Row20SmallMesh.cover a ha har
    have htrip := eleven_mesh_tripled eleven_profile_small_caps_small hP hS hm hloss hex ha har
    have hsix := smallMeshSixfold U S P a hP hS ha har hex
    have hb := (Shared.profile_monotone hP.toIsProfile hq).trans
      (hsparse (1 / 30) le_rfl (by norm_num [right]))
    exact (smallMeshCell_profile_le hP (by linarith only [ha]) hk hd₀ hd₁ hbud hprice hb
      htrip hsix).trans hscore

end Erdos361.Reciprocal
