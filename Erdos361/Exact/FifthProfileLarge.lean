module

public import Erdos361.Exact.FifthProfileData
import Erdos361.UpperBound.Anchors.A15.DonorGeometry
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minima on the fifth band

The width of the whole prefix is less than three times its mass.
Arity six excludes step two. At step one, arities six and seven
force one of the two full intervals.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open A15 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem fifth_large_geometry (D : FifthProfileData U S P a s)
    (ha : 5 / 42 < a) (G : DonorGeometry U S a s (P s)) :
    (a = 1 / 6 ∧ P s = s - 1 / 6) ∨
      (a = 1 / 7 ∧ P s = 1 / 42 ∧ G.step = 1 ∧ G.parameter = 1 ∧ G.span = 1 / 42) := by
  have hm := D.hm
  have hi := D.hi
  have hw := G.packing.1
  have hspan := G.packing.2.2
  have hw' : G.span < 3 * P s := by linarith
  have hdk : G.step * G.parameter < 3 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (G.step : ℝ) * G.parameter := by exact_mod_cast h
    linarith only [hw, hw', mul_le_mul_of_nonneg_right h' (show 0 ≤ P s by linarith)]
  obtain ⟨hd, hk⟩ := G.positive
  have hd' := Nat.le_mul_of_pos_right G.step hk
  have hk' := Nat.le_mul_of_pos_left G.parameter hd
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod G.step) = ((6 + 0 + 0 : ℕ) : ZMod G.step) * G.residue := by
    have hdiv : G.step ∣ 6 := by
      rcases (show G.step = 1 ∨ G.step = 2 by omega) with h | h <;> rw [h] <;> decide
    filter_upwards [D.hd] with n hn
    rw [(ZMod.natCast_eq_zero_iff n G.step).mpr (hdiv.trans ((by decide : 6 ∣ 420).trans hn)),
      (ZMod.natCast_eq_zero_iff (6 + 0 + 0) G.step).mpr hdiv, zero_mul]
  have h₆ := G.cannot_straddle 6 0 0 (by omega) hres
  have hd₁ : G.step = 1 := by
    by_contra h
    have hd₂ : G.step = 2 := by omega
    rw [hd₂] at hdk
    have hk₁ : G.parameter = 1 := by omega
    norm_num [hd₂, hk₁] at hw h₆
    rcases h₆ with h | h <;> linarith
  have : Subsingleton (ZMod G.step) := by rw [hd₁]; infer_instance
  have h₇ := G.cannot_straddle 7 0 0 (by omega)
    (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  rcases (show G.parameter = 1 ∨ G.parameter = 2 by omega) with hk₁ | hk₂
  · norm_num [hd₁, hk₁] at hw h₆ h₇
    rcases h₆ with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    rcases h₇ with h' | h'
    · exact Or.inr ⟨by linarith, by linarith, hd₁, hk₁, by linarith⟩
    linarith
  · norm_num [hd₁, hk₂] at hw h₆ h₇
    rcases h₆ with h | h <;> rcases h₇ with h' | h' <;> linarith

/-- Five copies of the lower interval leave no mass above one sixth. -/
private theorem fifth_large_gap (D : FifthProfileData U S P a s)
    (G : DonorGeometry U S a s (P s)) (ha : a = 1 / 7) (hm : P s = 1 / 42)
    (hd : G.step = 1) (hk : G.parameter = 1) (hw : G.span = 1 / 42) :
    P s = P (1 / 6) := by
  have : Subsingleton (ZMod G.step) := by rw [hd]; infer_instance
  apply T3.profile_eq_of_gap D.hP (by norm_num) D.hl.le
  intro l u hl hu
  have hgap := G.avoids_reflection D.hP (h := 5) (l := l) (u := u) (r := 0)
    (by omega) (by linarith [D.hu]) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    (by norm_num [ha, hw, hd, hk, hm]; linarith [D.hu])
    (by norm_num [ha, hw, hd, hk, hm]; linarith)
  exact hgap.mono fun _ h z hz => h z hz (Subsingleton.elim _ _)

/-- A minimum above five forty-seconds gives one of the two interval shapes. -/
theorem fifth_profile_large (D : FifthProfileData U S P a s) (ha : 5 / 42 < a) :
    FifthProfileShape U S P s := by
  obtain ⟨G, -⟩ := exists_donorGeometry_at_cutoff D.hP
    (by linarith [D.hl] : 0 ≤ s) (by linarith [D.hm]) D.hx
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  rcases fifth_large_geometry D ha G with ⟨ha', hm⟩ | ⟨ha', hm, hd, hk, hw⟩
  · exact Or.inl ⟨hm, hz _ ha'.ge⟩
  have hgap := fifth_large_gap D G ha' hm hd hk hw
  exact Or.inr (Or.inl ⟨hm, by rw [← hgap, hz _ ha'.ge, sub_zero, hm]⟩)

end Erdos361.Reciprocal
