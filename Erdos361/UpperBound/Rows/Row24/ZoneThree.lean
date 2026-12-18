module

public import Erdos361.UpperBound.Rows.Row24.Main
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row24.Cap
import Erdos361.UpperBound.Rows.Row24.Elementary
import Erdos361.UpperBound.Rows.Row24.Phase
import Erdos361.UpperBound.Rows.Row24.PhaseCover
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: the Z3 cover

The elementary pieces and signed-phase bands cover Z3 outside the packing band O.
The quarter bridge extends to its endpoint by increasing the cutoff at a fixed least scale.
At the right edge the four-window bound applies directly.
-/

@[expose] public section

namespace Erdos361.Row24

open Shared Erdos361.Certificates.Row24Phase

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The quarter bridge on its closed interval. -/
theorem profile_le_QB_closed (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (ha₀ : (5 * s - 1) / 11 ≤ a) (ha₁ : a ≤ s / 4) :
    P s ≤ (5 * s - 1) / 11 := by
  rcases lt_or_ge (4 * a) s with hlt | hge
  · exact profile_le_QB hP h420 hcap hs₀ ha₀ hlt
  have heq : s = 4 * a := by linarith
  rcases lt_or_eq_of_le hs₁ with hs | rfl
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ := min ε ((1 - 9 * a) / 5)
    have hδ : 0 < δ := lt_min hε (by linarith)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδa : δ ≤ (1 - 9 * a) / 5 := min_le_right _ _
    have hmono := profile_monotone hP.toIsProfile (show s ≤ s + δ by linarith)
    have h := profile_le_QB hP h420 hcap (s := s + δ) (by linarith) (by linarith)
      (by linarith)
    linarith
  · have h := windowBound hP (by linarith) hcap (4 / 9) 4 (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    norm_num at h ⊢
    linarith

/-- The two sides of the Bx triangle, covered by the signed-phase trapezoids. -/
private theorem profile_le_Bx (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha : 2 / 25 ≤ a) (hleft : a ≤ (24 * s - 7) / 44)
    (hright : a ≤ (15 - 20 * s) / 77) : P s ≤ (5 * s - 1) / 11 := by
  rcases le_or_gt s (109 / 248) with hs | hs
  · exact band_le hP h420 hcap bandBx_ok coverBxLeft_ok
      (by norm_num; linarith) (by norm_num; linarith) (by linarith)
      (by norm_num [Line.val, loBxLeft]; linarith) (by norm_num [Line.val, hiBxLeft]; linarith)
  · have hsmax : s ≤ 221 / 500 := by linarith
    exact band_le hP h420 hcap bandBx_ok coverBxRight_ok
      (by norm_num; linarith) (by norm_num; linarith) (by linarith)
      (by norm_num [Line.val, loBxRight]; linarith) (by norm_num [Line.val, hiBxRight]; linarith)

/-- The BT triangle closes the upper part of the band between E5 and E3. -/
private theorem profile_le_BT (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs : s ≤ 4 / 9) (ha : 27 / 250 ≤ a)
    (ha' : a ≤ (24 * s - 7) / 33) : P s ≤ (5 * s - 1) / 11 :=
  band_le hP h420 hcap bandBT_ok coverBT_ok
    (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (by norm_num [Line.val, loBT]; linarith) (by norm_num [Line.val, hiBT]; linarith)

/-- The Z3 cover, given the packing band O. -/
theorem zoneBound_Z3_of_packing
    (hO : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → (∀ᶠ n in U, ¬ 11 ∣ n) →
      61 / 140 ≤ s → s ≤ 4 / 9 → (18 - 24 * s) / 77 < a →
      a < min ((24 * s - 7) / 33) (27 / 250) → P s ≤ (5 * s - 1) / 11) :
    ZoneBound (fun _ => 2 / 25) (fun s => s / 4) := by
  intro U S P a s hP h420 h11 hs₀ hs₁ ha₀ ha₁
  by_contra! hB
  have hcap := windowPairCap hP h420 hs₀ hs₁ hB (by linarith)
  apply hB.not_ge
  rcases le_or_gt a ((4 * s - 1) / 9) with hT | hT
  · rcases le_or_gt ((24 * s - 7) / 44) a with hlow | hlow
    · exact profile_le_T5 hP hcap hs₀ hs₁ hlow hT
    rcases le_or_gt ((15 - 20 * s) / 77) a with hE | hE
    · exact profile_le_E2 hP hcap hs₀ hs₁ hE (by linarith)
    · exact profile_le_Bx hP h420 hcap ha₀ hlow.le hE.le
  rcases le_or_gt a ((20 * s - 4) / 55) with hW | hW
  · exact profile_le_W5 hP hcap hs₀ hs₁ hT.le hW
  rcases le_or_gt a ((4 + 2 * s) / 55) with hB₁ | hB₁
  · exact profile_le_B1 hP h420 hs₀ hs₁ hW.le hB₁
  rcases le_or_gt a ((7 - 2 * s) / 66) with hE₄ | hE₄
  · exact profile_le_E4 hP hcap hs₀ hs₁ (by linarith) hE₄
  rcases le_or_gt a ((15 - 20 * s) / 66) with hB₂ | hB₂
  · exact profile_le_B2 hP h420 hs₀ hs₁ hE₄.le hB₂
  rcases le_or_gt a ((18 - 24 * s) / 77) with hE₅ | hE₅
  · exact profile_le_E5 hP hcap hs₀ hs₁ hB₂.le hE₅
  rcases le_or_gt ((5 * s - 1) / 11) a with hQB | hQB
  · exact profile_le_QB_closed hP h420 hcap hs₀ hs₁ hQB ha₁
  rcases le_or_gt ((24 * s - 7) / 33) a with hE₃ | hE₃
  · exact profile_le_E3 hP hcap hs₀ hE₃ hQB.le
  rcases le_or_gt (27 / 250) a with htail | htail
  · exact profile_le_BT hP h420 hcap hs₁ htail hE₃.le
  · exact hO U S P a s hP h420 h11 hs₀ hs₁ hE₅ (lt_min hE₃ htail)

/-- Combine the closed Z3 interval and the strictly higher part of Z4. -/
theorem holds_of_Z3_Z4
    (hZ3 : ZoneBound (fun _ => 2 / 25) (fun s => s / 4))
    (hZ4 : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → (∀ᶠ n in U, ¬ 11 ∣ n) →
      61 / 140 ≤ s → s ≤ 4 / 9 → s / 4 < a → a ≤ 17 / 133 → P s ≤ (5 * s - 1) / 11) :
    (⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩ : MiddleRow).Holds := by
  apply holds_of_Z34
  intro U S P a s hP h420 h11 hs₀ hs₁ ha₀ ha₁
  rcases le_or_gt a (s / 4) with h | h
  · exact hZ3 U S P a s hP h420 h11 hs₀ hs₁ ha₀ h
  · exact hZ4 U S P a s hP h420 h11 hs₀ hs₁ h ha₁

end Erdos361.Row24
