module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row6.Assembly
import Erdos361.UpperBound.Rows.Row24.Basic
import Erdos361.UpperBound.Rows.Row24.Phase
import Erdos361.UpperBound.Rows.Row24.Small
import Erdos361.UpperBound.Rows.Row24.Windows
import Erdos361.UpperBound.Rows.T3.Truncate
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the assembly

Row 24 is `P(s) ≤ (5s - 1)/11` on multiples of 420 for `s ∈ [61/140, 4/9]`. Along an
ultrafilter the targets are eventually multiples of 4620, where row 6 applies, or eventually
prime to 11. On the second class zone Z1 (`a ≤ 1/400`), zone Z2 (`[1/400, 2/25]`) and the
large minima (`a ≥ 17/133`) are proved. The signed-phase bands cover the Z2 seams G7 and G6.
`holds_of_Z34` reduces the row to zones Z3 and Z4 (`[2/25, 17/133]`) on targets prime to 11.
`UpperPackingAssembly.lean` completes the proof. Truncation extends the bound to scale
zero. -/

@[expose] public section

namespace Erdos361.Row24

open Shared

/-- A bound of row 24 on a range of least scales, on multiples of 420 prime to 11. -/
def ZoneBound (lo hi : ℝ → ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → (∀ᶠ n in U, ¬ 11 ∣ n) →
    61 / 140 ≤ s → s ≤ 4 / 9 → lo s ≤ a → a ≤ hi s → P s ≤ (5 * s - 1) / 11

/-- **Row 24 along profiles, given the zone bounds.** -/
theorem profile_le_of_zones
    (hrow6 : (⟨4620, 37 / 84, 37 / 84, 0, 3 / 28⟩ : MiddleRow).Holds)
    (hG7 : ZoneBound (fun s => (20 * s - 4) / 77) (fun s => (24 * s - 7) / 55))
    (hG6 : ZoneBound (fun s => (10 * s - 2) / 33) (fun _ => 2 / 25))
    (hZ34 : ZoneBound (fun _ => 2 / 25) (fun _ => 17 / 133))
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) : P s ≤ (5 * s - 1) / 11 := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ hn => hn.1
  rcases eventually_class h420 with h4620 | h11
  · exact profile_le_4620 hrow6 hP (h4620.and (hS.mono fun _ hn => hn.2)) hs₀ hs₁
  rcases le_total a (1 / 400) with h₁ | h₁
  · exact profile_le_small hP h420 hs₀ hs₁ ha h₁
  rcases le_total a (2 / 25) with h₂ | h₂
  · exact profile_le_z2_of_seams hP h420 hs₀ hs₁ (hG7 U S P a s hP h420 h11 hs₀ hs₁)
      (hG6 U S P a s hP h420 h11 hs₀ hs₁) h₁ h₂
  rcases le_total a (17 / 133) with h₃ | h₃
  · exact hZ34 U S P a s hP h420 h11 hs₀ hs₁ h₂ h₃
  · exact profile_le_large hP h420 h₃ hs₀ hs₁

/-- **Row 24, given the zone bounds on targets prime to eleven.** -/
theorem holds_of_zones
    (hG7 : ZoneBound (fun s => (20 * s - 4) / 77) (fun s => (24 * s - 7) / 55))
    (hG6 : ZoneBound (fun s => (10 * s - 2) / 33) (fun _ => 2 / 25))
    (hZ34 : ZoneBound (fun _ => 2 / 25) (fun _ => 17 / 133)) :
    (⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h : ScaledPrefixBound 420 s ((5 * s - 1) / 11) 0 s :=
    T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha _ hbad =>
      hbad.not_ge (profile_le_of_zones Row6.holds hG7 hG6 hZ34 hP hS ha hs₀ hs₁)
  have h' := h.middleThreshold le_rfl le_rfl (by linarith) (by linarith) (by linarith)
  convert h' using 1
  ring

/-- **Row 24, given the bounds on Z3 and Z4 on targets prime to eleven.** -/
theorem holds_of_Z34 (hZ34 : ZoneBound (fun _ => 2 / 25) (fun _ => 17 / 133)) :
    (⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩ : MiddleRow).Holds :=
  holds_of_zones
    (fun _ _ _ _ _ hP h420 _ hs₀ hs₁ ha₀ ha₁ => profile_le_G7 hP h420 hs₀ hs₁ ha₀ ha₁)
    (fun _ _ _ _ _ hP h420 _ hs₀ hs₁ ha₀ ha₁ => profile_le_G6 hP h420 hs₀ hs₁ ha₀ ha₁) hZ34

end Erdos361.Row24
