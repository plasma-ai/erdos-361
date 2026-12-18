module

public import Erdos361.UpperBound.Rows.Row5.WindowPieces
public import Erdos361.UpperBound.Rows.T1.Assembly
import Erdos361.UpperBound.Anchors.A4.Large
import Erdos361.UpperBound.Anchors.A4.Tail
import Erdos361.UpperBound.Anchors.A4.UpperWords
import Erdos361.UpperBound.Anchors.A4.WedgeAssembly
import Erdos361.UpperBound.General.JoinAssembly
import Erdos361.UpperBound.Rows.Row5.QuarterBridge
import Erdos361.UpperBound.Rows.Row5.Small
import Erdos361.UpperBound.Rows.T3.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 5 and the A4 profile bound

Join the A4 wedge, join and high ranges at the same terminal cutoff. The proof uses the two
class caps, the signed-phase cells and the positive scales below `1/24` on multiples of
4620. -/

@[expose] public section

open Filter

namespace Erdos361.Row5

open Shared

/-- The pair cap at every actual period under excess at the Row 5 cutoff. -/
def FullCap (d : ℕ) (lo : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ},
    StandingProfile U S P a → (∀ᶠ n in U, d ∣ n) → lo ≤ a → 1 / 10 < P (59 / 140) →
    IsActualPeriod U S y Y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2)

/-- The signed-phase cells may use the cap at an arbitrary actual period. -/
structure MiddleBounds : Prop where
  cells : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) →
    (∀ {Y : ℝ} {y : ℕ → ℕ}, IsActualPeriod U S y Y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2)) →
    ((223 / 5000 ≤ a ∧ a ≤ 23 / 500) ∨ (999 / 20000 ≤ a ∧ a ≤ 517 / 10000) ∨
      (333 / 5000 ≤ a ∧ a ≤ 143 / 2000) ∨ (2 / 25 ≤ a ∧ a ≤ 429 / 5000) ∨
      (58 / 625 ≤ a ∧ a ≤ 953 / 10000)) → P (59 / 140) ≤ 1 / 10

/-- The small-scale window cells on multiples of 4620. -/
def SmallBound : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
    5518 / 1289925 ≤ a → a ≤ 1 / 24 → P (59 / 140) ≤ 1 / 10

/-- The full cap at an actual period implies the cap in the zero surcharge range. -/
private theorem windowPairCap_of_full {d : ℕ} {lo : ℝ} (hcap : FullCap d lo)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, d ∣ n) (ha : lo ≤ a)
    (hexcess : 1 / 10 < P (59 / 140)) (hy : IsActualPeriod U S y Y) :
    WindowPairCap P Y := by
  intro u v hu hv huv
  have h := hcap hP hclass ha hexcess hy u v hu hv
  rw [max_eq_left (by linarith : u + v - (1 + Y) / 2 ≤ 0), add_zero] at h
  exact h

/-- The cap-free A4 ranges from `7/60` upward. -/
theorem profile_le_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 7 / 60 ≤ a) : P (59 / 140) ≤ 1 / 10 := by
  rcases le_total a (23 / 196) with h₁ | h₁
  · exact A4.profile_le_wedge hP h420 ha h₁
  rcases le_total a (25 / 196) with h₂ | h₂
  · exact join_profile_le hP h420 h₁ h₂
  · exact A4.profile_le_high hP h420 h₂

/-- The A4 terminal bound from `3/70`, given its cap and the remaining middle ranges. -/
theorem profile_le_A4 (hcap : FullCap 420 (3 / 70)) (hmid : MiddleBounds)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 3 / 70 ≤ a) :
    P (59 / 140) ≤ 1 / 10 := by
  rcases le_total (7 / 60) a with hhigh | hhigh
  · exact profile_le_high hP h420 hhigh
  refine le_of_not_gt fun hexcess => ?_
  have hleast : WindowPairCap P a := windowPairCap_of_full hcap hP h420 ha hexcess
    (leastPositive_actualPeriod hP (by linarith))
  rcases le_total (1 / 9) a with hU | hU
  · exact hexcess.not_ge (A4.profile_le_pieceU hP h420 hleast hU hhigh)
  rcases le_or_gt (59 / 560) a with hL | hL
  · exact hexcess.not_ge (A4.profile_le_pieceL hP h420 hleast hL hU)
  rcases le_total (93 / 910) a with hQB | hQB
  · exact hexcess.not_ge (profile_le_quarterBridge hP h420 hleast hQB hL)
  rcases le_total (103 / 1015) a with hQ | hQ
  · exact hexcess.not_ge (profile_le_quarterBridgeLower hP h420 hleast hQ hQB)
  have hlow : 1 / 24 ≤ a := by linarith
  apply hexcess.not_ge
  rcases le_total a (223 / 5000) with h₁ | h₁
  · exact profile_le_windowPieces hP hleast hlow (Or.inl h₁)
  rcases le_total a (23 / 500) with h₂ | h₂
  · exact hmid.cells hP h420 (fun hy => hcap hP h420 ha hexcess hy) (Or.inl ⟨h₁, h₂⟩)
  rcases le_total a (999 / 20000) with h₃ | h₃
  · exact profile_le_windowPieces hP hleast hlow (Or.inr (Or.inl ⟨h₂, h₃⟩))
  rcases le_total a (517 / 10000) with h₄ | h₄
  · exact hmid.cells hP h420 (fun hy => hcap hP h420 ha hexcess hy) (Or.inr (Or.inl ⟨h₃, h₄⟩))
  rcases le_total a (333 / 5000) with h₅ | h₅
  · exact profile_le_windowPieces hP hleast hlow (Or.inr (Or.inr (Or.inl ⟨h₄, h₅⟩)))
  rcases le_total a (143 / 2000) with h₆ | h₆
  · exact hmid.cells hP h420 (fun hy => hcap hP h420 ha hexcess hy) (Or.inr (Or.inr (Or.inl ⟨h₅, h₆⟩)))
  rcases le_total a (2 / 25) with h₇ | h₇
  · exact profile_le_windowPieces hP hleast hlow (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₆, h₇⟩))))
  rcases le_total a (429 / 5000) with h₈ | h₈
  · exact hmid.cells hP h420 (fun hy => hcap hP h420 ha hexcess hy) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₇, h₈⟩))))
  rcases le_total a (58 / 625) with h₉ | h₉
  · exact profile_le_windowPieces hP hleast hlow
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₈, h₉⟩)))))
  rcases le_total a (953 / 10000) with h₁₀ | h₁₀
  · exact hmid.cells hP h420 (fun hy => hcap hP h420 ha hexcess hy) (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₉, h₁₀⟩))))
  · exact profile_le_windowPieces hP hleast hlow
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁₀, hQ⟩)))))

/-- The Row 5 terminal on multiples of 4620, given the bounds. -/
theorem profile_le_of_bounds (hcap420 : FullCap 420 (3 / 70)) (hcap4620 : FullCap 4620 (1 / 24))
    (hmid : MiddleBounds) (hsmall : SmallBound)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) : P (59 / 140) ≤ 1 / 10 := by
  rcases le_total a (5518 / 1289925) with hs | hs
  · exact profile_le_small hP h4620 ha hs
  rcases le_total a (1 / 24) with hlo | hlo
  · exact hsmall hP h4620 hs hlo
  rcases le_total a (3 / 70) with hhi | hhi
  · refine le_of_not_gt fun hexcess => ?_
    have hleast := windowPairCap_of_full hcap4620 hP h4620 hlo hexcess
      (leastPositive_actualPeriod hP ha)
    exact hexcess.not_ge (profile_le_windowPieces hP hleast hlo (Or.inl (by linarith)))
  · have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
    exact profile_le_A4 hcap420 hmid hP h420 hhi

/-- The fixed-cutoff row, given the A4 and Row 5 bounds. -/
theorem holds_of_bounds (hcap420 : FullCap 420 (3 / 70)) (hcap4620 : FullCap 4620 (1 / 24))
    (hmid : MiddleBounds) (hsmall : SmallBound) :
    (⟨4620, 59 / 140, 59 / 140, 0, 1 / 10⟩ : MiddleRow).Holds := by
  apply T1.middleRow_of_scaled (by norm_num) (by norm_num)
  · norm_num
  · intro s hs₀ hs₁
    norm_num at hs₀ hs₁ ⊢
    have hs : s = 59 / 140 := le_antisymm hs₁ hs₀
    subst s
    exact T3.scaledPrefixBound_of_pos (by norm_num) fun _ _ _ _ hP hS ha _ hbad =>
      hbad.not_ge (profile_le_of_bounds hcap420 hcap4620 hmid hsmall hP (hS.mono fun _ hn => hn.1) ha)

end Erdos361.Row5
