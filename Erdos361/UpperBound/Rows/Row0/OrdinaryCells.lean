module

public import Erdos361.UpperBound.Rows.Row0.PureWindowCover
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row0.FixedTop
import Erdos361.UpperBound.Rows.Row0.MixedPacking
import Erdos361.UpperBound.Rows.Row0.FivefoldWindow
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Ordinary Kneser cells for the central scale range -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- The site charge for the part of the original window above its pure-word budget. -/
def PureWindowCell.trim (c : PureWindowCell) : ℚ :=
  max 0 (7 / 30 - (c.index : ℚ) * c.lo - (1 + c.lo) / c.arity)

/-- The usable window inequalities on the central range, under strict excess. -/
structure OrdinaryWindows (a : ℝ) (W : ℕ → ℝ) : Prop where
  top : W 0 ≤ a / 4
  group : ∀ j g : ℕ, 0 < g → (g : ℝ) * a < 7 / 30 → (j : ℝ) * a ≤ 7 / 30 →
    ∑ i ∈ Finset.range g, W (j + i) ≤ 4 * g * a / 19 +
      max 0 (7 / 30 - j * a - (1 + g * a) / 5)
  mixed : ∀ j h : ℕ, 1 ≤ h → (j : ℝ) * a ≤ 7 / 30 →
    4 * (7 / 30) + h * (7 / 30 - j * a) ≤ 1 + a →
    4 * W 0 + h * W j ≤ (1 + ((h : ℝ) + 2) / 64) * a
  site : ∀ j : ℕ, W j ≤ max 0 (7 / 30 - ((j : ℝ) + 1) * a)
  pure : ∀ c : PureWindowCell, (c.lo : ℝ) ≤ a → a ≤ (c.hi : ℝ) → c.capValid →
    W c.index ≤ ((c.cap + c.trim : ℚ) : ℝ)

/-- A trimmed pure word pays only for the sites between the budgeted and original cutoffs. -/
theorem ordinary_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30))
    (hlo : 11 / 1000 ≤ a) (hhi : a ≤ 2 / 45) :
    OrdinaryWindows a (fun i => windowMass P a (7 / 30 - (i : ℝ) * a)) := by
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  have hprefix : ∀ᶠ n in U, leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
    filter_upwards [hy.tendsto.eventually (gt_mem_nhds (show a < 7 / 30 by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    exact Nat.le_floor ((div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le
  obtain ⟨-, hLip, -⟩ := Shared.windowMassBounds U S P _ a hP.toIsProfile hy
  have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hzero (t : ℝ) (ht : t ≤ a) : windowMass P a t = 0 := by
    rw [windowMass, hz t ht, hz (t - a) (by linarith), sub_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using fixed_top_cap hP hdiv hex hlo hhi
  · intro j g hg hg₁ _
    let t : ℝ := 7 / 30 - (j : ℝ) * a
    have hperiod := Row3.mesh_period hP ha hg
    have hsites : ∀ᶠ n in U, g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ := by
      filter_upwards [hperiod.tendsto.eventually (gt_mem_nhds hg₁),
        hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
      exact Nat.le_floor ((div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le
    let u : ℝ := min t ((1 + g * a) / 5)
    have hu : u ≤ t := min_le_left _ _
    have hw : windowMass P (g * a) u ≤ 4 * (g * a) / 19 := by
      have haY : a ≤ (g : ℝ) * a := le_mul_of_one_le_left ha.le
        (by exact_mod_cast (show 1 ≤ g from hg))
      apply fivefold_window_le hP hdiv hex hlo hhi hg (fun _ => rfl) hperiod haY hg₁ hsites
      linarith only [min_le_right t ((1 + (g : ℝ) * a) / 5)]
    have hf (i : ℕ) : 7 / 30 - ((j + i : ℕ) : ℝ) * a = t - (i : ℝ) * a := by
      dsimp [t]
      push_cast
      ring
    simp only [hf, sum_windowMass_range]
    have hlip := (Shared.windowMassBounds U S P _ _ hP.toIsProfile hperiod).2.1 u t hu
    have hfee : t - u ≤ max 0 (t - (1 + g * a) / 5) := by
      rcases le_total t ((1 + g * a) / 5) with h | h
      · rw [show u = t from min_eq_left h, sub_self]
        exact le_max_left _ _
      · rw [show u = (1 + g * a) / 5 from min_eq_right h]
        exact le_max_right _ _
    change windowMass P (g * a) t ≤ 4 * g * a / 19 + max 0 (t - (1 + g * a) / 5)
    linarith
  · intro j h hh hj hbudget
    simpa using mixed_window_packing hP hdiv hex hlo hhi hh hj hbudget
  · intro j
    rcases le_total (7 / 30 - (j : ℝ) * a) a with ht | ht
    · rw [hzero _ ht]
      exact le_max_left _ _
    · have h := hLip a _ ht
      rw [hzero a le_rfl] at h
      exact le_max_of_le_right (by linarith)
  · intro c h₀ h₁ hc
    let t : ℝ := 7 / 30 - (c.index : ℝ) * a
    let u : ℝ := min t ((1 + a) / c.arity)
    have hh : (0 : ℝ) < c.arity := Nat.cast_pos.mpr (by have := hc.1; omega)
    have hcap := (Rat.cast_le (K := ℝ)).mpr hc.2.1
    push_cast at hcap
    have hhi₀ := ha.le.trans h₁
    have hcap₀ : 0 ≤ (c.cap : ℝ) := (by positivity : 0 ≤ (c.hi : ℝ) *
      (1 + (c.extra : ℝ) / 512) / c.arity).trans hcap
    have hu : u ≤ t := min_le_left _ _
    have hshort : windowMass P a u ≤ (c.cap : ℝ) := by
      rcases le_total u a with hut | hut
      · simpa [hzero u hut] using hcap₀
      · have hbud := (le_div_iff₀ hh).mp (min_le_right t ((1 + a) / c.arity))
        exact c.window_le_at hP hdiv ha h₀ h₁ hut hu (by linarith) hc hex hlo hhi hprefix
    have hfee : t - u ≤ (c.trim : ℝ) := by
      rw [PureWindowCell.trim, Rat.cast_max]
      push_cast
      rcases le_total t ((1 + a) / c.arity) with ht | ht
      · rw [show u = t from min_eq_left ht, sub_self]
        exact le_max_left _ _
      · rw [show u = (1 + a) / c.arity from min_eq_right ht]
        have hi := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (c.index : ℝ) by positivity)
        exact le_max_of_le_right (sub_le_sub (by dsimp [t]; linarith)
          (div_le_div_of_nonneg_right (by linarith) hh.le))
    have hdiff := hLip u t hu
    rw [Rat.cast_add]
    change windowMass P a t ≤ (c.cap : ℝ) + (c.trim : ℝ)
    linarith

/-- A window comparison on a closed cell gives its scaled prefix bound. -/
theorem ordinary_cell {lo hi : ℝ} {n : ℕ} (hl : 11 / 1000 ≤ lo) (hr : hi ≤ 2 / 45)
    (hstop : 7 / 30 ≤ ((n : ℝ) + 1) * lo)
    (hcell : ∀ (a : ℝ) (W : ℕ → ℝ), lo ≤ a → a ≤ hi → OrdinaryWindows a W →
      ∑ i ∈ Finset.range n, W i ≤ 1 / 30) :
    ScaledPrefixBound 60060 (7 / 30) (1 / 30) lo hi := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha₀ ha₁ hex
  have hsum := windowTelescoping hP (7 / 30) n (by
    nlinarith only [hstop, mul_le_mul_of_nonneg_left ha₀ (show 0 ≤ (n : ℝ) + 1 by positivity)])
  apply hex.not_ge
  rw [hsum]
  apply hcell _ _ ha₀ ha₁
  exact ordinary_windows hP (hS.mono fun _ hn => hn.1) hex
    (hl.trans ha₀) (ha₁.trans hr)

end Erdos361.Row0
