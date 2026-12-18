module

public import Erdos361.Exact.ThirdExtendProfileRetained
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.PairCap
import Mathlib.Tactic.Linarith

/-!
# Interleaved periods at nineteen sixtieths

The terminal interval forbids a saturated pair at any actual
period. Use two periods to count the four windows at the cutoff.
The retained prefix has to fit in the sites above the minimum.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A strict excess over half a period would give a tail of multiples. -/
private theorem third_extend_pair {y : ℕ → ℕ} {Y u v : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (htail : P s - P (19 / 60) = s - 19 / 60) (hy : IsActualPeriod U S y Y)
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (hb : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! h
  have h2 := h60.mono fun _ hn => (by decide : 2 ∣ 60).trans hn
  obtain ⟨e, _, C, θ, ⟨k, hk⟩, _, _, hzero, _, _, hθ, _, hmem⟩ :=
    Shared.pairSaturation U S P a y Y u v _ hP h2 hy hu₀ hv₀ hb (by linarith) (sub_pos.mpr h)
  have : NeZero e := ⟨by omega⟩
  apply third_extend_tail (e := e) hP hl hu htail
  intro ε hε
  filter_upwards [hmem, hθ.eventually (gt_mem_nhds hε), hP.le_atTop (eventually_gt_atTop 0)]
    with n hn ht hn₀
  intro z hz hZ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  exact hn z (hz ▸ hzero) (by
    linarith [(div_lt_iff₀ hn').mp ht, mul_pos hy.pos hn'])

/-- The two pairs count the portion above the retained cutoff twice. -/
theorem third_extend_trim {y z : ℕ → ℕ} {Y Z : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (htail : P s - P (19 / 60) = s - 19 / 60) (hm : P (19 / 60) = 1 / 15)
    (hy : IsActualPeriod U S y Y) (hz : IsActualPeriod U S z Z)
    (hle : Y ≤ Z) (hb : 4 / 15 ≤ 2 * Y + Z) (ht : Y + Z < 4 / 15) :
    749 / 3000 < Y + Z ∧ 3 * (Y + Z) + 4 * a ≤ 1 ∧
      1 / 15 - (Y + Z) / 4 ≤ P (19 / 60 - (Y + Z)) := by
  have h₁ := third_extend_pair (u := 19 / 60 - Z) (v := 19 / 60) hP h60 hl hu htail hy
    (by linarith [hy.pos]) (by norm_num) (by linarith)
  have h₂ := third_extend_pair (u := 19 / 60 - Y) (v := 19 / 60) hP h60 hl hu htail hz
    (by linarith [hz.pos]) (by norm_num) (by linarith)
  unfold windowMass at h₁ h₂
  rw [show 19 / 60 - Z - Y = 19 / 60 - (Y + Z) by ring] at h₁
  rw [show 19 / 60 - Y - Z = 19 / 60 - (Y + Z) by ring] at h₂
  have hmass : 1 / 15 - (Y + Z) / 4 ≤ P (19 / 60 - (Y + Z)) := by linarith
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have ha : a ≤ 19 / 60 - (Y + Z) := by
    by_contra! h
    linarith [hzero _ h.le]
  refine ⟨?_, ?_, hmass⟩
  · by_contra! h
    have hcap := third_extend_retained hP h60 hl hu htail
      (show 67 / 1000 ≤ 19 / 60 - (Y + Z) by linarith) (by linarith)
    linarith
  · linarith [Shared.profile_sub_le hP.toIsProfile ha, hzero a le_rfl]

end Erdos361.Reciprocal
