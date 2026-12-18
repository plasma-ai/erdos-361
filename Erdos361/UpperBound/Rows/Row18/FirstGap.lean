module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row18.Donor
import Erdos361.UpperBound.Rows.Row18.MixedCaps
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Row 18: the first gap

On multiples of 210 with
`s ∈ [5/12, 3/7]` and a least positive member of scale `11s/40 ≤ a ≤ E = (9s - 2)/14`, suppose
`m = P(s) > s/4`. The mixed caps (`Row18.mixedCaps_le`) give `p = P(s - 2a) > r = s/3 - a`, and
the donor through `s - 2a` has span `w = b - a ≤ s - 3a = 3r`, so its step `d` and Lev parameter
`j` have `dj ≤ 2`.

- Type `(2, 1)` is `Row18.twoOne_false`.
- Type `(1, 2)`: the sevenfold interval holds the target.
- Type `(1, 1)`: seven and eight copies give `7a + 5w + 2p ≤ 1 ≤ 8a + 2w - 2p`. The doubled top
  through `2a` (`Row18.twoTop_short`) gives `2z₀ + P(2a) ≤ a`: a strict excess would leave
  `p ≤ 9r/8 - ε/4 ≤ r` with `ε = 1 - 2s - a ≥ r/2`. With the caps, `3m ≤ 2a + 2p + U` for the
  shell `U` on `[2a, s - a]`, and its reflection in `n - 3 max D` bounds `U` by
  `max(s - a - C₁, C₁ - 2a)`, `C₁ = (1 - 3b)/2`. The first branch is empty. On the second, the
  fivefold interval leaves no member in `(l, u) = (1 - 5a - 3w - 2p, 1 - 5a - 2w + 2p)`, and the
  part of it inside the top window that is symmetric about `C₀/2`, `C₀ = 1 - 3a`, has width at
  least `K = 3a + 4p - s`. So `2z₀ ≤ a - K` and `m ≤ s/4`.

Each of the sixteen pairs of endpoint pieces gives a linear inequality in `(s, a, p, w)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **Row 18 on the first gap**. On multiples of 210 with `s ∈ [5/12, 3/7]`, a standing
profile of scale `11s/40 ≤ a ≤ (9s - 2)/14` has `P(s) ≤ s/4`. -/
theorem profile_le_firstGap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 3 / 7) (has : 11 * s / 40 ≤ a) (haE : a ≤ (9 * s - 2) / 14) : P s ≤ s / 4 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  obtain ⟨hV, hU⟩ := mixedCaps_le hP h210 hlo (by linarith) hR (by linarith) (by linarith)
  have h3 := hzero (s - 2 * a - a) (by linarith)
  have hp : s / 3 - a < P (s - 2 * a) := by linarith
  -- The donor's Lev block.
  have hc0 : 0 ≤ s - 2 * a := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hyLim, hyev, hfill⟩ :=
    T3.prefixLevBlock hP hc0 (by linarith)
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P (s - 2 * a) by linarith)]
  have hit (k : ℕ) (hk : 2 * j ≤ k) (hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hL : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 2 * a) < 1)
      (hU : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 2 * a)) :
      False := by
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill k hk 1 1 hL hU).and (hP.omits.and hlat)).exists
    exact hnS (hn n hnl (by simp) (by simp))
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h1lat (k : ℕ) (ρ' : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ' :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · -- Type `(1, 1)`: Lev at seven and eight copies.
    have hU7 : 7 * a + 5 * (b - a) + 2 * P (s - 2 * a) ≤ 1 := by
      by_contra! h
      exact hit 7 (by norm_num) (h1lat 7 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hL8 : 1 ≤ 8 * a + 2 * (b - a) - 2 * P (s - 2 * a) := by
      by_contra! h
      exact hit 8 (by norm_num) (h1lat 8 ρ) (by push_cast; linarith) (by push_cast; linarith)
    -- The doubled top through `2a` carries at most one period.
    have hcap : 2 * (P s - P (s - a)) + (P (2 * a) - P (2 * a - a)) ≤ a := by
      by_contra! hΔ
      obtain ⟨e, q, he8, hq1, hq3, -, hEp⟩ := twoTop_short hP h210 ha (v := 2 * a) (by linarith)
        (by linarith) (by linarith) (by linarith) hΔ
      set Δ := 2 * (P s - P (s - a)) + (P (2 * a) - P (2 * a - a)) - a with hΔdef
      have heΔ := mul_nonneg (show (0 : ℝ) ≤ e by linarith) (show 0 ≤ Δ by linarith)
      have hM := mul_le_mul_of_nonneg_left
        (max_le_max (le_refl (0 : ℝ))
          (show s - 2 * a - (1 - (2 * s + 2 * a) + 2 * a + e * Δ) ≤ 3 * s - 2 * a - 1 by linarith))
        (show (0 : ℝ) ≤ q - 1 by linarith)
      have h₄ := mul_le_mul_of_nonneg_right he8
        (show 0 ≤ P (s - 2 * a) - (s / 3 - a) + (1 - 2 * s - a) / 3 by linarith)
      rcases max_cases 0 (3 * s - 2 * a - 1) with ⟨hmx, -⟩ | ⟨hmx, hg⟩ <;> rw [hmx] at hM
      · linarith [mul_le_mul_of_nonneg_right he8 (show 0 ≤ P (s - 2 * a) by linarith)]
      have h₃ := mul_le_mul_of_nonneg_right (show (q : ℝ) - 1 ≤ (e - 2) / 3 by linarith) hg.le
      linarith
    rw [show 2 * a - a = a by ring, hzero a le_rfl, sub_zero] at hcap
    -- The shell `[2a, s - a]` reflected in `n - 3 max D`.
    have hrefl := T3.shell_le_of_reflect_mem hP (y := fun n => 3 * y n) (Y := 3 * b)
      (s := s - a) (δ := s - 3 * a)
      (hyev.mono fun n hn => by simpa using (S n).nsmul_mem hn.1 3)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hyLim.const_mul 3)
      (by linarith) (by linarith)
    rw [show s - a - (s - 3 * a) = 2 * a by ring] at hrefl
    rcases max_cases (s - a - (1 - 3 * b) / 2) ((1 - 3 * b) / 2 - (s - a) + (s - 3 * a)) with
      ⟨hmx, -⟩ | ⟨hmx, -⟩ <;> rw [hmx] at hrefl
    · linarith
    -- The fivefold interval leaves the gap `(l, u)`.
    have hgap := T3.gap_of_fill hP (h := 1) (by push_cast; linarith) (hfill 5 (by norm_num))
      (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 5 * a - 3 * (b - a) - 2 * P (s - 2 * a) := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - 5 * a - 2 * (b - a) + 2 * P (s - 2 * a) := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = max (max l (s - a)) (max (1 - 3 * a - u) (1 - 3 * a - s)) :=
      ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (min u s) (min (1 - 3 * a - l) (1 - 3 * a - s + a)) :=
      ⟨_, rfl⟩
    -- Its symmetric part in the top window has width at least `K = 3a + 4p - s`.
    have hK : α + (3 * a + 4 * P (s - 2 * a) - s) ≤ β := by
      rw [hα, hβ]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
        refine add_le_of_le_sub_right (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;> linarith
    have hα₁ : l ≤ α := hα ▸ le_max_of_le_left (le_max_left _ _)
    have hα₂ : s - a ≤ α := hα ▸ le_max_of_le_left (le_max_right _ _)
    have hα₃ : 1 - 3 * a - u ≤ α := hα ▸ le_max_of_le_right (le_max_left _ _)
    have hα₄ : 1 - 3 * a - s ≤ α := hα ▸ le_max_of_le_right (le_max_right _ _)
    have hβ₁ : β ≤ u := hβ ▸ min_le_of_left_le (min_le_left _ _)
    have hβ₂ : β ≤ s := hβ ▸ min_le_of_left_le (min_le_right _ _)
    have hβ₃ : β ≤ 1 - 3 * a - l := hβ ▸ min_le_of_right_le (min_le_left _ _)
    have hβ₄ : β ≤ 1 - 3 * a - s + a := hβ ▸ min_le_of_right_le (min_le_right _ _)
    have hz := T3.windowMass_le_of_gap 3 hP ha (m := fun _ => 0) (μ := 0) (t := s) (c₁ := l)
      (c₂ := u) (Eventually.of_forall fun n => (S n).zero_mem) (by simp)
      (fun lo hi h₁ h₂ => hgap lo hi (by push_cast; linarith) (by push_cast; linarith))
      (by linarith) (by linarith) (by linarith) hα₂ hβ₂ (by push_cast; linarith)
      (by push_cast; linarith) hα₁ hβ₁ (by push_cast; linarith) (by push_cast; linarith)
    simp only [windowMass] at hz
    linarith
  · -- Type `(1, 2)`: the sevenfold interval holds the target.
    exact hit 7 (by norm_num) (h1lat 7 ρ) (by push_cast; linarith) (by push_cast; linarith)
  · -- Type `(2, 1)`.
    exact twoOne_false hP h210 hlo (by linarith) hR has haE hV hU hbc hwLo
      (hyev.mono fun n hn => hn.1) hyLim fun k hk lo hi h₁ h₂ =>
        hfill k (by omega) lo hi (by push_cast; linarith) (by push_cast; linarith)

end Erdos361.Row18
