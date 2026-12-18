module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A7.Lev
import Erdos361.UpperBound.Anchors.A7.Main
import Erdos361.UpperBound.Rows.Row14.DonorLight
import Erdos361.UpperBound.Rows.Row14.Left
import Erdos361.UpperBound.Rows.Row14.Lev
import Erdos361.UpperBound.Rows.Row14.NearHalf
import Erdos361.UpperBound.Rows.Row14.Reversed
import Erdos361.UpperBound.Rows.T3.Truncate
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 14 on `[29/70, 4/9]`

On multiples of 30 with `s ∈ [29/70, 4/9]`, every standing profile of scale `0 < a ≤ s` has
`P(s) ≤ B = (3s - 1/2)/7`. The estimates at the two ends of the row also cover this strip:
reversed windows (`Row14.profile_le_reversed`, `Row14.profile_le_reversedReflect`), the
central argument (`Row14.profile_le_central`), the pure triple at period `2x`
(`Row14.profile_le_doublePeriod`), the donor shell at `1/3 + B`
(`Row14.profile_le_donorShell`), the mixed triangle (`Row14.profile_le_mixedWith`), anchor A7
(`A7.profile_le`, `A7.profile_le_lev`, and `Row14.profile_le_anchorShift` above `5/12`) and
Lev types (`Row14.profile_le_lev`). The cover of `[29/70, 4/9] × [1/16, s]` is a split tree of
40 leaves, each proved by `linarith`. The small-scale bound covers `a ≤ 1/16`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared

/-- **Anchor A7 at `5/12` and the site bound.** On multiples of 30 with `s ∈ [5/12, 27/64]` and
scale `a ≥ 5/36`, anchor A7 gives `P(5/12) ≤ 5/48`, and the shell `(5/12, s]` costs at most its
width, so `P(s) ≤ s - 5/16 ≤ (3s - 1/2)/7`. -/
theorem profile_le_anchorShift {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 5 / 12 ≤ s) (hhi : s ≤ 27 / 64) (ha : 5 / 36 ≤ a) : P s ≤ (3 * s - 1 / 2) / 7 := by
  have h := A7.profile_le hP (hS.mono fun _ hn => ⟨(by decide : 6 ∣ 30).trans hn.1, hn.2⟩)
    (s := 5 / 12) (by norm_num) le_rfl (by linarith)
  have := profile_sub_le hP.toIsProfile hlo
  linarith

set_option maxHeartbeats 2000000 in
/-- **Row 14 on `[29/70, 4/9]` along profiles.** On multiples of 30 with `s ∈ [29/70, 4/9]`, a
standing profile of scale `0 < a ≤ s` has `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 29 / 70 ≤ s) (hhi : s ≤ 4 / 9) (ha : 0 < a) (has : a ≤ s) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  have h30 := hS.mono fun _ hn => hn.1
  have hS6 : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ hn => ⟨(by decide : 6 ∣ 30).trans hn.1, hn.2⟩
  have hlo' : 2 / 5 ≤ s := by linarith
  have hhi' : s ≤ 11 / 24 := by linarith
  rcases le_total a (1 / 16) with h₁ | h₁
  · exact profile_le_ticket hP h30 hlo' hhi' ha h₁
  rcases le_total 0 (s - 5 / 12) with h | h
  · rcases le_total 0 (-2 / 5 * s + a) with h | h
    · exact (A7.profile_le_lev hP hS6 hlo' hhi (by linarith)
        (Or.inr ⟨(by linarith), (by linarith)⟩)).trans (by linarith)
    · rcases le_total 0 (a - 1 / 7) with h | h
      · rcases le_total 0 (3 / 7 * s - 2 / 3 * a - 1 / 14) with h | h
        · exact profile_le_doublePeriod hP h30 hhi' (by linarith) (by linarith)
        · rcases le_total 0 (s - 27 / 64) with h | h
          · exact profile_le_lev hP h30 (by linarith) hhi' (by linarith)
          · exact profile_le_anchorShift hP hS (by linarith) (by linarith) (by linarith)
      · rcases le_total 0 (a - 1 / 9) with h | h
        · rcases le_total 0 (72 / 7 * s + 19 * a - 47 / 7) with h | h
          · rcases le_total 0 (27 / 7 * s + 25 * a - 32507 / 7000) with h | h
            · exact profile_le_donorShell hP h30 (by linarith) hhi' (by linarith) (by linarith)
                (by linarith) (by linarith)
            · rcases le_total 0 (-4 / 7 * s - 3 / 2 * a + 3 / 7) with h | h
              · exact profile_le_reversedReflect 2 2 (τ := (1 + 3 * a) / 4)
                  hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
              · rcases le_total 0 (3 / 7 * s - a - 1 / 14) with h | h
                · exact profile_le_reversed 4 (δ := 0)
                    hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                · exact profile_le_mixedWith ((4 * s - 1 - 6 * a) / 7)
                    (2 * a - 2 * ((3 * s - 1 / 2) / 7) + (4 * s - 1 - 6 * a) / 7) hP h30 hlo' hhi'
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
          · rcases le_total 0 (-4 / 7 * s - 3 / 2 * a + 3 / 7) with h | h
            · rcases le_total 0 (3 / 7 * s + 5 / 4 * a - 9 / 28) with h | h
              · exact profile_le_reversedReflect 2 2 (τ := (1 + 3 * a) / 4)
                  hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
              · rcases le_total 0 (4 / 7 * s - 6 / 7 * a - 1 / 7) with h | h
                · exact profile_le_mixedWith ((4 * s - 1 - 6 * a) / 7)
                    (2 * a - 2 * ((3 * s - 1 / 2) / 7) + (4 * s - 1 - 6 * a) / 7) hP h30 hlo' hhi'
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                · exact profile_le_mixedWith 0
                    (2 * a - 2 * ((3 * s - 1 / 2) / 7)) hP h30 hlo' hhi'
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
            · exact profile_le_reversed 3 (δ := s - ((1 + 5 * a) / 4))
                hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · rcases le_total 0 (s - 7 / 4 * a - 1 / 4) with h | h
          · rcases le_total 0 (13 / 4 * a - 1 / 4) with h | h
            · rcases le_total 0 (-4 / 7 * s + 3 / 4 * a + 5 / 28) with h | h
              · exact profile_le_reversed 4 (δ := s - ((1 + 7 * a) / 4))
                  hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              · rcases le_total 0 (-4 / 7 * s - 2 * a + 3 / 7) with h | h
                · rcases le_total 0 (3 / 7 * s + 7 / 4 * a - 9 / 28) with h | h
                  · exact profile_le_reversedReflect 4 2 (τ := (1 + 7 * a) / 4)
                      hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                      (by push_cast; linarith) (by push_cast; linarith)
                      (by push_cast; linarith) (by push_cast; linarith)
                  · rcases le_total 0 (-s + 9 / 4 * a + 1 / 4) with h | h
                    · exact profile_le_reversed 5 (δ := 0)
                        hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                    · exact profile_le_reversed 5 (δ := s - ((1 + 9 * a) / 4))
                        hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                · rcases le_total 0 (11 / 4 * a - 1 / 4) with h | h
                  · rcases le_total 0 (-4 / 7 * s - 7 / 4 * a + 3 / 7) with h | h
                    · exact profile_le_reversedReflect 3 2 (τ := (1 + 5 * a) / 4)
                        hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                        (by push_cast; linarith) (by push_cast; linarith)
                        (by push_cast; linarith) (by push_cast; linarith)
                    · exact profile_le_central hP h30 hlo' hhi' (by linarith) (by linarith)
                        (by linarith) (by linarith)
                  · exact profile_le_reversed 5 (δ := 0)
                      hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            · rcases le_total 0 (-s + 7 * a) with h | h
              · rcases le_total 0 (-s + 11 / 4 * a + 1 / 4) with h | h
                · rcases le_total 0 (3 / 7 * s - 3 / 2 * a - 1 / 14) with h | h
                  · exact profile_le_reversed 6 (δ := 0)
                      hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                  · rcases le_total 0 (s - 9 / 4 * a - 1 / 4) with h | h
                    · exact profile_le_reversed 5 (δ := s - ((1 + 9 * a) / 4))
                        hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                    · exact profile_le_reversed 5 (δ := 0)
                        hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                · exact profile_le_reversed 6 (δ := s - ((1 + 11 * a) / 4))
                    hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              · exact profile_le_reversedReflect 5 3 (τ := 6 * a)
                  hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
          · rcases le_total 0 (3 / 7 * s - a - 1 / 14) with h | h
            · exact profile_le_reversed 4 (δ := 0)
                hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            · exact profile_le_mixedWith ((4 * s - 1 - 6 * a) / 7)
                (2 * a - 2 * ((3 * s - 1 / 2) / 7) + (4 * s - 1 - 6 * a) / 7) hP h30 hlo' hhi'
                (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases le_total 0 (-1 / 3 * s + a) with h | h
    · exact (A7.profile_le hP hS6 hlo' (by linarith) (by linarith)).trans (by linarith)
    · rcases le_total 0 (s - 7 / 4 * a - 1 / 4) with h | h
      · rcases le_total 0 (13 / 4 * a - 1 / 4) with h | h
        · rcases le_total 0 (-4 / 7 * s + 3 / 4 * a + 5 / 28) with h | h
          · exact profile_le_reversed 4 (δ := s - ((1 + 7 * a) / 4))
              hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          · exact profile_le_reversed 5 (δ := 0)
              hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · rcases le_total 0 (3 / 7 * s - 3 / 2 * a - 1 / 14) with h | h
          · exact profile_le_reversed 6 (δ := 0)
              hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          · rcases le_total 0 (-4 / 7 * s - 5 / 2 * a + 3 / 7) with h | h
            · rcases le_total 0 (3 / 7 * s + 11 / 2 * a - 4 / 7) with h | h
              · exact profile_le_reversedReflect 4 3 (τ := 5 * a)
                  hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
              · exact profile_le_reversed 5 (δ := s - ((1 + 9 * a) / 4))
                  hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            · exact profile_le_reversed 5 (δ := 0)
                hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · rcases le_total 0 (s - 5 / 4 * a - 1 / 4) with h | h
        · rcases le_total 0 (-4 / 7 * s + 1 / 2 * a + 5 / 28) with h | h
          · exact profile_le_reversed 3 (δ := s - ((1 + 5 * a) / 4))
              hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          · rcases le_total 0 (-4 / 7 * s - 7 / 4 * a + 3 / 7) with h | h
            · rcases le_total 0 (3 / 7 * s + 3 / 2 * a - 9 / 28) with h | h
              · exact profile_le_reversedReflect 3 2 (τ := (1 + 5 * a) / 4)
                  hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
              · exact profile_le_reversed 4 (δ := 0)
                  hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            · rcases le_total 0 (-4 / 7 * s + 6 / 7 * a + 1 / 7) with h | h
              · rcases le_total 0 (68 / 7 * s - 321 / 14 * a - 19 / 14) with h | h
                · exact profile_le_mixedWith 0
                    (2 * a - 2 * ((3 * s - 1 / 2) / 7)) hP h30 hlo' hhi'
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                · exact profile_le_reversedReflect 2 2 (τ := (1 + 3 * a) / 4)
                    hP h30 hlo' hhi' ha (by linarith) (by linarith) (by push_cast; linarith)
                    (by push_cast; linarith) (by push_cast; linarith)
                    (by push_cast; linarith) (by push_cast; linarith)
              · exact profile_le_mixedWith ((4 * s - 1 - 6 * a) / 7)
                  (2 * a - 2 * ((3 * s - 1 / 2) / 7) + (4 * s - 1 - 6 * a) / 7) hP h30 hlo' hhi'
                  (by linarith) (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith)
                  (by linarith) (by linarith) (by linarith) (by linarith)
        · exact profile_le_reversed 3 (δ := 0)
            hP h30 hlo' hhi' ha (by linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

/-- **Row 14 on `[29/70, 4/9]`.** On multiples of 30, the bound `(3s - 1/2)/7` holds for every
least positive member of scale at most `s`. -/
theorem scaledPrefixBound_strip {s : ℝ} (hlo : 29 / 70 ≤ s) (hhi : s ≤ 4 / 9) :
    ScaledPrefixBound 30 s ((3 * s - 1 / 2) / 7) 0 s :=
  T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha has hbad =>
    hbad.not_ge (profile_le_strip hP hS hlo hhi ha has)

end Erdos361.Row14
