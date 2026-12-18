module

public import Erdos361.Exact.FifthRiseData
import Erdos361.Exact.FifthRiseProjection
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row6.O2UnitRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The last two windows on the rise to two fifths

Pair, triple and fourfold bounds force a short donor. Its fifth and
sixth intervals leave only step and parameter one. Reflection in
the fourth interval then forces its doubles to fill up to two fifths.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- If only one window contributes, a triple from the whole prefix hits the target. -/
private theorem fifth_rise_whole (D : FifthRiseData U S P a r s) (ha : 3 * P r ≤ a) :
    False := by
  have hm := D.hm
  have hl := D.hl
  have hr := D.hr
  have hp : 0 < P r := by linarith
  obtain ⟨X⟩ := A10.exists_prefixDonor D.hP (by linarith) hp
  have htop := X.b_le
  have hspan := X.span
  have hdk : X.d * X.k ≤ 1 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd := X.d_pos
  have hk := X.k_pos
  have hd₁ := (Nat.le_mul_of_pos_right _ hk).trans hdk
  have hk₁ := (Nat.le_mul_of_pos_left _ hd).trans hdk
  obtain ⟨hd', hk'⟩ : X.d = 1 ∧ X.k = 1 := by omega
  have h₃ := X.no_straddle_of_dvd D.hP (h := 3) (by omega) (by simp [hd'])
    (Eventually.of_forall fun _ => by simp [hd'])
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₃
  norm_num [hd', hk'] at hspan
  linarith [h₃ (by linarith)]

/-- The first window has enough mass to force a donor of type at most two. -/
private theorem fifth_rise_windows (D : FifthRiseData U S P a r s) (ha : r ≤ 3 * a) :
    0 < P (r - a) ∧ 3 / 20 < a ∧
      (1 / 30 ≤ P (r - a) ∨ 3 * (P r - P (r - a)) ≤ a) := by
  have hm := D.hm
  have hl := D.hl
  have hr := D.hr
  have h₀ : 0 ≤ r - a := by
    by_contra! h
    linarith [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale r (by linarith)]
  have h₁ : 1 / 30 ≤ P (r - a) ∨ 3 * (P r - P (r - a)) ≤ a := by
    rcases le_total (3 * r) (1 + a) with hb | hb
    · have h := fifth_rise_triple D (u := r) (v := r) (by linarith) (by linarith) (by linarith)
      unfold windowMass at h
      exact Or.inr (by linarith)
    · let t := (1 + a - r) / 2
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have h := fifth_rise_triple D ht ht (by dsimp [t]; linarith)
      have hsite := profile_sub_le D.hP.toIsProfile (show t ≤ r by dsimp [t]; linarith)
      have hmono := profile_monotone D.hP.toIsProfile (show t - a ≤ r - a by dsimp [t]; linarith)
      unfold windowMass at h
      left
      linarith [show 2 * t = 1 + a - r by dsimp [t]; ring]
  have hp : 0 < P (r - a) := by
    by_contra! h
    apply fifth_rise_whole D
    rcases h₁ with h | h <;> linarith
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (r - a - a) (by linarith)
  have hpair := fifth_rise_pair D (r - a) (r - a) h₀ h₀ (by linarith)
  rw [windowMass, hz] at hpair
  have hfour := fifth_rise_projection_word D [r - a, r - a, r - a] (by simp [h₀])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    windowMass, hz, sub_zero] at hfour
  refine ⟨hp, ?_, h₁⟩
  rw [add_max] at hfour
  rcases h₁ with h | h <;> rcases le_max_iff.mp hfour with h' | h' <;> linarith

/-- At step and parameter one the reflected fourth interval makes a gap
below the top window. Pair the rest about half the target less the minimum. -/
private theorem fifth_rise_unit (D : FifthRiseData U S P a r s)
    (X : A10.PrefixDonor U S P a (r - a)) (hd : X.d = 1) (hk : X.k = 1)
    (hw : X.b - a ≤ 2 * P (r - a)) (hp : 0 < P (r - a)) (ha : 3 / 20 < a)
    (h₁ : 1 / 30 ≤ P (r - a) ∨ 3 * (P r - P (r - a)) ≤ a) :
    P (2 / 5) = 1 / 10 := by
  have hm := D.hm
  have hl := D.hl
  have hr := D.hr
  have htop := X.b_le
  have hspan := X.span
  norm_num [hd, hk] at hspan
  have h₅ := X.no_straddle_of_dvd D.hP (h := 5) (by omega) (by simp [hd])
    (Eventually.of_forall fun _ => by simp [hd])
  have h₆ := X.no_straddle_of_dvd D.hP (h := 6) (by omega) (by simp [hd])
    (Eventually.of_forall fun _ => by simp [hd])
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₅ h₆
  have h₅' := h₅ (by linarith)
  have h₆' : 1 ≤ 6 * a + 2 * (X.b - a) - 2 * P (r - a) := by
    by_contra! h
    have := h₆ h
    rcases h₁ with h | h <;> linarith
  let t := max (r - a) (1 - X.right 4)
  have ht : r - a ≤ t := le_max_left _ _
  have hgap : P (1 - 2 * a - r) ≤ P t := by
    rcases le_total (1 - 2 * a - r) t with h | h
    · exact profile_monotone D.hP.toIsProfile h
    have hempty := Row6.o2_unit_empty D.hP X hd (h := 4) (j := 1) (by omega) (by decide)
      h (by simpa using (show 1 - X.right 4 ≤ t from le_max_right _ _)) (by
        norm_num [A10.PrefixDonor.left, hd, hk]
        linarith)
    linarith
  have hpair := reflectedShell_minimum D.hP D.ha 2 (by linarith : 0 ≤ 1 - 2 * a - r)
    (show 1 - 2 * a - r ≤ r by linarith)
  push_cast at hpair
  have hsite := profile_sub_le D.hP.toIsProfile ht
  have heq : a + P (r - a) = 1 / 5 := by
    rcases max_choice (r - a) (1 - X.right 4) with ht' | ht'
    · change t = r - a at ht'
      rcases le_max_iff.mp hpair with h | h <;> linarith
    · change t = 1 - X.right 4 at ht'
      norm_num [A10.PrefixDonor.right, hd, hk] at ht'
      rcases le_max_iff.mp hpair with h | h <;> rcases h₁ with h' | h' <;> linarith
  have hfill := Row6.o2_unit_fill D.hP X hd (h := 2) (by omega)
    (by linarith : 0 ≤ r) (show r ≤ 2 / 5 by linarith)
    (by norm_num [A10.PrefixDonor.left, hd, hk]; linarith)
    (by norm_num [A10.PrefixDonor.right, hd, hk]; linarith)
  linarith [profile_sub_le D.hP.toIsProfile (show r ≤ 2 / 5 by linarith)]

/-- If there are at most two windows above the minimum, the rising
interval extends all the way to two fifths. -/
theorem fifth_rise_large (D : FifthRiseData U S P a r s) (ha : r ≤ 3 * a) :
    P (2 / 5) = 1 / 10 := by
  obtain ⟨hp, ha', h₁⟩ := fifth_rise_windows D ha
  have hm := D.hm
  have hl := D.hl
  have hr := D.hr
  have h₀ : 0 ≤ r - a := by
    by_contra! h
    linarith [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (r - a) (by linarith)]
  obtain ⟨X, hw⟩ := A10.exists_prefixDonor_with_span D.hP h₀ hp
  have htop := X.b_le
  have hspan := X.span
  have hdk : X.d * X.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hprod hp.le
    rcases h₁ with h | h <;> linarith
  have hd := X.d_pos
  have hk := X.k_pos
  have hd₂ := (Nat.le_mul_of_pos_right _ hk).trans hdk
  have hk₂ := (Nat.le_mul_of_pos_left _ hd).trans hdk
  interval_cases hd' : X.d <;> interval_cases hk' : X.k
  · norm_num [hd', hk'] at hw
    exact fifth_rise_unit D X hd' hk' (by linarith only [hw]) hp ha' h₁
  · have h₅ := X.no_straddle_of_dvd D.hP (h := 5) (by omega) (by simp [hd'])
      (Eventually.of_forall fun _ => by simp [hd'])
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₅
    norm_num [hd', hk'] at hspan
    have := h₅ (by rcases h₁ with h | h <;> linarith)
    rcases h₁ with h | h <;> linarith
  · have h₆ := X.no_straddle_of_dvd D.hP (h := 6) (by omega) (by simp [hd'])
      (D.hS.mono fun _ hn => (show X.d ∣ 420 by simp [hd']).trans hn.1)
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₆
    norm_num [hd', hk'] at hspan
    have := h₆ (by rcases h₁ with h | h <;> linarith)
    rcases h₁ with h | h <;> linarith
  · omega

end Erdos361.Reciprocal
