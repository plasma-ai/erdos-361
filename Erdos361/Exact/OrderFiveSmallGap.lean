module

public import Erdos361.Exact.OrderFiveStrip
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row10.Ordinary
import Erdos361.UpperBound.Rows.Row10.UpperConductors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality on the two order-five strips below seven sixteenths

The ordinary plans reach two twenty-fifths in the first strip and
three fortieths in the second. Above the latter scale use two pairs
of windows at order thirteen and a single central window.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row10 Certificates T1Windows

/-- The five windows end below the right cutoff. The interval between
them and the cutoff contributes at most its length. -/
private theorem order_five_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 17 / 40 < c) (hu : c ≤ 7 / 16) (ha : 3 / 40 < a) (ha' : a ≤ 2 / 25)
    (hno : ∀ ce ∈ strip2.ceilings.zipIdx, ¬ HasConductor U S (5 + 2 * ce.2) ce.1.val) :
    P c < (2 * c - 1 / 4) / 5 := by
  let s := 53 / 200 + 2 * a
  have hs : s ≤ c := by dsimp [s]; linarith
  have ht : 4 * s ≤ 1 + 9 * a := by dsimp [s]; linarith
  have hp : 0 < a := by linarith
  have hpair (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + a)
      (hshort : u ≤ s - 3 * a) :
      windowMass P a u + windowMass P a v ≤ 7 / 13 * a := by
    have h := window_pair_cap (d := 13) hP hS hp hu hv hbud (by decide) (by decide)
    norm_num only [Nat.cast_ofNat] at h
    refine (h ?_).trans (by norm_num)
    intro e hodd he hd hC
    obtain ⟨m, hm⟩ := hodd
    have hc : e = 5 ∨ e = 7 ∨ e = 9 ∨ e = 11 := by omega
    dsimp [s] at hshort
    rcases hc with rfl | rfl | rfl | rfl
    · apply hno (⟨17, 39⟩, 0) (List.mem_zipIdx_iff_getElem?.mpr rfl)
      apply hC.mono
      norm_num [copies, NQ.val, NQ.den]
      linarith
    · apply hno (⟨39, 99⟩, 1) (List.mem_zipIdx_iff_getElem?.mpr rfl)
      apply hC.mono
      norm_num [copies, NQ.val, NQ.den]
      linarith
    · apply hno (⟨1, 2⟩, 2) (List.mem_zipIdx_iff_getElem?.mpr rfl)
      apply hC.mono
      norm_num [copies, NQ.val, NQ.den]
      linarith
    · apply hno (⟨3, 9⟩, 3) (List.mem_zipIdx_iff_getElem?.mpr rfl)
      apply hC.mono
      norm_num [copies, NQ.val, NQ.den]
      linarith
  have hs' : 4 * a ≤ s := by dsimp [s]; linarith
  have h₁ := hpair (s - 4 * a) s (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := hpair (s - 3 * a) (s - a) (by linarith) (by linarith) (by linarith) le_rfl
  have h₃ := window_self_cap (u := s - 2 * a) hP hS hp (by linarith) (by linarith)
  have h₄ := windowTelescoping hP s 5 (by norm_num [s]; linarith)
  norm_num [Finset.sum_range_succ] at h₄
  linarith [Shared.profile_sub_le hP.toIsProfile hs, show s = 53 / 200 + 2 * a from rfl]

/-- The ordinary strip argument and the five windows exhaust the
small minimum cases above the line a = 1/2 - c. -/
theorem order_five_small_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hu : c ≤ 7 / 16) (ha : a ≤ 2 / 25) (hgap : 1 / 2 - c < a)
    (hm : P c = (2 * c - 1 / 4) / 5) :
    HasConductor U S 5 c := by
  by_contra h5
  have h6 := hS.mono fun _ h => h.1
  have hno (b : Strip) (hb : b ∈ strips) (hlo : (b.left.val : ℝ) < c)
      (hhi : c ≤ b.right.val) :
      ∀ ce ∈ b.ceilings.zipIdx, ¬ HasConductor U S (5 + 2 * ce.2) ce.1.val := by
    intro ce hce hC
    rcases strip_conductor_rows hb hce with ⟨h0, hC'⟩ | ⟨he, g, hg, hl', hr', hC'⟩
    · rw [h0, hC'] at hC
      exact h5 (hC.mono hlo.le)
    · rw [← hC'] at hC
      have h := profile_le_of_upper_conductor he hg hP h6 hC
      obtain ⟨_, _, _, _, _, hbound⟩ := T1Conductor.gate_geometry he hg
      rw [hl'] at hbound
      rw [hr'] at h
      linarith [Shared.profile_monotone hP.toIsProfile hhi]
  have hmin : 1 / 100 ≤ a := by linarith
  rcases le_or_gt c (17 / 40) with h | h
  · have hb : strip1 ∈ strips := by simp [strips]
    have hlo : (strip1.left.val : ℝ) < c := by norm_num [strip1, NQ.val, NQ.den]; linarith
    have hhi : c ≤ strip1.right.val := by simpa [strip1, NQ.val, NQ.den] using h
    obtain ⟨p, s, hp⟩ := chain_sound (a := a) strip1_checked
      (by simpa [NQ.val, NQ.den] using hmin) (by simpa [NQ.val, NQ.den] using ha)
      (by intro h; cases h)
    have hc := ordinary_profile_on_strip hb hP hS (by linarith) hp (hno _ hb hlo hhi)
    linarith [Shared.profile_monotone hP.toIsProfile hhi]
  have hb : strip2 ∈ strips := by simp [strips]
  have hlo : (strip2.left.val : ℝ) < c := by simpa [strip2, NQ.val, NQ.den] using h
  have hhi : c ≤ strip2.right.val := by simpa [strip2, NQ.val, NQ.den] using hu
  rcases le_or_gt a (3 / 40) with h' | h'
  · obtain ⟨p, s, hp⟩ := chain_sound (a := a) strip2_checked
      (by simpa [NQ.val, NQ.den] using hmin) (by simpa [NQ.val, NQ.den] using h')
      (by intro h; cases h)
    have hc := ordinary_profile_on_strip hb hP hS (by linarith) hp (hno _ hb hlo hhi)
    linarith [Shared.profile_monotone hP.toIsProfile hhi]
  exact hm.not_lt (order_five_windows hP hS h hu h' ha (hno _ hb hlo hhi))

end Erdos361.Reciprocal
