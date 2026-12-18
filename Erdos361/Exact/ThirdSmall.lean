module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Small minimum scales below one third

A dense terminal interval supplies three terms of the monoid whenever
their required sum lies strictly inside the triple interval. A multiple
of a small positive minimum would force such a sum.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem third_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (htail : P c - P (19 / 60) = c - 19 / 60)
    {z : ℕ → ℕ} {ζ : ℝ} (hz : ∀ᶠ n in U, z n ∈ S n)
    (hlim : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ))
    (hlo : 1 - 3 * c < ζ) (hhi : ζ < 1 / 20) : False := by
  have hfloor (w : ℝ) (hw : 0 ≤ w) :
      Tendsto (fun n : ℕ => (⌊w * n⌋₊ : ℝ) / n) U (𝓝 w) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hw))
  have hgap := (Shared.shellGap U S P a _ _ _ _ hP
    (hfloor (19 / 60) (by norm_num)) (hfloor c (by linarith)) (by linarith)).2
  -- Choose one member so the remaining two terms lie inside the shell double.
  obtain ⟨t, ht, ht'⟩ := exists_between (show max (19 / 60) (1 - 2 * c - ζ) < (1 - ζ) / 3 by
    exact max_lt (by linarith) (by linarith))
  obtain ⟨s, hs, hs'⟩ := exists_between (show (1 - ζ) / 3 < min c (1 - 2 * (19 / 60) - ζ) by
    exact lt_min (by linarith) (by linarith))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hs'
  have hL : (s - t) - P s + P t < (s - t) / (1 : ℕ) := by
    rw [Nat.cast_one, div_one]
    linarith [Shared.profile_sub_le hP.toIsProfile ht₁.le,
      Shared.profile_sub_le hP.toIsProfile hs₁.le]
  obtain ⟨y, η, hy, hyη, hη, hη'⟩ :=
    exists_shell_residue hP (hfloor t (by linarith)) (hfloor s (by linarith)) (ht'.trans hs)
      (fun _ => (0 : ZMod 1)) hL
  have hsum : Tendsto (fun n => ((z n + y n : ℕ) : ℝ) / n) U (𝓝 (ζ + η)) := by
    simpa only [Nat.cast_add, add_div] using hlim.add hyη
  exact hgap (fun n => z n + y n) (ζ + η)
    ((hz.and hy).mono fun n hn => (S n).add_mem hn.1 hn.2.1) hsum ⟨by linarith, by linarith⟩

/-- A minimum below the forbidden interval has a multiple just past n / 40.
The upper endpoint of the forbidden interval is twice that scale. -/
theorem third_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 13 / 40 < c) (_hch : c ≤ 1 / 3)
    (htail : P c - P (19 / 60) = c - 19 / 60) : 1 / 20 ≤ a := by
  by_contra! ha
  let x (n : ℕ) := leastPositive (S n)
  have hx : ∀ᶠ n in U, x n ∈ S n := hS.mono fun _ hn => leastPositive_mem_of_pos hn.2
  by_cases h : 1 - 3 * c < a
  · exact third_gap hP htail hx hP.scale h ha
  have hal : a < 1 / 40 := by linarith
  let z (n : ℕ) := (n / 40 / x n + 1) * x n
  have hz : ∀ᶠ n in U, z n ∈ S n := by
    filter_upwards [hx] with n hn
    simpa only [smul_eq_mul] using (S n).nsmul_mem hn (n / 40 / x n + 1)
  obtain ⟨b, hab, hb⟩ := exists_between hal
  have hbounds : ∀ᶠ n in U, 1 / 40 ≤ (z n : ℝ) / n ∧ (z n : ℝ) / n ≤ 1 / 40 + b := by
    filter_upwards [hS, hP.scale.eventually (gt_mem_nhds hab), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hx' hnpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hxpos : 0 < x n := hn.2
    have hlt : n / 40 < z n := (Nat.div_lt_iff_lt_mul hxpos).mp (Nat.lt_succ_self _)
    have hle : z n ≤ n / 40 + x n := by
      unfold z
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have h₁ : (n : ℝ) ≤ 40 * z n := by exact_mod_cast (show n ≤ 40 * z n by omega)
    have h₂ : 40 * (z n : ℝ) ≤ n + 40 * x n := by
      exact_mod_cast (show 40 * z n ≤ n + 40 * x n by omega)
    have h₃ : (x n : ℝ) < b * n := (div_lt_iff₀ hn').mp hx'
    rw [le_div_iff₀ hn', div_le_iff₀ hn']
    constructor <;> linarith
  obtain ⟨ζ, hlo, hhi, hlim⟩ := Shared.boundedTendsto U _ _ _ hbounds
  exact third_gap hP htail hz hlim (by linarith) (by linarith)

end Erdos361.Reciprocal
