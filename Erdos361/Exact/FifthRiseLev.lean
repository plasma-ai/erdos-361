module

public import Erdos361.Exact.FifthRiseLevData
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Exclusions from the translated Lev intervals on the rise to two fifths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- One or two members near the interior cutoff can supply any residue
missing from a filled interval. -/
private theorem fifth_rise_lev_reflected (D : FifthRiseData U S P a r s)
    {d h : ℕ} {ρ : ZMod d} {L R : ℝ} (hd : 1 ≤ d)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → lo * n ≤ z →
        (z : ℝ) ≤ hi * n → z ∈ S n) :
    (1 - r ≤ L ∨ R ≤ 1 - r) ∧ (1 - 2 * r ≤ L ∨ R ≤ 1 - 2 * r) := by
  have : NeZero d := ⟨by omega⟩
  have hres (v : ℝ) (hv : r < v) (c : ℕ → ZMod d) :
      ∃ (z : ℕ → ℕ) (ζ : ℝ), (∀ᶠ n in U, z n ∈ S n ∧ (z n : ZMod d) = c n) ∧
        Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) ∧ r ≤ ζ ∧ ζ < v ∧ ζ < s := by
    obtain ⟨u, hru, hu⟩ := exists_between (lt_min hv D.hu)
    obtain ⟨huv, hus⟩ := lt_min_iff.mp hu
    have hgap : u - r - P u + P r < (u - r) / d := by
      have hpos := div_pos (sub_pos.mpr hru) (show (0 : ℝ) < d by exact_mod_cast hd)
      linarith only [D.hm, D.hfull, hpos, Shared.profile_sub_le D.hP.toIsProfile hus.le]
    obtain ⟨z, ζ, hz, hlim, hrζ, hζu⟩ := exists_shell_residue D.hP
      (tendsto_floor_mul_div D.hP.le_atTop (by linarith [D.hl] : 0 ≤ r))
      (tendsto_floor_mul_div D.hP.le_atTop (by linarith [D.hl] : 0 ≤ u)) hru c hgap
    exact ⟨z, ζ, hz, hlim, hrζ, hζu.trans_lt huv, hζu.trans_lt hus⟩
  constructor
  · by_contra! hbad
    obtain ⟨z, ζ, hz, hlim, hrζ, hζ, hζs⟩ := hres (1 - L) (by linarith [hbad.1])
      (fun n => (n : ZMod d) - (h : ZMod d) * ρ)
    have hm : ∀ᶠ n in U, z n ∈ S n ∧ (n : ZMod d) = h * ρ + z n := by
      filter_upwards [hz] with n hn
      exact ⟨hn.1, by rw [hn.2, add_comm, sub_add_cancel]⟩
    rcases T3.word_le D.hP hfill hm hlim (by linarith [D.hs]) with h | h <;> linarith [hbad.2]
  · by_contra! hbad
    have hv : r < (1 - L) / 2 := by linarith [hbad.1]
    obtain ⟨z, ζ, hz, hζ, hrζ, hζv, hζs⟩ := hres _ hv
      (fun n => (n : ZMod d) - (h : ZMod d) * ρ)
    obtain ⟨y, η, hy, hη, hrη, hηv, hηs⟩ := hres _ hv (fun _ => 0)
    have hm : ∀ᶠ n in U, z n + y n ∈ S n ∧ (n : ZMod d) = h * ρ + ↑(z n + y n) := by
      filter_upwards [hz, hy] with n hn hn'
      exact ⟨(S n).add_mem hn.1 hn'.1,
        by rw [Nat.cast_add, hn'.2, add_zero, hn.2, add_comm, sub_add_cancel]⟩
    have hlim : Tendsto (fun n => ((z n + y n : ℕ) : ℝ) / n) U (𝓝 (ζ + η)) := by
      simpa only [Nat.cast_add, add_div] using hζ.add hη
    rcases T3.word_le D.hP hfill hm hlim (by linarith [D.hs]) with h | h <;> linarith [hbad.2]

/-- A narrow prefix has a Lev block of bounded step and parameter.
Every compatible interval misses the target and both reflected cutoffs. -/
theorem fifth_rise_lev (D : FifthRiseData U S P a r s) {t : ℝ}
    (ht : 0 ≤ t) (hp : 0 < P t) (hw : t - a < 7 * P t) :
    ∃ (d j : ℕ) (b : ℝ), FifthRiseLev U S P a r t b d j := by
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbt, hPb, hpack, hwidth, hlim, hspan, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP ht hp
  have hdj : d * j ≤ 6 := by
    by_contra! h
    have hprod : (7 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd₆ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hdv : d ∣ 420 := by interval_cases d <;> decide
  refine ⟨d, j, b, hd, hj, hdj, hab, hbt, hPb, hpack, hwidth,
    ⟨ρ, y, hlim, hspan, hblock, hfill⟩,
    fun h hh => ⟨?_, fifth_rise_lev_reflected D hd (hfill h hh)⟩⟩
  intro hdh
  by_contra! hbad
  obtain ⟨n, hmem, hn, hns⟩ :=
    ((hfill h hh 1 1 hbad.1 hbad.2).and (D.hS.and D.hP.omits)).exists
  have hres : (n : ZMod d) = h * ρ := by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn.1),
      (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
  exact hns (hmem n hres (by simp) (by simp))

end Erdos361.Reciprocal
