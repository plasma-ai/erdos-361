module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# A representative of the target residue in a dense upper interval

Apply the shell residue lemma to an interior interval. Its limiting scale
bounds then give strict bounds on the actual representatives.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- When the profile has full growth above 17/36, each fixed modulus admits a
representative of the target residue in that interval for all large targets
along the ultrafilter. -/
theorem half_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hc : 17 / 36 < c) (htail : P c - P (17 / 36) = c - 17 / 36)
    (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n in (U : Filter ℕ), ∃ y : ℕ, y ∈ S n ∧ (17 / 36 : ℝ) * n < y ∧
      (y : ℝ) ≤ c * n ∧ (y : ZMod d) = n := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨t, ht, htc⟩ := exists_between hc
  obtain ⟨s, hts, hs⟩ := exists_between htc
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ t by linarith)))
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ s by linarith)))
  have hL : s - t - P s + P t < (s - t) / d := by
    have hpos := div_pos (sub_pos.mpr hts) (show (0 : ℝ) < d by exact_mod_cast hd)
    linarith [Shared.profile_sub_le hP.toIsProfile ht.le, Shared.profile_sub_le hP.toIsProfile hs.le]
  obtain ⟨z, ζ, hz, hlim, hlo, hhi⟩ :=
    exists_shell_residue hP hT hE hts (fun n => (n : ZMod d)) hL
  filter_upwards [hz, hlim.eventually (lt_mem_nhds (ht.trans_le hlo)),
    hlim.eventually (gt_mem_nhds (hhi.trans_lt hs)), hP.le_atTop (eventually_gt_atTop 0)]
    with n hn hlow hhigh hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  exact ⟨z n, hn.1, (lt_div_iff₀ hnR).mp hlow, ((div_lt_iff₀ hnR).mp hhigh).le, hn.2⟩

end Erdos361.Reciprocal
