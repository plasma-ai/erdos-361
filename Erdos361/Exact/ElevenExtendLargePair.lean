module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.PairTail
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The equal pair with a full terminal interval below one third -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Excess on the equal pair supplies a full tail of multiples. The
terminal interval supplies a member in the target class. -/
theorem eleven_extend_self_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 11 / 36 ≤ s) (hu : s ≤ 1 / 3) (ht : 0 ≤ t) (hts : t < s)
    (htail : P s - P t = s - t) (ha : (1 - s) / 5 ≤ a) :
    windowMass P a ((1 + a) / 4) ≤ a / 4 := by
  by_contra! h
  obtain ⟨e, _, C, he, _, _, _, hC, _, _, _, htail'⟩ :=
    A10.exists_fourfoldPairTail hP (hS.mono fun _ hn => hn.1) (by linarith)
      (show 0 ≤ (1 + a) / 4 by linarith) le_rfl (by linarith) (by linarith)
  let _ : NeZero e := ⟨by omega⟩
  have hgap : s - t - P s + P t < (s - t) / e := by
    rw [show s - t - P s + P t = 0 by linarith]
    exact div_pos (sub_pos.mpr hts) (Nat.cast_pos.mpr (NeZero.pos e))
  obtain ⟨z, ζ, hz, hζ, _, hζs⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop ht)
    (tendsto_floor_mul_div hP.le_atTop (by linarith only [hl]))
    hts (fun n => (n : ZMod e)) hgap
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn, hns, ⟨hzS, hze⟩, hz', hmem⟩ := (hpos.and
    (hP.omits.and (hz.and ((hζ.eventually (gt_mem_nhds (show ζ < 1 / 2 by linarith))).and
      (htail' 0 hC (1 / 10) (by norm_num)))))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle := (div_lt_iff₀ hn').mp hz'
  have hzn : z n ≤ n := Nat.cast_le.mp (show (z n : ℝ) ≤ n by linarith)
  have hsub : n - z n ∈ S n := hmem _ (by rw [Nat.cast_sub hzn, hze, sub_self])
    (by rw [Nat.cast_sub hzn]; linarith [mul_le_mul_of_nonneg_right ha hn'.le,
      mul_le_mul_of_nonneg_right hu hn'.le])
  exact hns (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hsub hzS)

end Erdos361.Reciprocal
