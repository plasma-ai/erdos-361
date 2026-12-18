module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Translated Lev intervals at 3/10

A filled interval cannot contain the target on its lattice. A full
terminal interval supplies a member in any prescribed residue class,
so the reflected endpoint 7/10 is excluded on every lattice.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem ten_lev_reflected {d h : ℕ} {ρ : ZMod d} {L R : ℝ}
    (hP : StandingProfile U S P a)
    (htail : P (3 / 10) - P (921 / 3080) = 3 / 10 - 921 / 3080) (hd : 1 ≤ d)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → lo * n ≤ z →
        (z : ℝ) ≤ hi * n → z ∈ S n)
    (hlo : L < 7 / 10) : R ≤ 7 / 10 := by
  by_contra! hhi
  have : NeZero d := ⟨by omega⟩
  obtain ⟨t, ht, htc⟩ := exists_between
    (show max (921 / 3080) (1 - R) < (3 : ℝ) / 10 from max_lt (by norm_num) (by linarith))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  have hfloor (w : ℝ) (hw : 0 ≤ w) :
      Tendsto (fun n : ℕ => (⌊w * n⌋₊ : ℝ) / n) U (𝓝 w) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hw))
  have hL : 3 / 10 - t - P (3 / 10) + P t < (3 / 10 - t) / d := by
    have hpos := div_pos (sub_pos.mpr htc) (show (0 : ℝ) < d by exact_mod_cast hd)
    linarith [Shared.profile_sub_le hP.toIsProfile ht₁.le]
  obtain ⟨y, η, hy, hlim, hη, hη'⟩ :=
    exists_shell_residue hP (hfloor t (by linarith)) (hfloor (3 / 10) (by norm_num)) htc
      (fun n => (n : ZMod d) - (h : ZMod d) * ρ) hL
  have hm : ∀ᶠ n in U, y n ∈ S n ∧ (n : ZMod d) = h * ρ + y n := by
    filter_upwards [hy] with n hn
    exact ⟨hn.1, by rw [hn.2, add_comm, sub_add_cancel]⟩
  rcases T3.word_le hP hfill hm hlim (by linarith) with h | h <;> linarith

/-- Every positive prefix has a Lev block excluding both the target
on compatible lattices and the reflected endpoint unconditionally. -/
theorem ten_lev (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (htail : P (3 / 10) - P (921 / 3080) = 3 / 10 - 921 / 3080)
    (t : ℝ) (ht : 0 < P t) : TenLev a t (P t) (fun w => P (a + w) = P t) := by
  have ht₀ : 0 ≤ t := by
    by_contra! h
    exact ht.ne' (Shared.profile_of_nonpos hP.toIsProfile h.le)
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbt, hPb, hpack, hwidth, _, _, hfill⟩ :=
    T3.prefixLevBlock hP ht₀ ht
  have htop : P (a + (b - a)) = P t := by rw [add_comm, sub_add_cancel, hPb]
  refine ⟨d, j, b - a, htop, hd, hj, sub_le_sub_right hbt a, hpack, hwidth,
    fun h hh => ⟨?_, ten_lev_reflected hP htail hd (hfill h hh)⟩⟩
  intro hdh hdv hlo
  by_contra! hhi
  obtain ⟨n, hmem, hn, hns⟩ := ((hfill h hh 1 1 hlo hhi).and (hS.and hP.omits)).exists
  have hres : (n : ZMod d) = h * ρ := by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn.1),
      (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
  exact hns (hmem n hres (by simp) (by simp))

end Erdos361.Reciprocal
