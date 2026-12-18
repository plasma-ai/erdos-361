module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Lev intervals in the presence of a full terminal interval -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c s : ℝ}

/-- The target is excluded on compatible lattices. A full terminal
interval excludes its reflection on every lattice. -/
def ElevenExtendLev (a v p s : ℝ) : Prop :=
  ∃ (d j : ℕ) (w : ℝ), 1 ≤ d ∧ 1 ≤ j ∧ w ≤ v - a ∧
    d * j * p ≤ w ∧ w ≤ d * (j + 1) * p ∧
    ∀ h : ℕ, 2 * j ≤ h →
      let L := h * a + 2 * j * w - j * (j + 1) * d * p
      let R := h * a + (h - 2 * (j : ℝ)) * w + j * (j + 1) * d * p
      (d ∣ h → d ∣ 420 → L < 1 → R ≤ 1) ∧
      (L < 1 - s → R ≤ 1 - s)

private theorem eleven_extend_lev_reflected {d h : ℕ} {ρ : ZMod d} {L R : ℝ}
    (hP : StandingProfile U S P a) (hc : 0 ≤ c) (hcs : c < s) (hs : s < 1)
    (htail : P s - P c = s - c) (hd : 1 ≤ d)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → lo * n ≤ z →
        (z : ℝ) ≤ hi * n → z ∈ S n)
    (hlo : L < 1 - s) : R ≤ 1 - s := by
  by_contra! hhi
  have : NeZero d := ⟨by omega⟩
  obtain ⟨t, ht, hts⟩ := exists_between (show max c (1 - R) < s from max_lt hcs (by linarith))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  have hfloor (w : ℝ) (hw : 0 ≤ w) :
      Tendsto (fun n : ℕ => (⌊w * n⌋₊ : ℝ) / n) U (𝓝 w) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hw))
  have hL : s - t - P s + P t < (s - t) / d := by
    have hpos := div_pos (sub_pos.mpr hts) (show (0 : ℝ) < d by exact_mod_cast hd)
    linarith [Shared.profile_sub_le hP.toIsProfile ht₁.le]
  obtain ⟨y, η, hy, hlim, hη, hη'⟩ :=
    exists_shell_residue hP (hfloor t (by linarith)) (hfloor s (by linarith)) hts
      (fun n => (n : ZMod d) - (h : ZMod d) * ρ) hL
  have hm : ∀ᶠ n in U, y n ∈ S n ∧ (n : ZMod d) = h * ρ + y n := by
    filter_upwards [hy] with n hn
    exact ⟨hn.1, by rw [hn.2, add_comm, sub_add_cancel]⟩
  rcases T3.word_le hP hfill hm hlim (by linarith) with h | h <;> linarith

theorem eleven_extend_lev_base (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 0 ≤ c) (hcs : c < s) (hs : s < 1) (htail : P s - P c = s - c)
    {v : ℝ} (hv : 0 < P v) : ElevenExtendLev a v (P v) s := by
  have hv₀ : 0 ≤ v := by
    by_contra! h
    exact hv.ne' (Shared.profile_of_nonpos hP.toIsProfile h.le)
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hb, _, hpack, hwidth, _, _, hfill⟩ :=
    T3.prefixLevBlock hP hv₀ hv
  refine ⟨d, j, b - a, hd, hj, sub_le_sub_right hb a, hpack, hwidth,
    fun h hh => ⟨?_, eleven_extend_lev_reflected hP hc hcs hs htail hd (hfill h hh)⟩⟩
  intro hdh hdv hlo
  by_contra! hhi
  obtain ⟨n, hmem, hn, hns⟩ := ((hfill h hh 1 1 hlo hhi).and (hS.and hP.omits)).exists
  have hres : (n : ZMod d) = h * ρ := by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn.1),
      (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
  exact hns (hmem n hres (by simp) (by simp))

end Erdos361.Reciprocal
