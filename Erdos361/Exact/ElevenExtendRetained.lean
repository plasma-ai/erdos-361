module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.PairCap
import Mathlib.Tactic.Linarith

/-! # Pair estimates from a full terminal interval through one third -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- The full interval supplies a member in any required residue class
strictly below one third. A tail in the complementary class would hit the target. -/
theorem eleven_extend_no_tail {e : ℕ} [NeZero e] {b : ZMod e} (hP : StandingProfile U S P a)
    (hl : 0 ≤ t) (ht : t < s) (hu : s ≤ 1 / 3) (htail : P s - P t = s - t)
    (h : LabelTail U S e b (2 / 3)) : False := by
  obtain ⟨u, htu, hus⟩ := exists_between ht
  have hgap : u - t - P u + P t < (u - t) / e := by
    have := div_pos (sub_pos.mpr htu) (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e)
    linarith [Shared.profile_sub_le hP.toIsProfile hus.le]
  obtain ⟨z, ζ, hz, hζ, -, hζu⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop hl) (tendsto_floor_mul_div hP.le_atTop
      (by linarith)) htu (fun n => (n : ZMod e) - b) hgap
  obtain ⟨v, hv₁, hv₂⟩ := exists_between (show ζ < 1 / 3 by linarith)
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn, hns, ⟨hzS, hze⟩, hz', hmem⟩ := (hpos.and
    (hP.omits.and (hz.and ((hζ.eventually (gt_mem_nhds hv₁)).and
      (h (1 / 3 - v) (by linarith)))))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (z n : ℝ) ≤ v * n := ((div_lt_iff₀ hn').mp hz').le
  have hzn : z n ≤ n := Nat.cast_le.mp (show (z n : ℝ) ≤ n by
    linarith [mul_lt_mul_of_pos_right hv₂ hn'])
  have hsub : n - z n ∈ S n := hmem _ (by rw [Nat.cast_sub hzn, hze, sub_sub_cancel])
    (by rw [Nat.cast_sub hzn]; linarith)
  exact hns (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hsub hzS)

/-- In particular a tail of multiples is impossible. -/
theorem eleven_extend_tail {e : ℕ} [NeZero e] (hP : StandingProfile U S P a)
    (hl : 0 ≤ t) (ht : t < s) (hu : s ≤ 1 / 3) (htail : P s - P t = s - t)
    (h : LabelTail U S e 0 (2 / 3)) : False :=
  eleven_extend_no_tail hP hl ht hu htail h

/-- An excess over half a period would give a saturated pair.
Its zero class has a tail below the reflected terminal interval. -/
theorem eleven_extend_pair (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hl : 0 ≤ t) (ht : t < s) (hu : s ≤ 1 / 3) (htail : P s - P t = s - t)
    {y : ℕ → ℕ} {Y u v : ℝ} (hy : IsActualPeriod U S y Y)
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (hb : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! h
  have h2 := h420.mono fun _ hn => (by decide : 2 ∣ 420).trans hn
  obtain ⟨e, _, C, θ, ⟨k, hk⟩, _, _, hzero, _, _, hθ, _, hmem⟩ :=
    Shared.pairSaturation U S P a y Y u v _ hP h2 hy hu₀ hv₀ hb (by linarith) (sub_pos.mpr h)
  have : NeZero e := ⟨by omega⟩
  apply eleven_extend_tail (e := e) hP hl ht hu htail
  intro ε hε
  filter_upwards [hmem, hθ.eventually (gt_mem_nhds hε), hP.le_atTop (eventually_gt_atTop 0)]
    with n hn ht hn₀
  intro z hz hZ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  exact hn z (hz ▸ hzero) (by
    linarith [(div_lt_iff₀ hn').mp ht, mul_pos hy.pos hn'])

end Erdos361.Reciprocal
