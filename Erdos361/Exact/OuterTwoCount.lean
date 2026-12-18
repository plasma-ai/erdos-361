module

public import Erdos361.Exact.OuterProfileData
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Packing two classes at a missing order -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The nonzero class occupies at most half its sites by closure. If the
zero class occupies more than half, the target word of length l gives
the ramp bound. Below its threshold equality requires two half classes. -/
theorem outer_two_count {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {k e l : ℕ} [NeZero e] {u : ZMod e} {μ lam : ZMod e → ℝ}
    (D : OuterProfileData U S P a s k) (he : k + 2 ≤ e) (hu : IsUnit u)
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
      rowResidues (S n) e ⌊s * n⌋₊ = {0, u})
    (hL : LabelProfile U S s e μ lam) (hl : 3 ≤ l)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = l • u) :
    P s ≤ (s + max 0 (s - 1 / l)) / e ∧ (l * s < 1 → s / e ≤ P s → μ u = s / 2) := by
  have hk := D.hk
  let : Fact (1 < e) := ⟨by omega⟩
  have he₀ : (0 : ℝ) < e := Nat.cast_pos.mpr (NeZero.pos e)
  have hrows := packingRows_of_profile D.hP (NeZero.pos e) (D.ha.trans D.hs) D.hs
    (hrow.mono fun _ h => h.1) hL (hrow.mono fun _ h => h.2.2) hb
  have hsum := (sum_labelMass D.hP.toIsProfile hL).symm.trans
    (sum_eq_of_twoLabels hrows (Finset.Subset.refl _) hu.ne_zero)
  have hdouble : u + u ∉ ({0, u} : Finset (ZMod e)) := by
    intro hin
    rcases Finset.mem_insert.mp hin with h | h
    · have h₂ : ((2 : ℕ) : ZMod e) = 0 := hu.mul_left_cancel (by
        rw [mul_zero, Nat.cast_ofNat, mul_two, h])
      exact absurd (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 e).mp h₂))
        (by omega)
    · exact hu.ne_zero (by simpa using Finset.mem_singleton.mp h)
  have hhalf := hrows.closure [u, u] (by simp) (by simpa using hdouble)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hhalf
  push_cast at hhalf
  rw [le_div_iff₀ he₀, mul_comm (P s), hsum]
  rcases le_or_gt (2 * μ 0) s with hzero | hzero
  · refine ⟨by linarith only [hhalf, hzero, le_max_left (0 : ℝ) (s - 1 / l)], ?_⟩
    intro _ hmass
    rw [div_le_iff₀ he₀, mul_comm, hsum] at hmass
    linarith only [hhalf, hzero, hmass]
  have hword := hrows.zero hzero (List.replicate l u) (fun r hr => by
    rw [List.eq_of_mem_replicate hr]
    simp) (by rw [List.sum_replicate])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hword
  have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : (0 : ℝ) < l := by linarith only [hl']
  have hramp : μ 0 + μ u ≤ 2 * s - 1 / l := by
    rw [le_sub_comm, div_le_iff₀ hl₀]
    linarith only [hword, mul_le_mul_of_nonneg_left (hrows.le 0)
      (show 0 ≤ (l : ℝ) - 2 by linarith only [hl'])]
  refine ⟨by linarith only [hramp, le_max_right (0 : ℝ) (s - 1 / l)], ?_⟩
  intro hls hmass
  rw [div_le_iff₀ he₀, mul_comm, hsum] at hmass
  have hs : s < 1 / l := (lt_div_iff₀ hl₀).mpr (by rwa [mul_comm])
  linarith only [hs, hmass, hramp]

end Erdos361.Reciprocal
