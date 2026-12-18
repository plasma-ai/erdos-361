module

public import Erdos361.Exact.ThirdPlateauData
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Rows.Row17.Conductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Conductor exclusion in the gap above one third -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
  {P : ℝ → ℝ} {a s : ℝ}

/-- A tail of multiples starting below the cutoff would put at least
`(13 / 36 - s) / d` mass into the gap. -/
private theorem third_plateau_no_tail (D : ThirdPlateauData U S P a s)
    {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : c < s) (ht : LabelTail U S d 0 c) : False := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs : 0 < s := by linarith [D.hl]
  let M (t : ℝ) (n : ℕ) := ⌊t / d * n⌋₊
  have hM (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => (M t n : ℝ) / n) U (𝓝 (t / d)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (div_nonneg ht hd'.le)))
  have htail := ht (s - c) (sub_pos.mpr hc)
  rw [add_sub_cancel] at htail
  suffices h : 13 / 36 / d - s / d ≤ P (13 / 36) - P s by
    linarith [D.hm, D.hb, div_lt_div_of_pos_right D.hu hd']
  apply le_of_tendsto_of_tendsto ((hM _ (by positivity)).sub (hM _ hs.le))
    ((D.hP.tendsto _).sub (D.hP.tendsto _))
  filter_upwards [htail] with n hn
  let X (t : ℝ) := prefixMembers (S n) ⌊t * n⌋₊
  have hsub : X s ⊆ X (13 / 36) := by
    intro z hz
    obtain ⟨⟨hz₀, hz₁⟩, hzS⟩ := mem_prefixMembers.mp hz
    exact mem_prefixMembers.mpr ⟨⟨hz₀, hz₁.trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_right D.hu.le (Nat.cast_nonneg n)))⟩, hzS⟩
  have hcard : (Finset.Ioc (M s n) (M (13 / 36) n)).card ≤ (X (13 / 36) \ X s).card := by
    apply Finset.card_le_card_of_injOn (fun k => k * d)
    · intro k hk
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hk
      have hl' := (Nat.floor_lt (by positivity : 0 ≤ s / d * n)).mp hl
      have hu' := (Nat.cast_le.mpr hu).trans
        (Nat.floor_le (by positivity : 0 ≤ (13 : ℝ) / 36 / d * n))
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd', ← Nat.cast_mul] at hl'
      rw [div_mul_eq_mul_div, le_div_iff₀ hd', ← Nat.cast_mul] at hu'
      have hlo := (Nat.floor_lt (by positivity : 0 ≤ s * n)).mpr hl'
      exact Finset.mem_sdiff.mpr
        ⟨mem_prefixMembers.mpr ⟨⟨(Nat.zero_le _).trans_lt hlo, Nat.le_floor hu'⟩,
          hn _ ((ZMod.natCast_eq_zero_iff _ d).mpr (dvd_mul_left d k)) hl'.le⟩,
          fun h => hlo.not_ge (mem_prefixMembers.mp h).1.2⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  rw [Nat.card_Ioc, Finset.card_sdiff_of_subset hsub] at hcard
  have hle : M s n ≤ M (13 / 36) n := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right D.hu.le hd'.le) (Nat.cast_nonneg n))
  dsimp only [prefixDensity]
  rw [← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have h := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_sub hle, Nat.cast_sub (Finset.card_le_card hsub)] at h
  exact h

/-- A strict excess over the retained-prefix bound forces a tail of
multiples below one fifth, contradicting the gap. -/
theorem third_plateau_sparse (D : ThirdPlateauData U S P a s) :
    Row17.SparsePrefix P (2 / 5) := by
  intro t hl hu
  by_contra! hex
  obtain ⟨d, hd, hd', _, ht⟩ :=
    Row17.densePrefix_tail D.hP (D.hS.mono fun _ h => h.1) hl hu hex
  exact third_plateau_no_tail D (by omega)
    (by linarith [D.hl, Certificates.Row17Dense.ceiling_lt_fifth hd hd']) ht

/-- The simpler quadratic estimate holds throughout the conductor range. -/
theorem third_plateau_square (D : ThirdPlateauData U S P a s) {t : ℝ}
    (hl : 1 / 20 ≤ t) (hu : t ≤ 2 / 5) : P t ≤ t ^ 2 := by
  refine (third_plateau_sparse D t hl hu).trans ?_
  exact div_le_self (sq_nonneg t)
    (by nlinarith [mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ 4 - t)])

/-- The prefix bound on the full range of reversed windows. -/
theorem third_plateau_cap (D : ThirdPlateauData U S P a s) :
    Row17.SparsePrefix P (13 / 36) :=
  fun t hl hu => third_plateau_sparse D t hl (by linarith)

end Erdos361.Reciprocal
