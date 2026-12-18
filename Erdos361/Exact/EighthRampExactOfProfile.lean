module

public import Erdos361.Exact.EighthRampExactFinite
import Erdos361.Exact.ElevenSideExactMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From interior profile stability to both order-eleven counts -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {s : ℝ} (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
  {P : ℝ → ℝ} {a : ℝ}, EighthRampData U S P a s → False)

include hc

/-- At interior cutoffs the only maximizing profile has a full zero class. -/
theorem eighth_ramp_moving_of_profile {M : ℕ → ℕ} (hl : 91 / 240 < s) (hu : s < 27 / 70)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = finalRampCount 11 3 (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = finalRampCount 11 6 (n - M n - 1) n + 4 := by
  have hst := eighth_ramp_stable hl.le hu.le hM (fun _ _ => False) (fun D _ => (hc D).elim)
  filter_upwards [hst, eighth_ramp_room hl.le hu.le hM, eventually_ge_atTop 1000]
    with n h hroom hn
  rintro ⟨hd, h11⟩
  exact eighth_ramp_finite hd h11 hn hroom.1 hroom.2
    (fun A hA ha hs => (h hd h11 A hA ha hs).resolve_right id)

/-- Apply the moving count to the two independently rounded cutoffs. -/
theorem eighth_ramp_real_of_profile (hl : 91 / 240 < s) (hu : s < 27 / 70) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 3 ⌊s * n⌋₊ n + 3 ∧
      maximumSizeReal (1 - s) n = finalRampCount 11 6 ⌊(1 - s) * n⌋₊ n + 4 :=
  eleven_side_fixed (by linarith) (by linarith) _ (fun M n => finalRampCount 11 3 M n + 3)
    (fun M n => finalRampCount 11 6 M n + 4) (fun _ => eighth_ramp_moving_of_profile hc hl hu)

/-- Both columns have bounded rounding error. -/
theorem square_root_eighth_ramp_of_profile (hl : 91 / 240 < s) (hu : s < 27 / 70) :
    SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  have he := eighth_ramp_real_of_profile hc hl hu
  constructor
  · exact square_root_eleven_side_ramp (l := 3) (k := 6) (c := 3) (by linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide) (he.mono fun _ h hd => (h hd).1)
  · exact square_root_eleven_side_ramp (l := 6) (k := 21) (c := 4) (by linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide) (he.mono fun _ h hd => (h hd).2)

end Erdos361.Reciprocal
