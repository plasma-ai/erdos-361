module

public import Erdos361.Certificates.A15Powers.Supports
import Erdos361.Certificates.A15Powers.Data
import Erdos361.Certificates.A15Powers.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical width bounds for the two A15 exceptional orders -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- The normalized order-16 pure-six supports with the certified width rows give a
physical score at most `3813/80960` at the counting cutoff `7/23`. -/
theorem six_score {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < 16)
    (hcore : coreOK six x y = true) {w : ℕ → ℝ} (hw : WidthRows six [0, x, y] w) :
    ((List.range 16).map w).sum / 16 ≤ 3813 / 80960 := by
  have h := certificateOK_sound sixRows_ok hx hxy hy hcore hw
  change ((List.range 16).map w).sum ≤ ((NQ.ofFrac 3813 5060).val : ℝ) at h
  rw [NQ.val_ofFrac _ (by norm_num)] at h
  norm_num at h
  linarith

/-- The normalized order-19 pure-eight supports with the certified width rows give a
physical score at most `45747/936320` at the geometric join. -/
theorem eight_score {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < 19)
    (hcore : coreOK eight x y = true) {w : ℕ → ℝ} (hw : WidthRows eight [0, x, y] w) :
    ((List.range 19).map w).sum / 19 ≤ 45747 / 936320 := by
  have h := certificateOK_sound eightRows_ok hx hxy hy hcore hw
  change ((List.range 19).map w).sum ≤ ((NQ.ofFrac 45747 49280).val : ℝ) at h
  rw [NQ.val_ofFrac _ (by norm_num)] at h
  norm_num at h
  linarith

end Erdos361.Certificates.A15Powers
