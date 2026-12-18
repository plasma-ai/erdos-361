module

public import Erdos361.Certificates.A15Powers.Supports
import Erdos361.Certificates.A15Powers.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The all-420 pure-eight score at order eleven -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- Order eleven at the all-420 rate `31/200`. -/
def eightEleven : Gate :=
  ⟨11, 1, 8, 11, NQ.ofFrac 27 1000, NQ.ofFrac 1223 29260,
    NQ.ofFrac 141 100, NQ.ofFrac 921 3080, NQ.ofFrac 282871 481250, none⟩

/-- The eightfold target-omitting rank-two supports after normalizing the target
to one. The repeated label in the word computation leaves its support unchanged. -/
theorem eightEleven_labels (x : Fin 11) (hx : 0 < x.val)
    (hmiss : 1 ∉ power 11 [0, x.val, x.val] 8) : x.val = 5 ∨ x.val = 10 := by
  revert x
  decide +kernel

private def eightElevenFive : List Choice :=
  [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨3, 2, 0⟩, ⟨8, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 2, 0⟩, ⟨5, 2, 0⟩]

private def eightElevenTen : List Choice :=
  [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨4, 2, 0⟩, ⟨2, 4, 5⟩, ⟨0, 0, 10⟩]

private theorem eightElevenFive_ok : scoreOK eightEleven 5 5 eightElevenFive = true := by
  decide +kernel

private theorem eightElevenTen_ok : scoreOK eightEleven 10 10 eightElevenTen = true := by
  decide +kernel

/-- The normalized rank-two supports with the physical width rows
give a score at most `282871/5293750`. -/
theorem eightEleven_score (x : Fin 11) (hx : 0 < x.val)
    (hmiss : 1 ∉ power 11 [0, x.val, x.val] 8) {w : ℕ → ℝ}
    (hw : WidthRows eightEleven [0, x.val, x.val] w) :
    ((List.range 11).map w).sum / 11 ≤ 282871 / 5293750 := by
  have hsum : ((List.range 11).map w).sum ≤ (eightEleven.total.val : ℝ) := by
    rcases eightEleven_labels x hx hmiss with h | h
    · rw [h] at hw
      exact scoreOK_sound eightElevenFive_ok hw
    · rw [h] at hw
      exact scoreOK_sound eightElevenTen_ok hw
  change ((List.range 11).map w).sum ≤ ((NQ.ofFrac 282871 481250).val : ℝ) at hsum
  rw [NQ.val_ofFrac _ (by norm_num)] at hsum
  norm_num at hsum
  linarith

end Erdos361.Certificates.A15Powers
