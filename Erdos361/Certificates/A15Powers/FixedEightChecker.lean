module

public import Erdos361.Certificates.A15Powers.SixCoverage
public import Erdos361.Certificates.A15Powers.Checker
import Erdos361.Certificates.A15Powers.Sound

/-! # Width witnesses for the fixed order-13 and order-27 eighth powers -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- The eighth-word heights at the fixed anchor, with the sharper pair rate. -/
def fixedEightGate (e b : ℕ) : Gate :=
  ⟨e, b, 8, e, NQ.ofFrac 1 40, NQ.ofFrac 1223 29260, NQ.ofFrac 12 7,
    NQ.ofFrac 921 3080, if e = 13 then NQ.ofFrac 1203 1760 else NQ.ofFrac 5279 4928, none⟩

/-- One support, with its nonzero labels in descending order. -/
structure FixedEightRow where
  /-- The actual target residue. -/
  target : ℕ
  /-- The nonzero input labels. -/
  labels : List ℕ
  /-- The selected physical width inequalities. -/
  widths : List Choice

/-- The rows cover the whole pruned support level at each target and verify
all of its physical width witnesses. -/
def fixedEightOK (e k : ℕ) (targets : List ℕ) (rows : List FixedEightRow) : Bool :=
  targets.all fun b =>
    let selected := rows.filter fun r => r.target == b
    selected.map FixedEightRow.labels == powerLevels 8 e b k &&
      selected.all fun r => supportScoreOK (fixedEightGate e b) (0 :: r.labels) r.widths

/-- A covered target and support have the claimed fixed-eight arithmetic cap. -/
theorem fixedEightOK_sound {e k b : ℕ} {targets : List ℕ} {rows : List FixedEightRow}
    (h : fixedEightOK e k targets rows = true) (hb : b ∈ targets) {xs : List ℕ}
    (hsize : xs.length = k) (hxs : xs.Pairwise (· > ·)) (hbound : ∀ x ∈ xs, 0 < x ∧ x < e)
    (hmiss : b ∉ power e (0 :: xs) 8) {w : ℕ → ℝ}
    (hw : WidthRows (fixedEightGate e b) (0 :: xs) w) :
    ((List.range e).map w).sum ≤ ((fixedEightGate e b).total.val : ℝ) := by
  unfold fixedEightOK at h
  obtain ⟨hcov, hchecks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)
  have hs := mem_powerLevels hxs hbound hmiss
  rw [hsize, ← eq_of_beq hcov] at hs
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hs
  rw [← he] at hw
  exact supportScore_sound (List.all_eq_true.mp hchecks r hr) hw

end Erdos361.Certificates.A15Powers
