module

public import Erdos361.Certificates.BandsScalar.Checker
public import Erdos361.UpperBound.Outer.Bands.ScalarCells
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of affine scalar-band cells and chains -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The real value of the rational literal in a cell. -/
noncomputable def real (q : NQ) : ℝ := q.val

/-- Interpret a literal cap as a pair of real coefficients. -/
noncomputable def realCap (p : Cap) : ScalarCap := ⟨real p.1, real p.2⟩

private theorem real_le {p q : NQ} (h : p.le q = true) : real p ≤ real q := by
  unfold real
  exact_mod_cast (NQ.le_iff p q).mp h

private theorem real_lt {p q : NQ} (h : p.lt q = true) : real p < real q := by
  unfold real
  exact_mod_cast (NQ.lt_iff p q).mp h

private theorem val_mixCaps (p q : Cap) (z : NQ) (hz : z.val ≤ 1) :
    realCap (mixCaps p q z) = (realCap p).mix (realCap q) (real z) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  simp [mixCaps, realCap, ScalarCap.mix, real, NQ.val_mul, NQ.val_add, NQ.val_tsub,
    NQ.val_ofNat, max_eq_left (sub_nonneg.mpr hz)]

private theorem val_endpointScore (top coeff a : NQ) (rows : ℕ) (p : Cap)
    (ha : rows * a.val ≤ top.val) :
    real (endpointScore top coeff a rows p) =
      real a * real coeff + (realCap p).value (real a) (real top - rows * real a) := by
  simp [endpointScore, realCap, ScalarCap.value, real, NQ.val_mul, NQ.val_add, NQ.val_tsub,
    NQ.val_nsmul, max_eq_left (sub_nonneg.mpr ha)]
  ring

/-- The check for one terminal alternative supplies the two caps and their convex weight. -/
theorem selectionOK_sound {top base : NQ} {c : Cell} {caps : List Cap} {s : Selection}
    (hl : c.rows * c.lo.val ≤ top.val) (hu : c.rows * c.hi.val ≤ top.val)
    (h : selectionOK top base c caps s = true) :
    ∃ p ∈ caps.map realCap, ∃ q ∈ caps.map realCap, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      real c.lo * real c.coeff + (p.mix q z).value (real c.lo)
        (real top - c.rows * real c.lo) < real base ∧
      real c.hi * real c.coeff + (p.mix q z).value (real c.hi)
        (real top - c.rows * real c.hi) < real base := by
  unfold selectionOK at h
  split at h
  · rename_i p q hp hq
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hz, hleft⟩, hright⟩ := h
    have hz' : s.weight.val ≤ 1 := by
      simpa [NQ.val_ofNat] using (NQ.le_iff _ _).mp hz
    have hz₀ : (0 : ℝ) ≤ (s.weight.val : ℝ) := by exact_mod_cast s.weight.val_nonneg
    have hz₁ : (s.weight.val : ℝ) ≤ 1 := by exact_mod_cast hz'
    refine ⟨realCap p, List.mem_map_of_mem (List.mem_of_getElem? hp), realCap q,
      List.mem_map_of_mem (List.mem_of_getElem? hq), real s.weight, hz₀, hz₁, ?_, ?_⟩
    · have hlt := real_lt hleft
      rwa [val_endpointScore top c.coeff c.lo c.rows _ hl, val_mixCaps p q _ hz'] at hlt
    · have hlt := real_lt hright
      rwa [val_endpointScore top c.coeff c.hi c.rows _ hu, val_mixCaps p q _ hz'] at hlt
  · contradiction

/-- A passing cell has valid row counts throughout its half-open interval and closes every
terminal alternative associated with its frozen coefficients. -/
theorem cellOK_sound {top base cap strip : NQ} {c : Cell}
    (h : cellOK top base cap strip c = true) :
    0 < c.rows ∧ real c.lo < real c.hi ∧ real top / ((c.rows : ℝ) + 1) ≤ real c.lo ∧
      (c.rows : ℝ) * real c.hi ≤ real top ∧
      ScalarCellCloses (real top) (real base) (real c.lo) (real c.hi) (real c.coeff) c.rows
        ((terminalCaps cap strip c.small c.large c.tail).map (List.map realCap)) := by
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hrows, hwidth⟩, hlo⟩, hhi⟩, hchoices⟩ := h
  have hlo' := real_le hlo
  simp only [real, NQ.val_divNat, Rat.cast_div] at hlo'
  push_cast at hlo'
  have hhi' : c.rows * c.hi.val ≤ top.val := by
    simpa [NQ.val_nsmul] using (NQ.le_iff _ _).mp hhi
  have hhiR : (c.rows : ℝ) * real c.hi ≤ real top := by
    unfold real
    exact_mod_cast hhi'
  have hlo'Q : c.rows * c.lo.val ≤ top.val := by
    have hwidth' := ((NQ.lt_iff _ _).mp hwidth).le
    exact (mul_le_mul_of_nonneg_left hwidth' (Nat.cast_nonneg _)).trans hhi'
  refine ⟨hrows, real_lt hwidth, hlo', hhiR, ?_⟩
  unfold ScalarCellCloses
  cases hc : c.choices with
  | nil => simp [hc, terminalCaps] at hchoices
  | cons p ps =>
    cases ps with
    | nil => simp [hc, terminalCaps] at hchoices
    | cons q qs =>
      cases qs with
      | nil => simp [hc, terminalCaps] at hchoices
      | cons r rs =>
        cases rs with
        | cons v vs => simp [hc, terminalCaps] at hchoices
        | nil =>
          simp only [hc, terminalCaps, Bool.and_eq_true] at hchoices
          simp only [terminalCaps, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false]
          intro xs hxs
          rcases hxs with rfl | rfl | rfl
          · exact selectionOK_sound hlo'Q hhi' hchoices.1.1
          · exact selectionOK_sound hlo'Q hhi' hchoices.1.2
          · exact selectionOK_sound hlo'Q hhi' hchoices.2

/-- A passing chain covers every scale from its starting edge to the required endpoint.
At a row-count boundary the earlier cell is used, so its left endpoint is open. -/
theorem chainOK_cover {top base cap strip trim edge : NQ} {cells : List Cell} {a : ℝ}
    (h : chainOK top base cap strip trim edge cells = true)
    (ha : real edge < a) (ha' : a ≤ real trim) :
    ∃ c ∈ cells, real c.lo < a ∧ a ≤ real c.hi ∧ cellOK top base cap strip c = true := by
  induction cells generalizing edge with
  | nil => exact False.elim ((ha.trans_le ha').not_ge (real_le h))
  | cons c cs ih =>
    simp only [chainOK, Bool.and_eq_true] at h
    have heq : real edge = real c.lo := le_antisymm (real_le h.1.1.1) (real_le h.1.1.2)
    rcases le_or_gt a (real c.hi) with hle | hlt
    · exact ⟨c, List.mem_cons_self .., heq ▸ ha, hle, h.1.2⟩
    · obtain ⟨d, hd, hdl, hdu, hdok⟩ := ih h.2 hlt
      exact ⟨d, List.mem_cons_of_mem _ hd, hdl, hdu, hdok⟩

/-- The literal baseline has the real value of the band baseline. -/
theorem real_baseline (k : ℕ) : real (baseline k) = bandBaseline k := by
  unfold real baseline bandBaseline
  change ((NQ.ofFrac 1 ((k + 1) * (k + 2))).val : ℝ) = _
  rw [NQ.val_ofFrac 1 (Nat.mul_pos (by omega) (by omega))]
  push_cast; rfl

/-- The literal join has the real value of the band join. -/
theorem real_top (k : ℕ) : real (top k) = bandJoin k := by
  have h := real_baseline k
  unfold real at h
  unfold real top bandJoin
  rw [NQ.val_nsmul]
  push_cast
  rw [h]
  ring

/-- The branching check proves the small-scale score bound and certifies the chain. -/
theorem branchOK_sound {k : ℕ} {b : Branch} (h : branchOK k b = true) :
    0 < real b.start ∧ real b.integral + real b.start * real b.variation < bandBaseline k ∧
      chainOK (top k) (baseline k) b.cap b.strip b.trim b.start b.cells = true := by
  simp only [branchOK, Bool.and_eq_true] at h
  refine ⟨?_, ?_, h.2⟩
  · have hf := real_lt h.1.1
    simpa [real, NQ.val_ofNat] using hf
  · have hf := real_lt h.1.2
    rw [real_baseline] at hf
    simpa [real, NQ.val_mul, NQ.val_add] using hf

/-- The row count in a passing cell is constant on its half-open interval. -/
theorem floor_eq_of_cell {top base cap strip : NQ} {c : Cell} {a : ℝ}
    (h : cellOK top base cap strip c = true) (hl : real c.lo < a) (ha : 0 < a)
    (hu : a ≤ real c.hi) : ⌊real top / a⌋₊ = c.rows := by
  obtain ⟨_, _, hlo, hhi, _⟩ := cellOK_sound h
  have htop : 0 ≤ real top := by
    unfold real
    exact_mod_cast top.val_nonneg
  rw [Nat.floor_eq_iff (div_nonneg htop ha.le)]
  refine ⟨(le_div_iff₀ ha).mpr ?_, (div_lt_iff₀ ha).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans hhi
  · have ht : real top < a * ((c.rows : ℝ) + 1) :=
      (div_lt_iff₀ (by positivity)).mp (hlo.trans_lt hl)
    linarith only [ht, mul_comm a ((c.rows : ℝ) + 1)]

end Erdos361.Certificates.BandsScalar
