module

public import Erdos361.Certificates.A15Powers.BoostSixLiteral
public import Erdos361.Certificates.A15Powers.SixCoverage
import Erdos361.Certificates.A15Powers.Data

/-! # Checked literal widths for the nonintegral boost quotients -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

private def W (h m k : ℕ) : BoostBound := .width ⟨h, m, k⟩

private def R (n d : ℕ) : BoostBound := .reflected (NQ.ofFrac n d)

private def rows11 : List (List ℕ × List BoostBound) := [
  ([0, 5], [R 209691 770000, W 2 1 0, W 2 1 0, W 4 1 0, R 0 1, W 2 7 9, W 2 2 0, W 2 1 0,
    W 3 1 0, W 2 2 0, W 3 3 0]),
  ([0, 7], [W 0 0 0, W 2 1 0, W 3 1 0, W 2 3 4, W 2 3 0, W 2 1 0, W 4 1 0, W 2 6 8,
    W 2 2 0, W 2 1 0, W 2 2 0]),
  ([0, 8], [W 0 0 0, W 2 1 0, W 4 1 0, W 2 4 4, W 2 1 0, W 3 2 0, W 2 2 0, W 2 1 0,
    W 6 1 0, W 2 2 0, W 3 1 0]),
  ([0, 10], [W 0 0 0, W 2 1 0, W 2 1 0, W 2 1 0, W 3 1 0, W 4 1 0, W 2 2 0, W 2 2 0,
    R 0 1, W 2 4 5, R 613 3080])
]

private def rows16 : List (List ℕ × List BoostBound) :=
  sixRows.map fun ((x, y), cs) => ([0, y, x], cs.map BoostBound.width)

private def rows17 : List (List ℕ × List BoostBound) := [
  ([0, 15, 2], [W 0 0 0, W 2 1 0, W 2 7 9, W 2 1 0, W 3 3 0, W 2 1 0, W 3 2 0, W 3 1 0,
    W 2 2 0, W 4 1 0, W 4 1 0, W 2 2 0, W 3 1 0, W 2 3 4, W 2 1 0, W 2 6 8,
    W 2 1 0]),
  ([0, 8, 4], [W 0 0 0, W 2 1 0, W 2 1 0, W 4 1 0, W 6 1 0, W 2 2 0, W 2 1 0, W 4 1 0,
    W 6 1 0, W 2 2 0, W 2 1 0, W 3 1 0, W 5 1 0, W 2 4 4, W 2 1 0, W 3 1 0,
    W 3 2 0]),
  ([0, 11, 5], [W 0 0 0, W 2 1 0, W 2 1 0, W 3 1 0, W 2 2 0, W 6 1 0, W 2 3 0, W 2 1 0,
    W 2 1 0, W 4 1 0, W 3 2 0, W 6 2 0, W 2 2 0, W 2 1 0, W 3 1 0, W 4 1 0,
    W 4 2 0]),
  ([0, 12, 5], [W 0 0 0, W 2 1 0, W 2 3 0, W 3 1 0, W 4 1 0, W 6 1 0, W 2 1 0, W 2 4 5,
    W 2 1 0, W 2 2 0, W 3 2 0, W 2 1 0, W 2 8 10, W 2 1 0, W 2 2 0, W 4 1 0,
    W 3 1 0]),
  ([0, 16, 8], [W 0 0 0, W 2 1 0, W 2 1 0, W 2 1 0, W 3 1 0, W 4 1 0, W 3 2 0, W 3 3 5,
    W 2 11 15, W 2 2 0, W 2 1 0, W 2 1 0, W 3 1 0, W 4 1 0, W 2 2 0, W 2 3 0,
    W 2 6 0]),
  ([0, 16, 15], [W 0 0 0, W 2 1 0, W 2 1 0, W 2 1 0, W 2 1 0, W 2 1 0, W 3 1 0, W 3 1 0,
    W 4 1 0, W 4 1 0, W 2 2 0, W 2 2 0, W 3 2 0, W 2 3 4, W 2 4 0, W 2 6 8,
    W 2 12 16])
]

private def rows22 : List (List ℕ × List BoostBound) := [
  ([0, 19, 16, 3], [W 0 0 0, W 4 1 0, W 2 1 0, W 2 6 8, W 4 1 0, W 2 1 0, W 2 3 4, W 2 2 0,
    W 2 1 0, W 2 2 0, W 3 2 0, W 2 1 0, W 4 1 0, W 4 2 0, W 2 1 0, W 3 1 0,
    W 2 5 7, W 3 1 0, W 2 1 0, W 2 10 14, W 3 1 0, W 2 1 0]),
  ([0, 21, 20, 19], [W 0 0 0, W 2 2 0, W 2 1 0, W 2 1 0, W 2 1 0, W 2 1 0, W 2 1 0, W 2 1 0,
    W 2 1 0, W 3 1 0, W 3 1 0, W 3 1 0, W 4 1 0, W 4 1 0, W 4 1 0, W 2 2 0,
    W 3 2 0, W 5 1 0, W 4 2 0, W 2 5 0, W 6 1 0, W 6 2 0])
]

private def captions (cs : List BoostBound) (g : Gate) : List (ℕ × ℚ) :=
  (boostReflected g cs).map fun (r, q) => (r, q.val)

/-- The two sets of reflected receiver caps at order eleven. -/
def elevenReceiverCaps (core : List ℕ) : List (ℕ × ℚ) :=
  if core == [0, 5] then [(0, 209691 / 770000), (4, 0)]
  else if core == [0, 10] then [(8, 0), (10, 613 / 3080)]
  else []

private theorem keys11 : rows11.map Prod.fst = (sixLevels 11 1 1).map (0 :: ·) := by decide +kernel
private theorem keys16 : rows16.map Prod.fst = (sixLevels 16 8 2).map (0 :: ·) := by decide +kernel
private theorem keys17 : rows17.map Prod.fst = (sixLevels 17 1 2).map (0 :: ·) := by decide +kernel
private theorem keys22 : rows22.map Prod.fst =
    ((sixLevels 22 2 3).filter fun xs => !(xs.contains 11)).map (0 :: ·) := by decide +kernel

private theorem score11 : rows11.all (fun p =>
    boostLiteralOK (boostGate 11 1 2) p.1 p.2 &&
    decide (captions p.2 (boostGate 11 1 2) = elevenReceiverCaps p.1)) = true := by decide +kernel

private theorem score16 : rows16.all (fun p =>
    boostLiteralOK (boostGate 16 8 3) p.1 p.2 &&
    decide (captions p.2 (boostGate 16 8 3) = [])) = true := by decide +kernel

private theorem score17 : rows17.all (fun p =>
    boostLiteralOK (boostGate 17 1 3) p.1 p.2 &&
    decide (captions p.2 (boostGate 17 1 3) = [])) = true := by decide +kernel

private theorem score22 : rows22.all (fun p =>
    boostLiteralOK (boostGate 22 2 4) p.1 p.2 &&
    decide (captions p.2 (boostGate 22 2 4) = [])) = true := by decide +kernel

private theorem lookup_row {g : Gate} {rows : List (List ℕ × List BoostBound)} {core : List ℕ}
    {expected : List ℕ → List (ℕ × ℚ)}
    (hs : rows.all (fun p => boostLiteralOK g p.1 p.2 && decide (captions p.2 g = expected p.1)) = true)
    (h : core ∈ rows.map Prod.fst) :
    ∃ cs, boostLiteralOK g core cs = true ∧
      (boostReflected g cs).map (fun (r, q) => (r, q.val)) = expected core := by
  obtain ⟨⟨c, cs⟩, hp, rfl⟩ := List.mem_map.mp h
  have hb := List.all_eq_true.mp hs (c, cs) hp
  exact ⟨cs, (Bool.and_eq_true_iff.mp hb).1, of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2⟩

/-- Every order-eleven input has a checked score row with its two possible receiver charges. -/
theorem boost11_lookup {xs : List ℕ} (h : xs ∈ sixLevels 11 1 1) :
    ∃ cs, boostLiteralOK (boostGate 11 1 2) (0 :: xs) cs = true ∧
      (boostReflected (boostGate 11 1 2) cs).map (fun (r, q) => (r, q.val)) =
        elevenReceiverCaps (0 :: xs) := by
  apply lookup_row score11
  rw [keys11]
  exact List.mem_map.mpr ⟨xs, h, rfl⟩

/-- Every order-sixteen input at target eight has an ordinary checked score row. -/
theorem boost16_lookup {xs : List ℕ} (h : xs ∈ sixLevels 16 8 2) :
    ∃ cs, boostLiteralOK (boostGate 16 8 3) (0 :: xs) cs = true ∧
      (boostReflected (boostGate 16 8 3) cs).map (fun (r, q) => (r, q.val)) = [] := by
  apply lookup_row (expected := fun _ => []) score16
  rw [keys16]
  exact List.mem_map.mpr ⟨xs, h, rfl⟩

/-- Every order-seventeen input has an ordinary checked score row. -/
theorem boost17_lookup {xs : List ℕ} (h : xs ∈ sixLevels 17 1 2) :
    ∃ cs, boostLiteralOK (boostGate 17 1 3) (0 :: xs) cs = true ∧
      (boostReflected (boostGate 17 1 3) cs).map (fun (r, q) => (r, q.val)) = [] := by
  apply lookup_row (expected := fun _ => []) score17
  rw [keys17]
  exact List.mem_map.mpr ⟨xs, h, rfl⟩

/-- An order-twenty-two input with no label eleven has a checked score row. -/
theorem boost22_lookup {xs : List ℕ} (h : xs ∈ sixLevels 22 2 3) (h11 : 11 ∉ xs) :
    ∃ cs, boostLiteralOK (boostGate 22 2 4) (0 :: xs) cs = true ∧
      (boostReflected (boostGate 22 2 4) cs).map (fun (r, q) => (r, q.val)) = [] := by
  apply lookup_row (expected := fun _ => []) score22
  rw [keys22]
  exact List.mem_map.mpr ⟨xs, List.mem_filter.mpr ⟨h, by simp [h11]⟩, rfl⟩

private theorem boost22_period_checked :
    (sixLevels 22 2 3).all (fun xs => !(xs.contains 11) ||
      (0 :: xs).all (fun r => (0 :: xs).contains ((r + 11) % 22))) = true := by decide +kernel

/-- A surviving literal input at order twenty-two containing eleven is periodic. -/
theorem boost22_period {xs : List ℕ} (h : xs ∈ sixLevels 22 2 3) (h11 : 11 ∈ xs) :
    ∀ r ∈ 0 :: xs, (r + 11) % 22 ∈ 0 :: xs := by
  have hb := List.all_eq_true.mp boost22_period_checked xs h
  have hkeep : (0 :: xs).all (fun r => (0 :: xs).contains ((r + 11) % 22)) = true := by
    simpa only [List.contains_iff_mem.mpr h11, Bool.not_true, Bool.false_or] using hb
  intro r hr
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hkeep r hr)

end Erdos361.Certificates.A15Powers
