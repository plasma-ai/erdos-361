module

public import Erdos361.Certificates.Row26Doubled.SpecialData

/-! # Fixed-cutoff width censuses for the left doubled gate -/

@[expose] public section

namespace Erdos361.Certificates.Row21SmallDoubled

open scoped List
open Row26Doubled (tailHit tailMultiplicity pureMultiplicity allowedLabels tailValid specialReflected)

/-- The common denominator of the cutoffs, floors, and reciprocal centers. -/
def unitScale : ℕ := 637560000

/-- The integer minimum, complementary word cost and benchmark of a fixed-width census. -/
structure Census where
  minimumUnits : ℕ
  budgetUnits : ℕ
  capUnits : ℕ
  cutoffUnits : ℕ

/-- Order nine at minimum `11/500` and benchmark `3/55`. -/
def nine : Census := ⟨14026320, 332806320, 34776000, 194040000⟩

/-- Order eleven at minimum `27/1000` and benchmark `277/5000`. -/
def eleven : Census := ⟨17214120, 335994120, 35320824, 194040000⟩

/-- Order eleven through `43/140` at minimum `159/5750` and benchmark `R(7/23)`. -/
def elevenRight : Census := ⟨17629920, 336409920, 35784000, 195822000⟩

/-- The minimum and the repeated-tail first-height floor together. -/
def labelFloor (G : Census) (e b : ℕ) (T : List ℕ) (r : ℕ) : ℕ :=
  max G.minimumUnits (G.budgetUnits / tailMultiplicity e b T r)

/-- The width of a label in a pair meeting the tail. -/
def pairUnits (G : Census) : ℕ := 2 * G.cutoffUnits - G.budgetUnits

/-- Pure target reflection cuts the label width about the reciprocal. -/
def pureWidth (G : Census) (e b r floor : ℕ) : ℕ :=
  let h := pureMultiplicity e b r
  let reciprocal := unitScale / h
  if h = 0 then G.cutoffUnits - floor else max (G.cutoffUnits - reciprocal) (reciprocal - floor)

/-- Combine the bounds on the width of an occupied label. -/
def labelWidth (G : Census) (e b : ℕ) (T E : List ℕ) (r : ℕ) : ℕ :=
  let floor := labelFloor G e b T r
  let w := min (G.cutoffUnits - floor) (pureWidth G e b r floor)
  if E.any (fun s => tailHit e b T (r + s)) then min w (pairUnits G) else w

/-- The zero-class width and the label widths. -/
def widthTotal (G : Census) (e b : ℕ) (T E : List ℕ) : ℕ :=
  (G.cutoffUnits - G.minimumUnits) + (E.map (labelWidth G e b T E)).sum

/-- A word of distinct prefix labels meeting the tail whose cost shortfall below `ℓ`, taken
from the label widths, brings the width sum within the budget. -/
def lossValid (G : Census) (e b : ℕ) (T E word : List ℕ) : Bool :=
  decide word.Nodup && word.all (E.contains ·) && tailHit e b T word.sum &&
    decide (widthTotal G e b T E + (word.map fun r => G.cutoffUnits - labelWidth G e b T E r).sum ≤
      e * G.capUnits + G.budgetUnits)

def words : List (ℕ × List ℕ × List ℕ × List ℕ) := [
  (3, [0, 1, 4, 5], [1, 4, 5, 6], [5, 6]),
  (3, [0, 1, 5, 8], [1, 5, 6, 8], [5, 8]),
  (3, [0, 1, 7, 8], [1, 6, 7, 8], [6, 8]),
  (3, [0, 2, 4, 5], [2, 4, 5, 6], [2, 6]),
  (3, [0, 2, 4, 7], [2, 4, 6, 7], [2, 6]),
  (3, [0, 2, 7, 8], [2, 6, 7, 8], [6, 8]),
  (6, [0, 1, 2, 7], [1, 2, 3, 7], [1, 7]),
  (6, [0, 1, 2, 8], [1, 2, 3, 8], [1, 3]),
  (6, [0, 1, 4, 8], [1, 3, 4, 8], [3, 4]),
  (6, [0, 2, 5, 7], [2, 3, 5, 7], [3, 7]),
  (6, [0, 4, 5, 7], [3, 4, 5, 7], [4, 7]),
  (6, [0, 4, 5, 8], [3, 4, 5, 8], [3, 4])]

/-- Every tail and every possible prefix support either passes a fixed score or has a repair. -/
def check (b : ℕ) : Bool :=
  (((List.sublistsLen 3 (List.range' 1 8)).map (0 :: ·)).filter (tailValid 9 b)).all fun T =>
    (allowedLabels 9 b T).sublists.all fun E =>
      decide (widthTotal nine 9 b T E ≤ 9 * nine.capUnits) ||
      words.any (fun w => w.1 == b && w.2.1 == T && w.2.2.1 == E && lossValid nine 9 b T E w.2.2.2) ||
      specialReflected.contains (9, b, T, E)

/-- The order-nine target three. -/
theorem check_three : check 3 = true := by decide +kernel

/-- The order-nine target six. -/
theorem check_six : check 6 = true := by decide +kernel

/-- Every valid tail and prefix support passes the width budget or is a leaf of the census. -/
theorem nine_cases {b : ℕ} {T E : List ℕ}
    (hcheck : check b = true) (hT : T <+ List.range 9)
    (hvalid : tailValid 9 b T = true) (hE : E <+ allowedLabels 9 b T) :
    widthTotal nine 9 b T E ≤ 9 * nine.capUnits ∨
      (∃ word, lossValid nine 9 b T E word = true) ∨ (9, b, T, E) ∈ specialReflected := by
  have hv := hvalid
  simp only [tailValid, Bool.and_eq_true, beq_iff_eq] at hv
  have hzero : 0 ∈ T := List.contains_iff_mem.mp hv.1.1
  have hrank := hv.1.2
  have hrange : List.range 9 = 0 :: List.range' 1 8 := by decide
  have hcandidates :
      T ∈ (List.sublistsLen 3 (List.range' 1 8)).map (0 :: ·) := by
    rw [hrange] at hT
    rcases List.sublist_cons_iff.mp hT with hskip | ⟨rest, rfl, hsub⟩
    · have h := (List.mem_range'_1.mp (hskip.subset hzero)).1
      omega
    · have hlen : rest.length = 3 := by simp only [List.length_cons] at hrank; omega
      exact List.mem_map.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩
  have hmem := List.mem_filter.mpr ⟨hcandidates, hvalid⟩
  unfold check at hcheck
  have h := List.all_eq_true.mp (List.all_eq_true.mp hcheck T hmem) E (List.mem_sublists.mpr hE)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · obtain ⟨w, -, hw⟩ := List.any_eq_true.mp h
    exact Or.inr (Or.inl ⟨w.2.2.2, (Bool.and_eq_true_iff.mp hw).2⟩)
  · exact Or.inr (Or.inr h)

def elevenWords : List (List ℕ × List ℕ × List ℕ) := [
  ([0, 3, 4, 7, 10], [3, 4, 7, 10], [3, 10]),
  ([0, 4, 5, 9, 10], [4, 5, 6, 10], [4, 10]),
  ([0, 5, 8, 9, 10], [5, 6, 8, 9, 10], [5, 8]),
  ([0, 7, 8, 9, 10], [7, 8, 9, 10], [7, 9])]

def elevenCheck (G : Census) : Bool :=
  (((List.sublistsLen 4 (List.range' 1 10)).map (0 :: ·)).filter (tailValid 11 1)).all fun T =>
    (allowedLabels 11 1 T).sublists.all fun E =>
      decide (widthTotal G 11 1 T E ≤ 11 * G.capUnits) ||
      elevenWords.any (fun w => w.1 == T && w.2.1 == E && lossValid G 11 1 T E w.2.2) ||
      decide (E.length ≤ 3)

theorem eleven_checked : elevenCheck eleven = true := by decide +kernel

theorem elevenRight_checked : elevenCheck elevenRight = true := by decide +kernel

/-- A large prefix support at order eleven closes by its width sum or a word repair. -/
theorem eleven_cases {G : Census} {T E : List ℕ} (h : elevenCheck G = true) (hT : T <+ List.range 11) (hvalid : tailValid 11 1 T = true)
    (hE : E <+ allowedLabels 11 1 T) : widthTotal G 11 1 T E ≤ 11 * G.capUnits ∨
      (∃ word, lossValid G 11 1 T E word = true) ∨ E.length ≤ 3 := by
  have hv := hvalid
  simp only [tailValid, Bool.and_eq_true, beq_iff_eq] at hv
  have hzero : 0 ∈ T := List.contains_iff_mem.mp hv.1.1
  have hrank := hv.1.2
  have hrange : List.range 11 = 0 :: List.range' 1 10 := by decide
  have hcandidates : T ∈ (List.sublistsLen 4 (List.range' 1 10)).map (0 :: ·) := by
    rw [hrange] at hT
    rcases List.sublist_cons_iff.mp hT with hskip | ⟨rest, rfl, hsub⟩
    · have h := (List.mem_range'_1.mp (hskip.subset hzero)).1
      omega
    · have hlen : rest.length = 4 := by simp only [List.length_cons] at hrank; omega
      exact List.mem_map.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩
  unfold elevenCheck at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h T (List.mem_filter.mpr ⟨hcandidates, hvalid⟩))
    E (List.mem_sublists.mpr hE)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with (h | h) | h
  · exact Or.inl h
  · obtain ⟨w, -, hw⟩ := List.any_eq_true.mp h
    exact Or.inr (Or.inl ⟨w.2.2, (Bool.and_eq_true_iff.mp hw).2⟩)
  · exact Or.inr (Or.inr h)

end Erdos361.Certificates.Row21SmallDoubled
