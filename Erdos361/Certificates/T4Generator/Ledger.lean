module

public import Erdos361.Certificates.T4Generator.Sound

/-! # Rectangle covers of the row 19 ledgers

Each accepted cell of a ledger run gives a closed rectangle of cutoffs and minimum scales.
A ledger lists closed cutoff slabs and, for each slab, rectangles that span it and chain across
the scale range. The checker confirms the chains; `ledgerOK_sound` returns a rectangle at every
point of the ledger. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- A closed rectangle of cutoffs `[sLo, sHi]` and minimum scales `[aLo, aHi]`. -/
structure Rect where
  /-- The least cutoff. -/
  sLo : NQ
  /-- The greatest cutoff. -/
  sHi : NQ
  /-- The least minimum scale. -/
  aLo : NQ
  /-- The greatest minimum scale. -/
  aHi : NQ

/-- The least cutoff `11 B / 3 + 1/10` at which the row 19 ramp `3 s / 11 - 3/110` reaches
`B`. -/
def rampInv (B : NQ) : NQ := NQ.add (NQ.mul (NQ.ofFrac 11 3) B) (NQ.ofFrac 1 10)

/-- The right end `(11 z - 11 B - 3/10) / 8` of the collar of a bound `B` at the cutoff `z`. -/
def collarEnd (z B : NQ) : NQ :=
  NQ.divNat (NQ.tsub (NQ.nsmul 11 z) (NQ.add (NQ.nsmul 11 B) (NQ.ofFrac 3 10))) 8

/-- The run's benchmark is at most the ramp at its cutoff. -/
def belowRamp (r : Run) : Bool := NQ.le (rampInv r.benchmark) r.cutoff

/-- The collar rectangle of one cell of a run. -/
def cellRect (r : Run) (c : Cell) : Rect :=
  ⟨rampInv r.benchmark, collarEnd r.cutoff r.benchmark, c.lo, c.hi⟩

/-- The collar rectangles of all cells of a run. -/
def runRects (r : Run) : List Rect := r.cells.map (cellRect r)

/-- The sixfold rectangle `[2/9, 18629/82500] × [49/500, 1/10]` of row 19. -/
def sixfoldRect : Rect := ⟨NQ.ofFrac 2 9, NQ.ofFrac 18629 82500, NQ.ofFrac 49 500, NQ.ofFrac 1 10⟩

/-- A rectangle inside the refined short range of row 19: cutoffs in `[5/22, 19/80]` and scales
from `23/625` through `(11 s + 11/20) / 81` at its least cutoff `s`. -/
def refinedOK (R : Rect) : Bool :=
  NQ.le (NQ.ofFrac 5 22) R.sLo && NQ.le R.sHi (NQ.ofFrac 19 80) &&
    NQ.le (NQ.ofFrac 23 625) R.aLo &&
    NQ.le R.aHi (NQ.divNat (NQ.add (NQ.nsmul 11 R.sLo) (NQ.ofFrac 11 20)) 81)

/-- A closed cutoff slab with indices into the rectangle list. -/
structure Slab where
  /-- The least cutoff. -/
  lo : NQ
  /-- The greatest cutoff. -/
  hi : NQ
  /-- The rectangles that chain across the scale range on this slab. -/
  rects : List ℕ

/-- The selected rectangles of a slab. -/
def Slab.select (slab : Slab) (rects : List Rect) : List Rect :=
  slab.rects.filterMap (fun i => rects[i]?)

/-- Rectangles that span the slab `[lo, hi]` and chain from `reach` to `finish` in scale. -/
def scaleCover (lo hi finish : NQ) : List Rect → NQ → Bool
  | [], reach => NQ.le finish reach
  | R :: Rs, reach => NQ.le R.sLo lo && NQ.le hi R.sHi && NQ.le R.aLo reach &&
    scaleCover lo hi finish Rs (NQ.max reach R.aHi)

/-- Consecutive slabs chain from `reach` to `finish` in cutoff. -/
def cutoffCover (finish : NQ) : List Slab → NQ → Bool
  | [], reach => NQ.le finish reach
  | slab :: ss, reach => NQ.le slab.lo reach && cutoffCover finish ss (NQ.max reach slab.hi)

/-- A ledger covers `[sLo, sHi] × [aLo, aHi]` by its slabs and rectangles. -/
def ledgerOK (rects : List Rect) (target : Rect) (slabs : List Slab) : Bool :=
  slabs.all (fun slab => scaleCover slab.lo slab.hi target.aHi (slab.select rects) target.aLo) &&
    cutoffCover target.sHi slabs target.sLo && NQ.lt target.sLo target.sHi &&
    NQ.lt target.aLo target.aHi

/-- Every selected rectangle belongs to the rectangle list. -/
theorem Slab.mem_of_select {slab : Slab} {rects : List Rect} {R : Rect}
    (h : R ∈ slab.select rects) : R ∈ rects := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

/-- A checked scale chain gives a rectangle at every scale of a slab. -/
theorem scaleCover_sound {lo hi finish : NQ} {s a : ℝ} (hslo : (lo.val : ℝ) ≤ s)
    (hshi : s ≤ (hi.val : ℝ)) (hafin : a ≤ (finish.val : ℝ)) :
    ∀ (Rs : List Rect) (reach : NQ), (reach.val : ℝ) ≤ a → (reach.val : ℝ) < finish.val →
      scaleCover lo hi finish Rs reach = true →
      ∃ R ∈ Rs, (R.sLo.val : ℝ) ≤ s ∧ s ≤ R.sHi.val ∧ (R.aLo.val : ℝ) ≤ a ∧ a ≤ R.aHi.val := by
  intro Rs
  induction Rs with
  | nil =>
    intro reach _ hreach h
    exact absurd (cast_le h) (not_le.mpr hreach)
  | cons R Rs ih =>
    intro reach hra hreach hcov
    simp only [scaleCover, Bool.and_eq_true] at hcov
    obtain ⟨⟨⟨hlo, hhi⟩, hal⟩, hrest⟩ := hcov
    by_cases har : a ≤ (R.aHi.val : ℝ)
    · exact ⟨R, by simp, (cast_le hlo).trans hslo, hshi.trans (cast_le hhi),
        (cast_le hal).trans hra, har⟩
    · have hstep : ((NQ.max reach R.aHi).val : ℝ) ≤ a := by
        rw [cast_max]
        exact max_le hra (le_of_not_ge har)
      have hlt : ((NQ.max reach R.aHi).val : ℝ) < finish.val := by
        rw [cast_max]
        exact max_lt hreach ((lt_of_not_ge har).trans_le hafin)
      obtain ⟨x, hx, hrest⟩ := ih _ hstep hlt hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, hrest⟩

/-- A checked cutoff chain gives a slab at every cutoff. -/
theorem cutoffCover_sound {finish : NQ} {s : ℝ} (hs : s ≤ (finish.val : ℝ)) :
    ∀ (slabs : List Slab) (reach : NQ), (reach.val : ℝ) ≤ s → (reach.val : ℝ) < finish.val →
      cutoffCover finish slabs reach = true →
      ∃ slab ∈ slabs, (slab.lo.val : ℝ) ≤ s ∧ s ≤ slab.hi.val := by
  intro slabs
  induction slabs with
  | nil =>
    intro reach _ hreach h
    exact absurd (cast_le h) (not_le.mpr hreach)
  | cons slab slabs ih =>
    intro reach hreach hlt hcover
    simp only [cutoffCover, Bool.and_eq_true] at hcover
    by_cases hhi : s ≤ (slab.hi.val : ℝ)
    · exact ⟨slab, by simp, (cast_le hcover.1).trans hreach, hhi⟩
    · have hnext : ((NQ.max reach slab.hi).val : ℝ) ≤ s := by
        rw [cast_max]
        exact max_le hreach (le_of_not_ge hhi)
      have hnextlt : ((NQ.max reach slab.hi).val : ℝ) < finish.val := by
        rw [cast_max]
        exact max_lt hlt ((lt_of_not_ge hhi).trans_le hs)
      obtain ⟨x, hx, hxs⟩ := ih _ hnext hnextlt hcover.2
      exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩

/-- A checked ledger gives a rectangle at every point of its target. -/
theorem ledgerOK_sound {rects : List Rect} {target : Rect} {slabs : List Slab}
    (h : ledgerOK rects target slabs = true) {s a : ℝ} (hs₀ : (target.sLo.val : ℝ) ≤ s)
    (hs₁ : s ≤ target.sHi.val) (ha₀ : (target.aLo.val : ℝ) ≤ a) (ha₁ : a ≤ target.aHi.val) :
    ∃ R ∈ rects, (R.sLo.val : ℝ) ≤ s ∧ s ≤ R.sHi.val ∧ (R.aLo.val : ℝ) ≤ a ∧ a ≤ R.aHi.val := by
  simp only [ledgerOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hslabs, hcover⟩, hslt⟩, halt⟩ := h
  obtain ⟨slab, hslab, hlo, hhi⟩ := cutoffCover_sound hs₁ slabs target.sLo hs₀
    (by exact_mod_cast (NQ.lt_iff _ _).mp hslt) hcover
  obtain ⟨R, hR, hRs⟩ := scaleCover_sound hlo hhi ha₁ _ target.aLo ha₀
    (by exact_mod_cast (NQ.lt_iff _ _).mp halt) (hslabs slab hslab)
  exact ⟨R, Slab.mem_of_select hR, hRs⟩

end Erdos361.Certificates.T4Generator
