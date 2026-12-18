module

public import Erdos361.Certificates.Row15Cells.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine certificates for the upper-middle cutoff geometry -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumUpper

open Row15Cells (Affine)

/-- An affine form in the cutoff and the minimum scale. -/
structure Plane where
  /-- Positive part of the cutoff coefficient. -/
  cutoffPos : NQ
  /-- Negative part of the cutoff coefficient. -/
  cutoffNeg : NQ
  /-- The remaining affine form in the minimum scale. -/
  localForm : Affine

namespace Plane

/-- Interpret the form at cutoff `s` and scale `a`. -/
noncomputable def val (f : Plane) (s a : ℝ) : ℝ :=
  ((f.cutoffPos.val : ℝ) - f.cutoffNeg.val) * s + f.localForm.val a

/-- A nonnegative rational constant. -/
def constant (q : NQ) : Plane := ⟨NQ.ofNat 0, NQ.ofNat 0, Affine.constant q⟩

/-- The cutoff variable. -/
def cutoff : Plane := ⟨NQ.ofNat 1, NQ.ofNat 0, Affine.constant (NQ.ofNat 0)⟩

/-- The minimum-scale variable. -/
def minimum : Plane := ⟨NQ.ofNat 0, NQ.ofNat 0, Affine.arg⟩

/-- Add two affine forms. -/
def add (f g : Plane) : Plane :=
  ⟨f.cutoffPos.add g.cutoffPos, f.cutoffNeg.add g.cutoffNeg, f.localForm.add g.localForm⟩

/-- Subtract two affine forms. -/
def sub (f g : Plane) : Plane :=
  ⟨f.cutoffPos.add g.cutoffNeg, f.cutoffNeg.add g.cutoffPos, f.localForm.sub g.localForm⟩

/-- Scale a form by a nonnegative rational. -/
def mul (f : Plane) (q : NQ) : Plane :=
  ⟨f.cutoffPos.mul q, f.cutoffNeg.mul q, f.localForm.mul q⟩

@[simp] theorem val_constant (q : NQ) (s a : ℝ) : (constant q).val s a = q.val := by
  simp [val, constant]

@[simp] theorem val_cutoff (s a : ℝ) : cutoff.val s a = s := by
  simp [val, cutoff, NQ.val_ofNat]

@[simp] theorem val_minimum (s a : ℝ) : minimum.val s a = a := by
  simp [val, minimum]

@[simp] theorem val_add (f g : Plane) (s a : ℝ) : (f.add g).val s a = f.val s a + g.val s a := by
  simp only [val, add, Affine.val_add, NQ.val_add, Rat.cast_add]
  ring

@[simp] theorem val_sub (f g : Plane) (s a : ℝ) : (f.sub g).val s a = f.val s a - g.val s a := by
  simp only [val, sub, Affine.val_sub, NQ.val_add, Rat.cast_add]
  ring

@[simp] theorem val_mul (f : Plane) (q : NQ) (s a : ℝ) : (f.mul q).val s a = f.val s a * q.val := by
  simp only [val, mul, Affine.val_mul, NQ.val_mul, Rat.cast_mul]
  ring

end Plane

/-- Every affine region inequality holds at the specified point. -/
def Holds (rows : List Plane) (s a : ℝ) : Prop := ∀ f ∈ rows, 0 ≤ f.val s a

/-- The dual linear combination of a list of region inequalities. -/
def weighted : List Plane → List NQ → Plane
  | r :: rows, w :: weights => (r.mul w).add (weighted rows weights)
  | _, _ => Plane.constant (NQ.ofNat 0)

/-- Compare two fractions in both directions, without requiring reduced numerators. -/
def same (p q : NQ) : Bool := p.le q && q.le p

/-- The residual has zero slopes and a nonnegative constant. -/
def checkGate (rows : List Plane) (goal : Plane) (weights : List NQ) : Bool :=
  let f := goal.sub (weighted rows weights)
  Nat.beq rows.length weights.length && same f.cutoffPos f.cutoffNeg &&
    same f.localForm.slopePos f.localForm.slopeNeg && f.localForm.constNeg.le f.localForm.constPos

/-- Check each affine goal using its own dual weights on the region inequalities. -/
def checkCase (rows : List Plane) : List Plane → List (List NQ) → Bool
  | [], [] => true
  | f :: goals, w :: weights => checkGate rows f w && checkCase rows goals weights
  | _, _ => false

private theorem same_sound {p q : NQ} (h : same p q = true) : (p.val : ℝ) = q.val := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact le_antisymm (Rat.cast_le.mpr ((NQ.le_iff _ _).mp h₁)) (Rat.cast_le.mpr ((NQ.le_iff _ _).mp h₂))

private theorem weighted_nonneg {s a : ℝ} {rows : List Plane} (h : Holds rows s a) (ws : List NQ) :
    0 ≤ (weighted rows ws).val s a := by
  induction rows generalizing ws with
  | nil => simp [weighted, NQ.val_ofNat]
  | cons r rows ih =>
    cases ws with
    | nil => simp [weighted, NQ.val_ofNat]
    | cons w ws =>
      change 0 ≤ ((r.mul w).add (weighted rows ws)).val s a
      rw [Plane.val_add, Plane.val_mul]
      have h₀ : (0 : ℝ) ≤ w.val := by exact_mod_cast w.val_nonneg
      have hr := h r (by simp)
      exact add_nonneg (mul_nonneg hr h₀) (ih (fun f hf => h f (by simp [hf])) ws)

/-- Verified dual weights prove the desired affine comparison throughout the region. -/
theorem checkGate_sound {rows : List Plane} {f : Plane} {w : List NQ} {s a : ℝ}
    (h : checkGate rows f w = true) (hrows : Holds rows s a) : 0 ≤ f.val s a := by
  let d := f.sub (weighted rows w)
  change (Nat.beq rows.length w.length && same d.cutoffPos d.cutoffNeg &&
    same d.localForm.slopePos d.localForm.slopeNeg && d.localForm.constNeg.le d.localForm.constPos) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, h₀⟩, h₁⟩, h₂⟩ := h
  have hconstant : (d.localForm.constNeg.val : ℝ) ≤ d.localForm.constPos.val :=
    Rat.cast_le.mpr ((NQ.le_iff _ _).mp h₂)
  have hd : 0 ≤ d.val s a := by
    rw [Plane.val, Affine.val, same_sound h₀, same_sound h₁]
    simpa using sub_nonneg.mpr hconstant
  exact (weighted_nonneg hrows w).trans (sub_nonneg.mp (by simpa only [d, Plane.val_sub] using hd))

/-- The certificate for a region proves each of its requested gates. -/
theorem checkCase_sound {rows gates : List Plane} {ws : List (List NQ)} {s a : ℝ}
    (h : checkCase rows gates ws = true) (hr : Holds rows s a) : Holds gates s a := by
  induction gates generalizing ws with
  | nil => simp [Holds]
  | cons f gates ih =>
    cases ws with
    | nil => simp [checkCase] at h
    | cons w ws =>
      have ⟨h₀, h₁⟩ := Bool.and_eq_true_iff.mp h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact checkGate_sound h₀ hr
      · exact ih h₁ g hg

local notation "S" => Plane.cutoff
local notation "A" => Plane.minimum
local notation "c" => fun n d => Plane.constant (NQ.ofFrac n d)
local notation "qs" => fun (g : Plane) n d => Plane.mul g (NQ.ofFrac n d)

/-- The upper-band target mass `(3s - 1/2) / 7`. -/
def benchmarkForm : Plane := (qs S 3 7).sub (c 1 14)

/-- The trim cutoff `(1 + 5a) / 4`. -/
def trimForm : Plane := qs ((c 1 1).add (qs A 5 1)) 1 4

/-- The rectangle of upper-band cutoff and minimum scales. -/
def boxRows : List Plane := [Plane.cutoff.sub (c 3 8), (c 2 5).sub S, Plane.minimum.sub (c 1 10), (c 1 8).sub A]

/-- The branch in which the top is clipped by the trimmed cutoff. -/
def trimmedRows : List Plane := boxRows ++ [Plane.cutoff.sub trimForm]

/-- The branch in which the top cutoff is retained. -/
def untrimmedRows : List Plane := boxRows ++ [trimForm.sub S]

/-- The potential excess after applying the outer pair and the fixed fourfold cap. -/
def excessForm : Plane := ((Plane.cutoff.sub trimForm).add (qs A 11 14)).sub benchmarkForm

/-- The left endpoint of the excluded shell reflection interval. -/
def leftForm : Plane := ((c 1 1).sub (qs S 2 1)).add (qs excessForm 2 1)

/-- The right endpoint of the excluded shell reflection interval. -/
def rightForm : Plane := ((c 1 1).sub (qs trimForm 2 1)).sub (qs excessForm 2 1)

/-- The window budgets, bottom width, and top-shortening cost. -/
def commonGates (t : Plane) : List Plane :=
  let r := t.sub (qs A 3 1)
  [r, (qs A 3 4).sub r, ((c 1 1).add (qs A 5 1)).sub (qs t 4 1),
    ((c 1 1).add (qs A 2 1)).sub (qs t 3 1), ((qs ((c 1 1).add A) 1 3).add (qs A 1 4)).sub t]

/-- A growing fourfold index is bounded directly in the trimmed region. -/
def trimmedGates : List Plane := commonGates trimForm ++
  [benchmarkForm.sub ((Plane.cutoff.sub trimForm).add (qs A 3 4))]

/-- A fixed fourfold index is bounded directly in the untrimmed region. -/
def untrimmedGates : List Plane := commonGates S ++
  [benchmarkForm.sub ((qs A 19 28).add (qs (Plane.cutoff.sub (qs A 3 1)) 2 7))]

/-- The shell exclusion is used when the provisional upper bound exceeds the benchmark. -/
def shellRows : List Plane := trimmedRows ++ [excessForm]

/-- The excluded interval is ordered, lies in the middle window, and loses enough mass. -/
def shellGates : List Plane :=
  let r := rightForm.sub leftForm
  [leftForm.sub (trimForm.sub (qs A 2 1)), (trimForm.sub A).sub rightForm, r,
    (qs r 2 7).sub excessForm]

/-- The centered donor is used where the growing-index bound exceeds the benchmark. -/
def donorRows : List Plane := untrimmedRows ++ [(qs A 3 4).sub benchmarkForm]

/-- The two centered eightfold radii both satisfy the remaining mass budget. -/
def donorGates : List Plane :=
  [benchmarkForm.sub ((qs A 9 14).add ((c 1 8).sub A)),
    benchmarkForm.sub ((qs A 9 14).add ((Plane.cutoff.sub (qs A 2 1)).sub (c 1 8)))]

end Erdos361.Certificates.Row17MediumUpper
