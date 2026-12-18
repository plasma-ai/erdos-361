module

public import Erdos361.Certificates.Row17MediumUpper.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact affine bands for the late Row 16 parameter cover -/

@[expose] public section

namespace Erdos361.Certificates.Row16UpperCover

open Row15Cells (Affine)
open Row17MediumUpper (Plane Holds)

/-- The first cutoff of the late strip. -/
def startQ : NQ := NQ.ofFrac 256 825

/-- The last cutoff of the late strip. -/
def stopQ : NQ := NQ.ofFrac 19 60

/-- The lower limiting minimum scale as a function of the cutoff. -/
def bottom : Affine := ⟨NQ.ofNat 0, NQ.ofFrac 2 3, NQ.ofFrac 2 9, NQ.ofNat 0⟩

/-- The upper limiting minimum scale. -/
def top : Affine := Affine.constant (NQ.ofFrac 17 200)

/-- The conclusion used for the remaining prefix after interleaving. -/
inductive Finish where
  | packing
  | sixteenfold
  | sparse (mesh : ℕ)

/-- A region specified by its window count, slack and final prefix bound. -/
structure Route where
  windows : ℕ
  shifted : Bool
  finish : Finish

/-- A band begins at the preceding band's upper edge. -/
structure Band where
  upper : Affine
  route : Route

/-- A cutoff strip begins at the preceding strip's upper endpoint. -/
structure Strip where
  upper : NQ
  bands : List Band

/-- Natural fractions for the sparse prefix allowance. -/
def capQ (x : NQ) : NQ :=
  let q := x.mul x
  q.div (((NQ.ofNat 1).add x).tsub (q.divNat 4))

/-- The signed affine chord of the sparse prefix allowance on the hundredth mesh. -/
def chordForm (mesh : ℕ) (A : Plane) : Plane :=
  let lo := NQ.ofFrac mesh 100
  let hi := NQ.ofFrac (mesh + 1) 100
  let δ := A.sub (Plane.constant lo)
  (Plane.constant (capQ lo)).add
    ((δ.mul ((capQ hi).nsmul 100)).sub (δ.mul ((capQ lo).nsmul 100)))

/-- The benchmark as an affine form. -/
def rampForm : Plane :=
  (Plane.cutoff.mul (NQ.ofFrac 2 7)).sub (Plane.constant (NQ.ofFrac 1 42))

/-- The retained cutoff after the interleaved windows. -/
def Route.retained (r : Route) : Plane :=
  Plane.cutoff.sub (Plane.minimum.mul (NQ.ofNat r.windows))

/-- The mass available below the retained cutoff. -/
def Route.allowance (r : Route) : Plane :=
  rampForm.sub (Plane.minimum.mul (NQ.ofFrac r.windows 4))

/-- The doubled-budget difference before adding the projections' periods. -/
def Route.residue (r : Route) : Plane :=
  ((Plane.cutoff.mul (NQ.ofNat 4)).sub (Plane.constant (NQ.ofNat 1))).sub
    (Plane.minimum.mul (NQ.ofNat r.windows))

/-- The extra tail allowance per unit of the minimum scale. -/
def Route.extra (r : Route) : NQ := if r.shifted then NQ.ofFrac 4 5 else NQ.ofNat 0

/-- All of a route's weak affine hypotheses. -/
def Route.conditions (r : Route) : List Plane :=
  let A := r.retained
  let T := r.allowance
  let S := Plane.cutoff
  let a := Plane.minimum
  let p := r.windows / 2
  [A, (a.mul (NQ.ofNat p)).sub r.residue,
    (a.mul ((NQ.ofFrac p 2).add r.extra)).sub r.residue] ++
  (if r.shifted then [a.sub (Plane.constant (NQ.ofFrac 3 100))] else []) ++
  match r.finish with
  | .packing => [T, (T.sub A).add a]
  | .sixteenfold => [T, ((a.mul (NQ.ofNat 3)).sub S).add (rampForm.mul (NQ.ofNat 2)),
      (((Plane.constant (NQ.ofNat 1)).sub (S.mul (NQ.ofNat 2))).add
        (rampForm.mul (NQ.ofNat 2))).sub (a.mul (NQ.ofNat 8)),
      (rampForm.mul (NQ.ofNat 16)).sub (Plane.constant (NQ.ofNat 1))]
  | .sparse j => [A.sub (Plane.constant (NQ.ofFrac j 100)),
      (Plane.constant (NQ.ofFrac (j + 1) 100)).sub A,
      (T.mul (NQ.ofNat 16)).sub A, T.sub (chordForm j A)]

/-- Check the natural-number side conditions on the selected route. -/
def Route.valid (r : Route) : Bool :=
  Nat.ble 2 r.windows && match r.finish with
    | .packing => true
    | .sixteenfold => Nat.beq r.windows 4
    | .sparse j => Nat.blt j 20

/-- Restrict a two-variable affine form to an affine line in the cutoff. -/
def onLine (f : Plane) (g : Affine) : Affine :=
  ((⟨f.cutoffPos, f.cutoffNeg, f.localForm.constPos, f.localForm.constNeg⟩ : Affine).add
    (g.mul f.localForm.slopePos)).sub (g.mul f.localForm.slopeNeg)

/-- Evaluation of the restricted form. -/
theorem onLine_val (f : Plane) (g : Affine) (s : ℝ) :
    (onLine f g).val s = f.val s (g.val s) := by
  simp only [onLine, Affine.val_sub, Affine.val_add, Affine.val_mul, Plane.val]
  simp only [Affine.val]
  ring

/-- Check each affine hypothesis at all four vertices of a band. -/
def bandCheck (l u : NQ) (lower : Affine) (b : Band) : Bool :=
  (b.upper.sub lower).checkLE l u && b.route.valid &&
    b.route.conditions.all fun f => (onLine f lower).checkLE l u && (onLine f b.upper).checkLE l u

/-- Check the vertical band chain from the carried lower edge through the top edge. -/
def bandChain (l u : NQ) (lower : Affine) : List Band → Bool
  | [] => false
  | [b] => bandCheck l u lower b && (b.upper.sub top).checkLE l u
  | b :: c :: bs => bandCheck l u lower b && bandChain l u b.upper (c :: bs)

/-- Check all bands of one cutoff strip. -/
def stripCheck (l : NQ) (strip : Strip) : Bool :=
  l.lt strip.upper && bandChain l strip.upper bottom strip.bands

/-- Check consecutive closed cutoff strips through the prescribed final cutoff. -/
def coverCheck (l : NQ) : List Strip → Bool
  | [] => false
  | [strip] => stripCheck l strip && stopQ.le strip.upper
  | strip :: next :: rest => stripCheck l strip && coverCheck strip.upper (next :: rest)

private theorem plane_between (f : Plane) {s lo a hi : ℝ} (hl : lo ≤ a) (hh : a ≤ hi)
    (hlo : 0 ≤ f.val s lo) (hhi : 0 ≤ f.val s hi) : 0 ≤ f.val s a := by
  let m : ℝ := (f.localForm.slopePos.val : ℝ) - f.localForm.slopeNeg.val
  by_cases hm : 0 ≤ m
  · have hd : f.val s a - f.val s lo = m * (a - lo) := by
      unfold Plane.val Affine.val m
      ring
    linarith only [hd, hlo, mul_nonneg hm (sub_nonneg.mpr hl)]
  · have hd : f.val s a - f.val s hi = m * (a - hi) := by
      unfold Plane.val Affine.val m
      ring
    linarith only [hd, hhi, mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) (sub_nonpos.mpr hh)]

private theorem bandCheck_sound {l u : NQ} {lower : Affine} {b : Band} {s a : ℝ}
    (h : bandCheck l u lower b = true) (hls : (l.val : ℝ) ≤ s) (hsu : s ≤ (u.val : ℝ))
    (hl : lower.val s ≤ a) (hu : a ≤ b.upper.val s) : b.route.valid = true ∧ Holds b.route.conditions s a := by
  simp only [bandCheck, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.2, fun f hf => ?_⟩
  obtain ⟨hf₀, hf₁⟩ := h.2 f hf
  apply plane_between f hl hu
  · rw [← onLine_val]
    exact Affine.checkLE_sound hf₀ hls hsu
  · rw [← onLine_val]
    exact Affine.checkLE_sound hf₁ hls hsu

private theorem bandChain_sound {l u : NQ} {bs : List Band} {s a : ℝ}
    (hls : (l.val : ℝ) ≤ s) (hsu : s ≤ (u.val : ℝ)) (htop : a ≤ top.val s)
    {lower : Affine} (h : bandChain l u lower bs = true) (ha : lower.val s ≤ a) :
    ∃ r : Route, r.valid = true ∧ Holds r.conditions s a := by
  induction bs generalizing lower with
  | nil => simp [bandChain] at h
  | cons b rest ih =>
    cases rest with
    | nil =>
      have h' := Bool.and_eq_true_iff.mp h
      have hb := Affine.checkLE_sound h'.2 hls hsu
      rw [Affine.val_sub] at hb
      exact ⟨b.route, bandCheck_sound h'.1 hls hsu ha (by linarith only [hb, htop])⟩
    | cons c rest =>
      have h' := Bool.and_eq_true_iff.mp h
      by_cases hab : a ≤ b.upper.val s
      · exact ⟨b.route, bandCheck_sound h'.1 hls hsu ha hab⟩
      · exact ih h'.2 (le_of_not_ge hab)

/-- A checked chain supplies a concrete valid route at each point of the closed domain. -/
theorem coverCheck_sound {l : NQ} {strips : List Strip} {s a : ℝ}
    (h : coverCheck l strips = true) (hl : (l.val : ℝ) ≤ s) (hu : s ≤ (stopQ.val : ℝ))
    (ha : bottom.val s ≤ a) (hat : a ≤ top.val s) :
    ∃ r : Route, r.valid = true ∧ Holds r.conditions s a := by
  induction strips generalizing l with
  | nil => simp [coverCheck] at h
  | cons strip rest ih =>
    cases rest with
    | nil =>
      have h' := Bool.and_eq_true_iff.mp h
      have hstop : (stopQ.val : ℝ) ≤ strip.upper.val := Rat.cast_le.mpr ((NQ.le_iff _ _).mp h'.2)
      exact bandChain_sound hl (hu.trans hstop) hat (Bool.and_eq_true_iff.mp h'.1).2 ha
    | cons next rest =>
      have h' := Bool.and_eq_true_iff.mp h
      by_cases hs : s ≤ (strip.upper.val : ℝ)
      · exact bandChain_sound hl hs hat (Bool.and_eq_true_iff.mp h'.1).2 ha
      · exact ih h'.2 (le_of_not_ge hs)

end Erdos361.Certificates.Row16UpperCover
