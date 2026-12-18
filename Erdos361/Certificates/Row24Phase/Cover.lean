module

public import Erdos361.Certificates.Row24Phase.Sound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cover of a band by its trapezoids

A band is the region `lo(s) ≤ a ≤ hi(s)` between two lines of the cutoff. Its heights cut it
into slabs; in each slab the trapezoids spanning it form a chain: the first left side is at most
`lo`, each right side is at least the next left side, and the last right side is at least `hi`,
at both ends of the slab (`coverOK`). Sides and lines are affine in `s`, so the comparisons hold
across the slab, and every point of the band lies in a trapezoid of the chain
(`coverOK_mem`). `band_le` then bounds the prefix mass on the band by `Cell.sound`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Certificates.Row24Phase

open Erdos361 Erdos361.Shared

/-! ## The checker -/

/-- A band line `(c + y s)/d` of the cutoff `s`. -/
structure Line where
  /-- The constant term. -/
  c : ℤ
  /-- The coefficient of the cutoff. -/
  y : ℤ
  /-- The denominator. -/
  d : ℕ

/-- The value of a line at the height `H / D`, as a numerator and a denominator. -/
def Line.at (l : Line) (H D : ℕ) : ℤ × ℤ := (l.c * D + l.y * H, (l.d : ℤ) * D)

/-- The scale at the height `H / D` of the side through `(X₀ / Q₀, Y₀ / Q₀)` and
`(X₁ / Q₁, Y₁ / Q₁)`, as a numerator and a denominator. -/
def sideAt (Q₀ X₀ Y₀ Q₁ X₁ Y₁ H D : ℤ) : ℤ × ℤ :=
  (X₀ * Q₁ * (D * (Y₁ * Q₀ - Y₀ * Q₁)) + (H * Q₀ - Y₀ * D) * Q₁ * (X₁ * Q₀ - X₀ * Q₁),
    Q₀ * Q₁ * (D * (Y₁ * Q₀ - Y₀ * Q₁)))

/-- `x.1 / x.2 ≤ y.1 / y.2`, for positive denominators. -/
def qle (x y : ℤ × ℤ) : Bool := decide (x.1 * y.2 ≤ y.1 * x.2)

/-- The left side of a trapezoid at the height `H / D`. -/
def Piece.leftAt (pc : Piece) (H D : ℕ) : ℤ × ℤ :=
  sideAt pc.Q₀ pc.L₀ pc.Y₀ pc.Q₁ pc.L₁ pc.Y₁ H D

/-- The right side of a trapezoid at the height `H / D`. -/
def Piece.rightAt (pc : Piece) (H D : ℕ) : ℤ × ℤ :=
  sideAt pc.Q₀ pc.R₀ pc.Y₀ pc.Q₁ pc.R₁ pc.Y₁ H D

/-- A trapezoid spans the heights from `H / D` to `H' / D'`. -/
def Piece.spans (pc : Piece) (H D H' D' : ℕ) : Bool :=
  Nat.ble (pc.Y₀ * D) (H * pc.Q₀) && Nat.ble (H' * pc.Q₁) (pc.Y₁ * D')

/-- The chain after the trapezoid `p` at the height `H / D`: each right side is at least the
next left side, and the last right side is at least `hi`. -/
def chainRest (hi : Line) (H D : ℕ) : Piece → List Piece → Bool
  | p, [] => qle (hi.at H D) (p.rightAt H D)
  | p, q :: qs => qle (q.leftAt H D) (p.rightAt H D) && chainRest hi H D q qs

/-- A chain at the height `H / D`: the first left side is at most `lo`. -/
def chainOK (lo hi : Line) (H D : ℕ) : List Piece → Bool
  | [] => false
  | p :: ps => qle (p.leftAt H D) (lo.at H D) && chainRest hi H D p ps

/-- The trapezoid `r.2` of the cell `r.1` of a band. -/
def bandPiece (band : List (Cell × List Piece)) (r : ℕ × ℕ) : Option Piece :=
  band[r.1]?.bind fun cp => cp.2[r.2]?

/-- A slab from `H / D` to `H' / D'` and its chain of trapezoids. -/
def slabOK (band : List (Cell × List Piece)) (lo hi : Line) (H D H' D' : ℕ)
    (refs : List (ℕ × ℕ)) : Bool :=
  match refs.mapM (bandPiece band) with
  | some ps => ps.all (·.spans H D H' D') && chainOK lo hi H D ps && chainOK lo hi H' D' ps
  | none => false

/-- The slabs between consecutive heights. -/
def slabsOK (band : List (Cell × List Piece)) (lo hi : Line) :
    List (ℕ × ℕ) → List (List (ℕ × ℕ)) → Bool
  | (H, D) :: (H', D') :: hs, refs :: rs => Nat.ble 1 D && Nat.ble 1 D' &&
      slabOK band lo hi H D H' D' refs && slabsOK band lo hi ((H', D') :: hs) rs
  | [_], [] => true
  | _, _ => false

/-- The last height of a list. -/
def lastHeight : ℕ × ℕ → List (ℕ × ℕ) → ℕ × ℕ
  | h, [] => h
  | _, h :: hs => lastHeight h hs

/-- The cover of a band from the height `s₀` to `s₁`. -/
def coverOK (band : List (Cell × List Piece)) (lo hi : Line) (s₀ s₁ : ℕ × ℕ)
    (hs : List (ℕ × ℕ)) (rs : List (List (ℕ × ℕ))) : Bool :=
  Nat.ble 1 lo.d && Nat.ble 1 hi.d && !hs.isEmpty && decide (lastHeight s₀ hs = s₁) &&
    slabsOK band lo hi (s₀ :: hs) rs

/-! ## Soundness -/

/-- The value of a line. -/
noncomputable def Line.val (l : Line) (s : ℝ) : ℝ := (l.c + l.y * s) / l.d

/-- The scale at the cutoff `s` of the side of a trapezoid through `(x₀ / Q₀, Y₀ / Q₀)` and
`(x₁ / Q₁, Y₁ / Q₁)`. -/
noncomputable def Piece.side (pc : Piece) (x₀ x₁ : ℕ) (s : ℝ) : ℝ :=
  (x₀ : ℝ) / pc.Q₀ + (s - (pc.Y₀ : ℝ) / pc.Q₀) / ((pc.Y₁ : ℝ) / pc.Q₁ - (pc.Y₀ : ℝ) / pc.Q₀) *
    ((x₁ : ℝ) / pc.Q₁ - (x₀ : ℝ) / pc.Q₀)

/-- The left side of a trapezoid. -/
noncomputable def Piece.left (pc : Piece) : ℝ → ℝ := pc.side pc.L₀ pc.L₁

/-- The right side of a trapezoid. -/
noncomputable def Piece.right (pc : Piece) : ℝ → ℝ := pc.side pc.R₀ pc.R₁

/-- A trapezoid with ordered heights. -/
def Piece.Valid (pc : Piece) : Prop := 0 < pc.Q₀ ∧ 0 < pc.Q₁ ∧ pc.Y₀ * pc.Q₁ < pc.Y₁ * pc.Q₀

/-- A checked trapezoid is valid. -/
theorem Cell.valid_of_pieceOK {c : Cell} {pc : Piece} (h : c.pieceOK pc = true) : pc.Valid := by
  simp only [Cell.pieceOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

/-- The bottom height of a valid trapezoid is below its top height. -/
theorem Piece.Valid.y_lt {pc : Piece} (h : pc.Valid) :
    (pc.Y₀ : ℝ) / pc.Q₀ < (pc.Y₁ : ℝ) / pc.Q₁ := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  rw [div_lt_div_iff₀ (by exact_mod_cast h₀) (by exact_mod_cast h₁)]
  exact_mod_cast h₂

/-- A comparison of numerators over positive denominators. -/
theorem qle_real {x y : ℤ × ℤ} (hx : 0 < x.2) (hy : 0 < y.2) (h : qle x y = true) :
    (x.1 : ℝ) / x.2 ≤ (y.1 : ℝ) / y.2 := by
  simp only [qle, decide_eq_true_eq] at h
  rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast h

/-- The value of a line at a height. -/
theorem Line.at_eq (l : Line) (hd : 0 < l.d) {H D : ℕ} (hD : 0 < D) :
    0 < (l.at H D).2 ∧ ((l.at H D).1 : ℝ) / (l.at H D).2 = l.val ((H : ℝ) / D) := by
  refine ⟨by simp only [Line.at]; positivity, ?_⟩
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have hd' : (l.d : ℝ) ≠ 0 := by positivity
  simp only [Line.at, Line.val]
  push_cast
  field_simp

/-- The value of a side at a height. -/
theorem Piece.sideAt_eq {pc : Piece} (hv : pc.Valid) (x₀ x₁ : ℕ) {H D : ℕ} (hD : 0 < D) :
    0 < (sideAt pc.Q₀ x₀ pc.Y₀ pc.Q₁ x₁ pc.Y₁ H D).2 ∧
      ((sideAt pc.Q₀ x₀ pc.Y₀ pc.Q₁ x₁ pc.Y₁ H D).1 : ℝ) /
        (sideAt pc.Q₀ x₀ pc.Y₀ pc.Q₁ x₁ pc.Y₁ H D).2 = pc.side x₀ x₁ ((H : ℝ) / D) := by
  obtain ⟨h₀, h₁, h₂⟩ := hv
  have hY : (0 : ℤ) < pc.Y₁ * pc.Q₀ - pc.Y₀ * pc.Q₁ := by
    have : ((pc.Y₀ * pc.Q₁ : ℕ) : ℤ) < ((pc.Y₁ * pc.Q₀ : ℕ) : ℤ) := by exact_mod_cast h₂
    push_cast at this
    linarith
  refine ⟨by simp only [sideAt]; positivity, ?_⟩
  have hYr : (0 : ℝ) < pc.Y₁ * pc.Q₀ - pc.Y₀ * pc.Q₁ := by exact_mod_cast hY
  have hQ₀ : (0 : ℝ) < pc.Q₀ := by exact_mod_cast h₀
  have hQ₁ : (0 : ℝ) < pc.Q₁ := by exact_mod_cast h₁
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hdiff : (pc.Y₁ : ℝ) / pc.Q₁ - (pc.Y₀ : ℝ) / pc.Q₀ =
      (pc.Y₁ * pc.Q₀ - pc.Y₀ * pc.Q₁) / (pc.Q₀ * pc.Q₁) := by
    field_simp
  simp only [sideAt, Piece.side, hdiff]
  push_cast
  generalize (pc.Y₁ : ℝ) * pc.Q₀ - pc.Y₀ * pc.Q₁ = d at hYr ⊢
  field_simp

/-- An affine function of the cutoff. -/
def IsAffine (f : ℝ → ℝ) : Prop := ∀ s t μ : ℝ, f ((1 - μ) * s + μ * t) = (1 - μ) * f s + μ * f t

/-- Lines are affine. -/
theorem Line.isAffine (l : Line) : IsAffine l.val := by
  intro s t μ
  simp only [Line.val]
  ring

/-- Sides are affine. -/
theorem Piece.side_isAffine (pc : Piece) (x₀ x₁ : ℕ) : IsAffine (pc.side x₀ x₁) := by
  intro s t μ
  simp only [Piece.side]
  ring

/-- A comparison of affine functions at both ends of an interval holds across it. -/
theorem le_of_ends {f g : ℝ → ℝ} (hf : IsAffine f) (hg : IsAffine g) {h h' s : ℝ}
    (h₀ : f h ≤ g h) (h₁ : f h' ≤ g h') (hs₀ : h ≤ s) (hs₁ : s ≤ h') : f s ≤ g s := by
  rcases hs₀.lt_or_eq with hlt | rfl
  · set μ := (s - h) / (h' - h)
    have hh : 0 < h' - h := by linarith
    have hμ₀ : 0 ≤ μ := div_nonneg (by linarith) hh.le
    have hμ₁ : μ ≤ 1 := (div_le_one hh).mpr (by linarith)
    have hsμ : s = (1 - μ) * h + μ * h' := by
      simp only [μ]
      field_simp
      ring
    rw [hsμ, hf, hg]
    nlinarith
  · exact h₀

/-- The trapezoids of a chain lie in the band. -/
theorem mapM_mem {band : List (Cell × List Piece)} :
    ∀ {refs : List (ℕ × ℕ)} {ps : List Piece}, refs.mapM (bandPiece band) = some ps →
      ∀ p ∈ ps, ∃ cp ∈ band, p ∈ cp.2
  | [], ps, h, p, hp => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hp
  | r :: rs, ps, h, p, hp => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨q, hq, qs, hqs, rfl⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [bandPiece, Option.bind_eq_some_iff] at hq
      obtain ⟨cp, hcp, hq⟩ := hq
      exact ⟨cp, List.mem_of_getElem? hcp, List.mem_of_getElem? hq⟩
    · exact mapM_mem hqs p hp

section Chain

variable {lo hi : Line} {H D H' D' : ℕ} {a s : ℝ}

/-- A comparison of a left side with a right side checked at both ends of a slab. -/
theorem qle_sides {p q : Piece} (hp : p.Valid) (hq : q.Valid) (hD : 0 < D) (hD' : 0 < D')
    (h₀ : qle (q.leftAt H D) (p.rightAt H D) = true)
    (h₁ : qle (q.leftAt H' D') (p.rightAt H' D') = true) (hs₀ : (H : ℝ) / D ≤ s)
    (hs₁ : s ≤ (H' : ℝ) / D') : q.left s ≤ p.right s := by
  have e₀ := Piece.sideAt_eq hq q.L₀ q.L₁ (H := H) hD
  have e₁ := Piece.sideAt_eq hp p.R₀ p.R₁ (H := H) hD
  have e₂ := Piece.sideAt_eq hq q.L₀ q.L₁ (H := H') hD'
  have e₃ := Piece.sideAt_eq hp p.R₀ p.R₁ (H := H') hD'
  have g₀ := qle_real e₀.1 e₁.1 h₀
  have g₁ := qle_real e₂.1 e₃.1 h₁
  rw [e₀.2, e₁.2] at g₀
  rw [e₂.2, e₃.2] at g₁
  exact le_of_ends (Piece.side_isAffine _ _ _) (Piece.side_isAffine _ _ _) g₀ g₁ hs₀ hs₁

/-- The chain after `p` holds a trapezoid whose sides enclose `a`. -/
theorem chainRest_mem (hhi : 0 < hi.d) (hD : 0 < D) (hD' : 0 < D') (hs₀ : (H : ℝ) / D ≤ s)
    (hs₁ : s ≤ (H' : ℝ) / D') (ha : a ≤ hi.val s) :
    ∀ {p : Piece} {ps : List Piece}, p.Valid → (∀ q ∈ ps, q.Valid) →
      chainRest hi H D p ps = true → chainRest hi H' D' p ps = true → p.left s ≤ a →
      ∃ q ∈ p :: ps, q.left s ≤ a ∧ a ≤ q.right s
  | p, [], hp, _, h₀, h₁, hl => by
    simp only [chainRest] at h₀ h₁
    have e₀ := hi.at_eq hhi (H := H) hD
    have e₁ := Piece.sideAt_eq hp p.R₀ p.R₁ (H := H) hD
    have e₂ := hi.at_eq hhi (H := H') hD'
    have e₃ := Piece.sideAt_eq hp p.R₀ p.R₁ (H := H') hD'
    have g₀ := qle_real e₀.1 e₁.1 h₀
    have g₁ := qle_real e₂.1 e₃.1 h₁
    rw [e₀.2, e₁.2] at g₀
    rw [e₂.2, e₃.2] at g₁
    have := le_of_ends hi.isAffine (Piece.side_isAffine _ _ _) g₀ g₁ hs₀ hs₁
    exact ⟨p, List.mem_cons_self, hl, ha.trans this⟩
  | p, q :: qs, hp, hqs, h₀, h₁, hl => by
    simp only [chainRest, Bool.and_eq_true] at h₀ h₁
    rcases le_or_gt a (p.right s) with hr | hr
    · exact ⟨p, List.mem_cons_self, hl, hr⟩
    · have hq := hqs q List.mem_cons_self
      have := qle_sides hp hq hD hD' h₀.1 h₁.1 hs₀ hs₁
      obtain ⟨r, hr', hr''⟩ := chainRest_mem hhi hD hD' hs₀ hs₁ ha hq
        (fun t ht => hqs t (List.mem_cons_of_mem _ ht)) h₀.2 h₁.2 (by linarith)
      exact ⟨r, List.mem_cons_of_mem _ hr', hr''⟩

/-- A trapezoid spanning the slab whose sides enclose `a` holds the point. -/
theorem Piece.mem_of_sides {pc : Piece} (hv : pc.Valid) (hD : 0 < D) (hD' : 0 < D')
    (hsp : pc.spans H D H' D' = true) (hs₀ : (H : ℝ) / D ≤ s) (hs₁ : s ≤ (H' : ℝ) / D')
    (hl : pc.left s ≤ a) (hr : a ≤ pc.right s) : pc.Mem a s := by
  simp only [Piece.spans, Bool.and_eq_true, Nat.ble_eq] at hsp
  have hlt := hv.y_lt
  obtain ⟨hQ₀, hQ₁, -⟩ := hv
  have hy₀ : (pc.Y₀ : ℝ) / pc.Q₀ ≤ s := by
    refine le_trans ?_ hs₀
    rw [div_le_div_iff₀ (by exact_mod_cast hQ₀) (by exact_mod_cast hD)]
    exact_mod_cast hsp.1
  have hy₁ : s ≤ (pc.Y₁ : ℝ) / pc.Q₁ := by
    refine hs₁.trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast hD') (by exact_mod_cast hQ₁)]
    exact_mod_cast hsp.2
  set ν := (s - (pc.Y₀ : ℝ) / pc.Q₀) / ((pc.Y₁ : ℝ) / pc.Q₁ - (pc.Y₀ : ℝ) / pc.Q₀)
  have hd : 0 < (pc.Y₁ : ℝ) / pc.Q₁ - (pc.Y₀ : ℝ) / pc.Q₀ := by linarith
  refine ⟨ν, div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith), ?_, ?_, ?_⟩
  · have hν : ν * ((pc.Y₁ : ℝ) / pc.Q₁ - (pc.Y₀ : ℝ) / pc.Q₀) = s - (pc.Y₀ : ℝ) / pc.Q₀ :=
      div_mul_cancel₀ _ hd.ne'
    linear_combination -hν
  · simp only [Piece.left, Piece.side] at hl
    linarith
  · simp only [Piece.right, Piece.side] at hr
    linarith

/-- **The slab cover.** A point of a checked slab lies in a trapezoid of its chain. -/
theorem slabOK_mem {band : List (Cell × List Piece)}
    (hband : ∀ cp ∈ band, ∀ pc ∈ cp.2, pc.Valid) (hlo : 0 < lo.d) (hhi : 0 < hi.d)
    {refs : List (ℕ × ℕ)} (h : slabOK band lo hi H D H' D' refs = true) (hD : 0 < D)
    (hD' : 0 < D') (hs₀ : (H : ℝ) / D ≤ s) (hs₁ : s ≤ (H' : ℝ) / D') (ha₀ : lo.val s ≤ a)
    (ha₁ : a ≤ hi.val s) : ∃ cp ∈ band, ∃ pc ∈ cp.2, pc.Mem a s := by
  unfold slabOK at h
  rcases hm : refs.mapM (bandPiece band) with _ | ps
  · simp [hm] at h
  simp only [hm, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hsp, h₀⟩, h₁⟩ := h
  have hmem := mapM_mem hm
  have hv : ∀ p ∈ ps, p.Valid := fun p hp => by
    obtain ⟨cp, hcp, hp'⟩ := hmem p hp
    exact hband cp hcp p hp'
  rcases ps with _ | ⟨p, ps⟩
  · simp [chainOK] at h₀
  simp only [chainOK, Bool.and_eq_true] at h₀ h₁
  have hp := hv p List.mem_cons_self
  have e₀ := Piece.sideAt_eq hp p.L₀ p.L₁ (H := H) hD
  have e₁ := lo.at_eq hlo (H := H) hD
  have e₂ := Piece.sideAt_eq hp p.L₀ p.L₁ (H := H') hD'
  have e₃ := lo.at_eq hlo (H := H') hD'
  have g₀ := qle_real e₀.1 e₁.1 h₀.1
  have g₁ := qle_real e₂.1 e₃.1 h₁.1
  rw [e₀.2, e₁.2] at g₀
  rw [e₂.2, e₃.2] at g₁
  have hl := le_of_ends (Piece.side_isAffine _ _ _) lo.isAffine g₀ g₁ hs₀ hs₁
  obtain ⟨q, hq, hql, hqr⟩ := chainRest_mem hhi hD hD' hs₀ hs₁ ha₁ hp
    (fun t ht => hv t (List.mem_cons_of_mem _ ht)) h₀.2 h₁.2 (hl.trans ha₀)
  obtain ⟨cp, hcp, hq'⟩ := hmem q hq
  exact ⟨cp, hcp, q, hq', Piece.mem_of_sides (hv q hq) hD hD' (hsp q hq) hs₀ hs₁ hql hqr⟩

end Chain

/-- The slabs of a checked list cover its heights. -/
theorem slabsOK_mem {band : List (Cell × List Piece)} {lo hi : Line}
    (hband : ∀ cp ∈ band, ∀ pc ∈ cp.2, pc.Valid) (hlo : 0 < lo.d) (hhi : 0 < hi.d) {a s : ℝ} :
    ∀ {h : ℕ × ℕ} {hs : List (ℕ × ℕ)} {rs : List (List (ℕ × ℕ))},
      slabsOK band lo hi (h :: hs) rs = true → (h.1 : ℝ) / h.2 ≤ s →
      (hs = [] → (h.1 : ℝ) / h.2 < s) →
      s ≤ ((lastHeight h hs).1 : ℝ) / (lastHeight h hs).2 → lo.val s ≤ a → a ≤ hi.val s →
      ∃ cp ∈ band, ∃ pc ∈ cp.2, pc.Mem a s
  | (H, D), [], _, _, _, hlt, hs₁, _, _ => by
    simp only [lastHeight] at hs₁
    have := hlt rfl
    linarith
  | (H, D), (H', D') :: hs, [], h, _, _, _, _, _ => by simp [slabsOK] at h
  | (H, D), (H', D') :: hs, refs :: rs, h, hs₀, _, hs₁, ha₀, ha₁ => by
    simp only [slabsOK, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨hD, hD'⟩, hslab⟩, hrest⟩ := h
    rcases le_or_gt s ((H' : ℝ) / D') with hs | hs
    · exact slabOK_mem hband hlo hhi hslab hD hD' hs₀ hs ha₀ ha₁
    · exact slabsOK_mem hband hlo hhi hrest hs.le (fun _ => hs) hs₁ ha₀ ha₁

/-- **The band cover.** Every point of a checked band between the heights `s₀` and `s₁`
lies in a trapezoid of the band. -/
theorem coverOK_mem {band : List (Cell × List Piece)} {lo hi : Line} {s₀ s₁ : ℕ × ℕ}
    {hs : List (ℕ × ℕ)} {rs : List (List (ℕ × ℕ))} (h : coverOK band lo hi s₀ s₁ hs rs = true)
    (hband : ∀ cp ∈ band, ∀ pc ∈ cp.2, pc.Valid) {a s : ℝ} (hs₀ : (s₀.1 : ℝ) / s₀.2 ≤ s)
    (hs₁ : s ≤ (s₁.1 : ℝ) / s₁.2) (ha₀ : lo.val s ≤ a) (ha₁ : a ≤ hi.val s) :
    ∃ cp ∈ band, ∃ pc ∈ cp.2, pc.Mem a s := by
  simp only [coverOK, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hne⟩, hlast⟩, hslabs⟩ := h
  exact slabsOK_mem hband hlo hhi hslabs hs₀ (fun h => absurd h hne) (hlast ▸ hs₁) ha₀ ha₁

/-- **The band bound.** On a band whose cells and trapezoids pass and whose cover passes, at
every point between the heights `s₀ ≤ s₁ ≤ 1`, along targets divisible by `420` with least
scale `a` and the pair cap at `a`, the prefix mass at `s` is at most `(5s - 1)/11`. -/
theorem band_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in (U : Filter ℕ), 420 ∣ n)
    (hcap : WindowPairCap P a) {band : List (Cell × List Piece)}
    (hband : band.all (fun cp => cp.1.headOK && cp.2.all cp.1.pieceOK) = true) {lo hi : Line}
    {s₀ s₁ : ℕ × ℕ} {hs : List (ℕ × ℕ)} {rs : List (List (ℕ × ℕ))}
    (hcov : coverOK band lo hi s₀ s₁ hs rs = true) (hs₀ : (s₀.1 : ℝ) / s₀.2 ≤ s)
    (hs₁ : s ≤ (s₁.1 : ℝ) / s₁.2) (h1 : s ≤ 1) (ha₀ : lo.val s ≤ a) (ha₁ : a ≤ hi.val s) :
    P s ≤ (5 * s - 1) / 11 := by
  simp only [List.all_eq_true, Bool.and_eq_true] at hband
  obtain ⟨cp, hcp, pc, hpc, hmem⟩ := coverOK_mem hcov
    (fun cp hcp pc hpc => Cell.valid_of_pieceOK ((hband cp hcp).2 pc hpc)) hs₀ hs₁ ha₀ ha₁
  exact Cell.sound hP h420 h1 hcap (hband cp hcp).1 ((hband cp hcp).2 pc hpc) hmem

end Erdos361.Certificates.Row24Phase
