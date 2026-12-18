module

public import Erdos361.Certificates.T6HighDonor.Checker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Soundness of the receiver box tree

`Seam d h a Δ w` collects the affine donor constraints at the seam, and
`Physical d g a Δ w P Forb` the physical facts the certificate uses: reflections of
filled donor intervals forbid receiver residues on intervals (`Forb v c c'`), these
intervals merge, shrink and translate by the least element, a strip whose other
residues are forbidden has mass at most its counted density, and the doubled gates
bound the five last windows. Under these hypotheses a checked tree bounds the anchor
mass strictly below `B = 3/56`. -/

@[expose] public section

namespace Erdos361.Certificates.T6HighDonor

open T6HighShell

/-- The affine donor constraints at the seam `(d, h)` in the variables `a`, the span
excess `Δ = b - a - d p` and `w = a + d p`. -/
structure Seam (d h : ℕ) (a Δ w : ℝ) : Prop where
  /-- Packing bounds the span below. -/
  nonneg : 0 ≤ Δ
  /-- The donor ends at the cutoff `S - 4 a`. -/
  top : Δ + 4 * a + w ≤ 921 / 3080
  /-- The donor mass exceeds `B - 7 a / 8`. -/
  floor : d * (3 / 56) + (1 - 7 * d / 8) * a < w
  /-- The donor interval of arity `h` ends at or below the target. -/
  right : h * w + ((h : ℝ) - 2) * Δ ≤ 1
  /-- The donor interval of arity `h + d` begins at or above the target. -/
  left : 1 ≤ ((h : ℝ) + d) * a + 2 * Δ
  /-- Packing bounds the span above. -/
  packing : Δ ≤ w - a

/-- The physical facts used by the certificate for the residue `g` of the least element. -/
structure Physical (d g : ℕ) (a Δ w : ℝ) (P : ℝ → ℝ) (Forb : ℕ → ℝ → ℝ → Prop) : Prop where
  /-- A receiver interval whose reflection lies in a filled donor block is forbidden. -/
  reflect : ∀ (i j v : ℕ) (c c' : ℝ), 2 ≤ i → 1 ≤ j → (i * g + j * v) % d = 0 →
    (i : ℝ) * a + 2 * Δ ≤ 1 - j * c' → 1 - j * c ≤ (i : ℝ) * w + ((i : ℝ) - 2) * Δ →
    Forb v c c'
  /-- Strictly overlapping forbidden intervals merge. -/
  union : ∀ (v : ℕ) (c m m' c' : ℝ), m' < m → Forb v c m → Forb v m' c' → Forb v c c'
  /-- A forbidden interval forbids its subintervals. -/
  shrink : ∀ (v : ℕ) (c c' e e' : ℝ), c ≤ e → e' ≤ c' → Forb v c c' → Forb v e e'
  /-- Adding copies of the least element preserves membership. -/
  translate : ∀ (j v : ℕ) (c c' : ℝ), Forb ((v + j * g) % d) (c + j * a) (c' + j * a) →
    Forb v c c'
  /-- A strip with only the listed residues has at most their density. -/
  strip : ∀ (c c' : ℝ) (A : List ℕ), c ≤ c' → (∀ v < d, v ∉ A → Forb v c c') →
    P c' - P c ≤ A.length * (c' - c) / d
  /-- Nothing lies at or below the scale. -/
  zero : ∀ t ≤ a, P t = 0
  /-- The profile is monotone. -/
  mono : Monotone P
  /-- The doubled gate on the first and third windows. -/
  pair : P (921 / 3080) - P (921 / 3080 - a) + (P (921 / 3080 - 2 * a) - P (921 / 3080 - 3 * a)) ≤
    a / 2
  /-- The doubled gate on the second window. -/
  diag : P (921 / 3080 - a) - P (921 / 3080 - 2 * a) ≤ a / 4
  /-- The doubled gate on the second window and the doubled fourth, with Kneser growth. -/
  growth : P (921 / 3080 - a) - P (921 / 3080 - 2 * a) +
    2 * (P (921 / 3080 - 3 * a) - P (921 / 3080 - 4 * a)) ≤ a / 2

private theorem anchor_cast : ((anchor : ℚ) : ℝ) = 921 / 3080 := by norm_num [anchor]

private theorem benchmark_cast : ((benchmark : ℚ) : ℝ) = 3 / 56 := by norm_num [benchmark]

private theorem place_cast (base : ℚ) (coeff : ℤ) (a x : ℚ) :
    ((place base coeff a x : ℚ) : ℝ) = base + coeff * (a : ℝ) + x := by
  simp [place]

/-- A linear function of the scale lies between its values at the ends of the interval. -/
private theorem place_between (base : ℚ) (coeff : ℤ) {l u : ℚ} {a : ℝ} (hl : (l : ℝ) ≤ a)
    (hu : a ≤ u) (x : ℚ) :
    ((min (place base coeff l x) (place base coeff u x) : ℚ) : ℝ) ≤ base + coeff * a + x ∧
      (base : ℝ) + coeff * a + x ≤ ((max (place base coeff l x) (place base coeff u x) : ℚ) : ℝ) := by
  rw [Rat.cast_min, Rat.cast_max, place_cast, place_cast]
  rcases le_total 0 (coeff : ℝ) with hc | hc
  · have h₁ := mul_le_mul_of_nonneg_left hl hc
    have h₂ := mul_le_mul_of_nonneg_left hu hc
    exact ⟨(min_le_left _ _).trans (by linarith only [h₁]), le_max_of_le_right (by linarith only [h₂])⟩
  · have h₁ := mul_le_mul_of_nonpos_left hl hc
    have h₂ := mul_le_mul_of_nonpos_left hu hc
    exact ⟨(min_le_right _ _).trans (by linarith only [h₂]), le_max_of_le_left (by linarith only [h₁])⟩

/-- The box of a node contains the actual variables. -/
theorem bounds_sound {d h : ℕ} (hh : 2 < h) {l u D₀ D₁ : ℚ} {a Δ w : ℝ} (hs : Seam d h a Δ w)
    (hl : (l : ℝ) ≤ a) (hu : a ≤ u) (h₀ : (D₀ : ℝ) ≤ Δ) (h₁ : Δ ≤ D₁) :
    ((bounds d h l u D₀ D₁).K : ℝ) ≤ w ∧ ((bounds d h l u D₀ D₁).lower : ℝ) ≤ Δ ∧
      Δ ≤ (bounds d h l u D₀ D₁).upper := by
  set K := (bounds d h l u D₀ D₁).K with hKdef
  have hK : (K : ℝ) ≤ w := by
    have hf := hs.floor
    simp only [hKdef, bounds]
    split_ifs with hslope
    · have hs' := (Rat.cast_le (K := ℝ)).mpr hslope.le
      push_cast [benchmark] at hs' ⊢
      nlinarith only [hf, mul_le_mul_of_nonneg_left hl hs']
    · have hs' := (Rat.cast_le (K := ℝ)).mpr (le_of_not_gt hslope)
      push_cast [benchmark] at hs' ⊢
      nlinarith only [hf, mul_le_mul_of_nonpos_left hu hs']
  have hh' : (2 : ℝ) < h := by exact_mod_cast hh
  have hlower : (bounds d h l u D₀ D₁).lower = max D₀ (max 0 ((1 - (h + d) * u) / 2)) := rfl
  have hupper : (bounds d h l u D₀ D₁).upper =
      min D₁ (min (anchor - 4 * l - K) ((1 - h * K) / (h - 2))) := rfl
  refine ⟨hK, ?_, ?_⟩
  · rw [hlower, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
    refine max_le h₀ (max_le hs.nonneg ?_)
    push_cast
    have := hs.left
    have hd : (0 : ℝ) ≤ h + d := by positivity
    nlinarith only [this, mul_le_mul_of_nonneg_left hu hd]
  · rw [hupper, Rat.cast_min, Rat.cast_min]
    refine le_min h₁ (le_min ?_ ?_)
    · rw [Rat.cast_sub, Rat.cast_sub, anchor_cast]
      push_cast
      linarith only [hs.top, hl, hK]
    · rw [Rat.cast_div, le_div_iff₀ (by push_cast; linarith only [hh'])]
      push_cast
      have hhw := mul_le_mul_of_nonneg_left hK (by linarith only [hh'] : (0 : ℝ) ≤ h)
      linarith only [hs.right, hhw]

/-- A Lev leaf excludes the seam on its scale interval. -/
theorem lev_sound {d h : ℕ} {l u : ℚ} (hc : infeasible (levRows d h l u) = true) {a Δ w : ℝ}
    (hs : Seam d h a Δ w) (hl : (l : ℝ) ≤ a) (hu : a ≤ u) : False := by
  apply infeasible_sound hc ![Δ, a, w]
  intro r hr
  simp only [levRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hf := hs.floor
  have hr' := hs.right
  have hl' := hs.left
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Bound.Holds, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> push_cast [anchor, benchmark] <;>
    linarith only [hs.nonneg, hs.top, hf, hr', hl', hs.packing, hl, hu]

section Physical

variable {d g : ℕ} {a Δ w : ℝ} {P : ℝ → ℝ} {Forb : ℕ → ℝ → ℝ → Prop}

/-- An admissible reflection forbids its reflected donor interval. -/
private theorem reflection_forb (hp : Physical d g a Δ w P Forb) {b : Box} (hK : (b.K : ℝ) ≤ w)
    (hlo : (b.lower : ℝ) ≤ Δ) (hup : Δ ≤ b.upper) (hu : a ≤ b.u) {v : ℕ} {r : Reflection}
    (hok : r.ok d g v = true) : Forb v (r.lo b) (r.hi b) := by
  simp only [Reflection.ok, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨hi, hj⟩, hmod⟩ := hok
  have hj' : (r.copies : ℝ) ≠ 0 := by exact_mod_cast (by omega : r.copies ≠ 0)
  have hi' : (2 : ℝ) ≤ r.arity := by exact_mod_cast hi
  apply hp.reflect r.arity r.copies v _ _ hi hj hmod
  · simp only [Reflection.hi]
    push_cast
    rw [mul_div_cancel₀ _ hj']
    nlinarith only [mul_le_mul_of_nonneg_left hu (by linarith only [hi'] : (0 : ℝ) ≤ r.arity), hup]
  · simp only [Reflection.lo]
    push_cast
    rw [mul_div_cancel₀ _ hj']
    nlinarith only [mul_le_mul_of_nonneg_left hK (by linarith only [hi'] : (0 : ℝ) ≤ r.arity),
      mul_le_mul_of_nonneg_left hlo (by linarith only [hi'] : (0 : ℝ) ≤ r.arity - 2)]

/-- A checked chain forbids its whole interval. -/
private theorem chain_forb (hp : Physical d g a Δ w P Forb) {b : Box} (hK : (b.K : ℝ) ≤ w)
    (hlo : (b.lower : ℝ) ≤ Δ) (hup : Δ ≤ b.upper) (hu : a ≤ b.u) {v : ℕ} {finish : ℚ} :
    ∀ (rs : List Reflection) (start : ℚ), chainOK d g v b start finish rs = true →
      Forb v start finish := by
  intro rs
  induction rs with
  | nil => intro start hc; simp [chainOK] at hc
  | cons r t ih =>
    intro start hc
    cases t with
    | nil =>
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hok, hs⟩, hf⟩ := hc
      exact hp.shrink v _ _ _ _ (by exact_mod_cast hs) (by exact_mod_cast hf)
        (reflection_forb hp hK hlo hup hu hok)
    | cons s rs =>
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hok, hs⟩, hlt⟩, hrest⟩ := hc
      have hr := reflection_forb hp hK hlo hup hu hok
      have hunion := hp.union v _ _ _ _ (by exact_mod_cast hlt) hr (ih _ hrest)
      exact hp.shrink v _ _ _ _ (by exact_mod_cast hs) le_rfl hunion

/-- Every residue not counted on a checked piece is forbidden there. -/
private theorem piece_forb (hp : Physical d g a Δ w P Forb) {b : Box} (hl : (b.l : ℝ) ≤ a)
    (hu : a ≤ b.u) (hK : (b.K : ℝ) ≤ w) (hlo : (b.lower : ℝ) ≤ Δ) (hup : Δ ≤ b.upper)
    {base : ℚ} {coeff : ℤ} {lo : ℚ} {p : Piece} (hc : pieceOK d g b base coeff lo p = true) :
    ∀ v < d, v ∉ p.allowed →
      Forb v ((base : ℝ) + coeff * a + lo) ((base : ℝ) + coeff * a + p.hi) := by
  intro v hv hnot
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq, Nat.blt_eq] at hc
  obtain ⟨⟨-, hcover⟩, hholes⟩ := hc
  obtain ⟨e, he, rfl⟩ := (hcover v hv).resolve_left hnot
  obtain ⟨-, hchain⟩ := hholes e he
  have hf := chain_forb hp hK hlo hup hu _ _ hchain
  obtain ⟨hmin, -⟩ := place_between base (coeff + e.shift) hl hu lo
  obtain ⟨-, hmax⟩ := place_between base (coeff + e.shift) hl hu p.hi
  apply hp.translate e.shift e.residue
  have hf' := hp.shrink _ _ _ _ _ hmin hmax hf
  push_cast at hf'
  convert hf' using 1 <;> ring

/-- A checked strip bounds the profile increase by its counted mass. -/
private theorem strip_le (hp : Physical d g a Δ w P Forb) {b : Box} (hl : (b.l : ℝ) ≤ a)
    (hu : a ≤ b.u) (hK : (b.K : ℝ) ≤ w) (hlo : (b.lower : ℝ) ≤ Δ) (hup : Δ ≤ b.upper)
    {base : ℚ} {coeff : ℤ} {finish : ℚ} :
    ∀ (ps : List Piece) (lo : ℚ), stripOK d g b base coeff lo finish ps = true →
      P ((base : ℝ) + coeff * a + finish) - P ((base : ℝ) + coeff * a + lo) ≤
        stripMass d lo ps := by
  intro ps
  induction ps with
  | nil =>
    intro lo hc
    simp only [stripOK, decide_eq_true_eq] at hc
    simp [hc, stripMass]
  | cons p ps ih =>
    intro lo hc
    simp only [stripOK, Bool.and_eq_true] at hc
    obtain ⟨hpiece, hrest⟩ := hc
    have hle : lo ≤ p.hi := by
      simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hpiece
      exact hpiece.1.1
    have hle' : (lo : ℝ) ≤ p.hi := by exact_mod_cast hle
    have h₁ := hp.strip _ _ p.allowed (by linarith only [hle'])
      (piece_forb hp hl hu hK hlo hup hpiece)
    have h₂ := ih p.hi hrest
    simp only [stripMass]
    push_cast
    have heq : (base : ℝ) + coeff * a + p.hi - (base + coeff * a + lo) = p.hi - lo := by ring
    rw [heq] at h₁
    linarith only [h₁, h₂]

private theorem nonneg_of_zero (hp : Physical d g a Δ w P Forb) (t : ℝ) : 0 ≤ P t := by
  rw [← hp.zero (min t a) (min_le_right _ _)]
  exact hp.mono (min_le_left _ _)

/-- A checked window bounds its window mass. -/
private theorem window_le (hp : Physical d g a Δ w P Forb) {b : Box} (hl : (b.l : ℝ) ≤ a)
    (hu : a ≤ b.u) (hK : (b.K : ℝ) ≤ w) (hlo : (b.lower : ℝ) ≤ Δ) (hup : Δ ≤ b.upper)
    {i : ℕ} {s : Strip} (hc : windowOK d g b i s = true) :
    P (921 / 3080 - i * a) - P (921 / 3080 - (i + 1) * a) ≤ stripMass d s.start s.pieces := by
  simp only [windowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hstart, hstrip⟩ := hc
  have h := strip_le hp hl hu hK hlo hup _ _ hstrip
  rw [anchor_cast] at h
  push_cast at h
  have htop : P (921 / 3080 - i * a) ≤ P (921 / 3080 + -((i : ℝ) + 1) * a + b.u) :=
    hp.mono (by linarith only [hu])
  have hbot : P (921 / 3080 + -((i : ℝ) + 1) * a + s.start) ≤ P (921 / 3080 - (i + 1) * a) := by
    rcases hstart with h0 | h0
    · rw [h0, Rat.cast_zero]
      exact le_of_eq (congrArg P (by ring))
    · have h0' : (s.start : ℝ) ≤ (i + 2) * b.l - 921 / 3080 := by
        have := (Rat.cast_le (K := ℝ)).mpr h0
        push_cast [anchor] at this
        linarith only [this]
      have hi : (0 : ℝ) ≤ i + 2 := by positivity
      rw [hp.zero _ (by nlinarith only [h0', mul_le_mul_of_nonneg_left hl hi])]
      exact nonneg_of_zero hp _
  linarith only [h, htop, hbot]

/-- A checked certificate bounds the anchor mass below `B`. -/
theorem mode_sound (hp : Physical d g a Δ w P Forb) {b : Box} (hl : (b.l : ℝ) ≤ a)
    (hu : a ≤ b.u) (hK : (b.K : ℝ) ≤ w) (hlo : (b.lower : ℝ) ≤ Δ) (hup : Δ ≤ b.upper)
    {m : Mode} (hc : modeOK d g b m = true) : P (921 / 3080) < 3 / 56 := by
  cases m with
  | direct s =>
    simp only [modeOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hstart, hstrip⟩, hmass⟩ := hc
    have h := strip_le hp hl hu hK hlo hup _ _ hstrip
    have hmass' : ((stripMass d s.start s.pieces : ℚ) : ℝ) < 3 / 56 := by
      rw [← benchmark_cast]; exact_mod_cast hmass
    rw [hstart] at hmass'
    rw [hstart, anchor_cast] at h
    simp only [Rat.cast_zero, Int.cast_zero, zero_mul, zero_add] at h
    rw [hp.zero (b.l : ℝ) hl] at h
    linarith only [h, hmass']
  | windows s₀ s₁ s₂ s₃ s₄ =>
    simp only [modeOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, hsix⟩, hcap⟩ := hc
    have z₀ := window_le hp hl hu hK hlo hup (i := 0) h₀
    have z₁ := window_le hp hl hu hK hlo hup (i := 1) h₁
    have z₂ := window_le hp hl hu hK hlo hup (i := 2) h₂
    have z₃ := window_le hp hl hu hK hlo hup (i := 3) h₃
    have z₄ := window_le hp hl hu hK hlo hup (i := 4) h₄
    push_cast at z₀ z₁ z₂ z₃ z₄
    have hsix' : (921 / 3080 : ℝ) ≤ 6 * b.l := by
      have := (Rat.cast_le (K := ℝ)).mpr hsix
      push_cast [anchor] at this
      exact this
    have hfive : P (921 / 3080 - (4 + 1) * a) = 0 := hp.zero _ (by linarith only [hsix', hl])
    have hcap' := (Rat.cast_lt (K := ℝ)).mpr hcap
    simp only [windowCap, benchmark_cast, Rat.cast_add, Rat.cast_min, Rat.cast_div,
      Rat.cast_ofNat] at hcap'
    set Z₀ := ((stripMass d s₀.start s₀.pieces : ℚ) : ℝ)
    set Z₁ := ((stripMass d s₁.start s₁.pieces : ℚ) : ℝ)
    set Z₂ := ((stripMass d s₂.start s₂.pieces : ℚ) : ℝ)
    set Z₃ := ((stripMass d s₃.start s₃.pieces : ℚ) : ℝ)
    set Z₄ := ((stripMass d s₄.start s₄.pieces : ℚ) : ℝ)
    set U := (b.u : ℝ)
    have hpair := hp.pair
    have hdiag := hp.diag
    have hgrowth := hp.growth
    norm_num at z₀ z₁ z₂ z₃ z₄ hfive
    have e₂ : (921 / 3080 : ℝ) - (2 + 1) * a = 921 / 3080 - 3 * a := by ring
    have e₃ : (921 / 3080 : ℝ) - (3 + 1) * a = 921 / 3080 - 4 * a := by ring
    have e₁ : (921 / 3080 : ℝ) - (1 + 1) * a = 921 / 3080 - 2 * a := by ring
    have h02 : P (921 / 3080) - P (921 / 3080 - a) + (P (921 / 3080 - 2 * a) - P (921 / 3080 - 3 * a)) ≤
        min (U / 2) (Z₀ + Z₂) :=
      le_min (by linarith only [hpair, hu]) (by linarith only [z₀, z₂])
    have hv : P (921 / 3080 - a) - P (921 / 3080 - 2 * a) ≤ min (U / 4) Z₁ :=
      le_min (by linarith only [hdiag, hu]) (by linarith only [z₁])
    have h13 : P (921 / 3080 - a) - P (921 / 3080 - 2 * a) +
        (P (921 / 3080 - 3 * a) - P (921 / 3080 - 4 * a)) ≤
        min (min (U / 4) Z₁ + Z₃) (U / 4 + min (U / 4) Z₁ / 2) :=
      le_min (by linarith only [hv, z₃]) (by linarith only [hv, hgrowth, hu])
    linarith only [h02, h13, z₄, hfive, hcap']

/-- A checked box tree bounds the anchor mass below `B` throughout its boxes. -/
theorem check_sound {h : ℕ} (hh : 2 < h) (hg : g < d) (hp : Physical d g a Δ w P Forb)
    (hs : Seam d h a Δ w) :
    ∀ (t : Node) (l u D₀ D₁ : ℚ), check d h t l u D₀ D₁ = true → (l : ℝ) ≤ a → a ≤ u →
      (D₀ : ℝ) ≤ Δ → Δ ≤ D₁ → P (921 / 3080) < 3 / 56 := by
  intro t
  induction t with
  | lev =>
    intro l u D₀ D₁ hc hl hu _ _
    exact (lev_sound hc hs hl hu).elim
  | empty =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨-, hlo, hup⟩ := bounds_sound hh hs hl hu h₀ h₁
    have hc' : ((bounds d h l u D₀ D₁).upper : ℝ) < (bounds d h l u D₀ D₁).lower := by
      exact_mod_cast hc
    exact (hc'.not_ge (hlo.trans hup)).elim
  | leaf ms =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hK, hlo, hup⟩ := bounds_sound hh hs hl hu h₀ h₁
    exact mode_sound hp hl hu hK hlo hup (hc g hg)
  | splitScale t₁ t₂ ih₁ ih₂ =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨-, hlo, hup⟩ := bounds_sound hh hs hl hu h₀ h₁
    rcases le_total a (((l + u) / 2 : ℚ) : ℝ) with hm | hm
    · exact ih₁ _ _ _ _ hc.1 hl hm hlo hup
    · exact ih₂ _ _ _ _ hc.2 hm hu hlo hup
  | splitSpan t₁ t₂ ih₁ ih₂ =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨-, hlo, hup⟩ := bounds_sound hh hs hl hu h₀ h₁
    rcases le_total Δ ((((bounds d h l u D₀ D₁).lower + (bounds d h l u D₀ D₁).upper) / 2 : ℚ) : ℝ)
      with hm | hm
    · exact ih₁ _ _ _ _ hc.1 hl hu hlo hm
    · exact ih₂ _ _ _ _ hc.2 hl hu hm hup

end Physical

end Erdos361.Certificates.T6HighDonor
