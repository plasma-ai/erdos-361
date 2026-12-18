module

public import Erdos361.Certificates.T7Donors.Sound
public import Erdos361.Certificates.T7Z2.Checker
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Soundness of the case-B checker for the bottom donor at 23/60

`Piece.sound`: on a band that passes, a point `(a, p, w)` of case B with a Lev type `(d, κ)`
and residue `ρ` has `d ∣ 420` and a unit `u` with `u ρ ≡ gcd(ρ, d)` modulo `d`. If moreover every
arity `h ≥ 2κ` with `d ∣ h gcd(ρ, d)` has its block off the target (`1 ≤ A_h` or `Z_h ≤ 1`), and
the window masses `X` satisfy the facts of the rows (`Facts`: the unsaturated triples, the pair
caps and the shadow lemma class by class, `ClassFacts`), then `p + X_0 + X_1 + X_2 ≤ 1/12`.

The point lies under one threshold, since `Z_h` grows with `h`; the tree of that threshold leads
it to a leaf, which is not empty; and the rows of the leaf, each sound by its facts and the
Farkas certificates of its inequalities, combine to the bound. -/

@[expose] public section

namespace Erdos361.Certificates.T7Z2

open T7Donors (Lin residual isZero positive)

variable {a p w : ℝ}

/-! ## Values of forms -/

/-- The value of a sum of forms. -/
theorem Lin.real_add (f g : Lin) (a p w : ℝ) :
    (Lin.add f g).real a p w = f.real a p w + g.real a p w := by
  simp only [Lin.add, T7Donors.Lin.real, SQ.val_add]
  push_cast
  ring

/-- The value of a difference of forms. -/
theorem Lin.real_sub (f g : Lin) (a p w : ℝ) :
    (Lin.sub f g).real a p w = f.real a p w - g.real a p w := by
  simp only [Lin.sub, T7Donors.Lin.real, SQ.val_sub]
  push_cast
  ring

/-- The value of a multiple of a form. -/
theorem Lin.real_smul (q : NQ) (f : Lin) (a p w : ℝ) :
    (Lin.smul q f).real a p w = (q.val : ℝ) * f.real a p w := by
  simp only [Lin.smul, T7Donors.Lin.real, SQ.val_mul, SQ.val_ofNQ]
  push_cast
  ring

/-- The value of a form divided by a natural number. -/
theorem Lin.real_divNat (f : Lin) (k : ℕ) (a p w : ℝ) :
    (Lin.divNat f k).real a p w = f.real a p w / k := by
  simp only [Lin.divNat, T7Donors.Lin.real, SQ.val_divNat]
  push_cast
  ring

/-- A nonnegative constant has a nonnegative value. -/
theorem Lin.nonnegConst_real {r : Lin} (h : Lin.nonnegConst r = true) (a p w : ℝ) :
    0 ≤ r.real a p w := by
  obtain ⟨c₀, ca, cp, cw⟩ := r
  simp only [Lin.nonnegConst, isZero, Bool.and_eq_true, SQ.le_iff, SQ.val_ofNat,
    Nat.cast_zero] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆⟩, h₇⟩ := h
  have hca : (ca.val : ℝ) = 0 := by exact_mod_cast le_antisymm h₁ h₂
  have hcp : (cp.val : ℝ) = 0 := by exact_mod_cast le_antisymm h₃ h₄
  have hcw : (cw.val : ℝ) = 0 := by exact_mod_cast le_antisymm h₅ h₆
  have hc₀ : (0 : ℝ) ≤ c₀.val := by exact_mod_cast h₇
  simp only [T7Donors.Lin.real, hca, hcp, hcw]
  linarith

/-- A certificate that passes gives a nonnegative target. -/
theorem nonneg_real {cs : List Lin} {lam : List (ℕ × NQ)} {f : Lin}
    (h : nonneg cs lam f = true) (hcs : ∀ g ∈ cs, 0 ≤ g.real a p w) : 0 ≤ f.real a p w :=
  (Lin.nonnegConst_real h a p w).trans (T7Donors.residual_le hcs f lam)

/-- A certificate of `f - g ≥ 0` that passes gives `g ≤ f`. -/
theorem le_of_nonneg {cs : List Lin} {lam : List (ℕ × NQ)} {f g : Lin}
    (h : nonneg cs lam (Lin.sub f g) = true) (hcs : ∀ g ∈ cs, 0 ≤ g.real a p w) :
    g.real a p w ≤ f.real a p w := by
  have h' := nonneg_real h hcs
  rw [Lin.real_sub] at h'
  linarith

/-- The cutoff of a window. -/
theorem top_real (i : ℕ) : (top i).real a p w = 23 / 60 - i * a := by
  simp only [top, T7Donors.Lin.real, SQ.val_ofNQ, SQ.val_negate, SQ.val_ofNat, NQ.val, NQ.den]
  push_cast
  ring

/-- The bottom of a reflected layer. -/
theorem endB_real (k h : ℕ) : (endB k h).real a p w = (1 - h * (a + w)) / k := by
  rw [endB, Lin.real_divNat]
  simp only [T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat]
  push_cast
  ring

/-- The top of a reflected layer. -/
theorem endT_real (k h : ℕ) : (endT k h).real a p w = (1 - h * a) / k := by
  rw [endT, Lin.real_divNat]
  simp only [T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat]
  push_cast
  ring

/-- The top of a reflected block. -/
theorem endZ_real (d κ k h : ℕ) :
    (endZ d κ k h).real a p w = (1 - (h * a + 2 * κ * w - κ * (κ + 1) * d * p)) / k := by
  rw [endZ, Lin.real_divNat]
  simp only [T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat]
  push_cast
  ring

/-- The bottom of a reflected block. -/
theorem endY_real (d κ k h : ℕ) :
    (endY d κ k h).real a p w = (1 - (h * a + (h - 2 * κ) * w + κ * (κ + 1) * d * p)) / k := by
  rw [endY, Lin.real_divNat]
  simp only [T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat, SQ.val_sub]
  push_cast
  ring

/-- The deficit of a layer. -/
theorem deficit_real (d κ h : ℕ) :
    (deficit d κ h).real a p w =
      (min h κ : ℕ) * w - ((min h κ * (min h κ + 1) / 2 * d : ℕ) : ℝ) * p := by
  simp only [deficit, T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat]
  push_cast
  ring

/-- `A_h - 1`. -/
theorem aSubOne_real (d κ h : ℕ) :
    (aSubOne d κ h).real a p w = h * a + 2 * κ * w - κ * (κ + 1) * d * p - 1 := by
  simp only [aSubOne, T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat]
  push_cast
  ring

/-- `1 - Z_h`. -/
theorem oneSubZ_real (d κ h : ℕ) :
    (oneSubZ d κ h).real a p w = 1 - (h * a + (h - 2 * κ) * w + κ * (κ + 1) * d * p) := by
  simp only [oneSubZ, T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNat, SQ.val_sub]
  push_cast
  ring

/-- The excess of a pair. -/
theorem pairExcess_real (i j : ℕ) :
    (pairExcess i j).real a p w = (23 / 60 - i * a) + (23 / 60 - j * a) - (1 + a) / 2 := by
  simp only [pairExcess, Lin.real_sub, Lin.real_add, top_real]
  simp only [T7Donors.Lin.real, SQ.val_ofNQ, SQ.val_ofNat, NQ.val, NQ.den]
  push_cast
  ring

/-- The budget `1 + a` of a triple. -/
theorem budget_real :
    (⟨SQ.ofNat 1, SQ.ofNat 1, SQ.ofNat 0, SQ.ofNat 0⟩ : Lin).real a p w = 1 + a := by
  simp only [T7Donors.Lin.real, SQ.val_ofNat]
  push_cast
  ring

/-- The bound `a - n p` of a triple with `n` copies of the donor. -/
theorem triBound_real (n : ℕ) :
    (⟨SQ.ofNat 0, SQ.ofNat 1, SQ.negate (SQ.ofNat n), SQ.ofNat 0⟩ : Lin).real a p w =
      a - n * p := by
  simp only [T7Donors.Lin.real, SQ.val_ofNat, SQ.val_negate]
  push_cast
  ring

/-- The bound `a/2 - n p` of a pair with `n` copies of the donor. -/
theorem pairBound_real (n : ℕ) :
    (⟨SQ.ofNat 0, SQ.ofNQ ⟨1, 1⟩, SQ.negate (SQ.ofNat n), SQ.ofNat 0⟩ : Lin).real a p w =
      a / 2 - n * p := by
  simp only [T7Donors.Lin.real, SQ.val_ofNat, SQ.val_negate, SQ.val_ofNQ, NQ.val, NQ.den]
  push_cast
  ring

/-- The objective `1/12 - p`. -/
theorem objective_real :
    (⟨SQ.ofNQ ⟨1, 11⟩, SQ.ofNat 0, SQ.negate (SQ.ofNat 1), SQ.ofNat 0⟩ : Lin).real a p w =
      1 / 12 - p := by
  simp only [T7Donors.Lin.real, SQ.val_ofNat, SQ.val_negate, SQ.val_ofNQ, NQ.val, NQ.den]
  push_cast
  ring

/-! ## The facts of the rows -/

/-- The shadow lemma for the class `c`, labelled relative to `g`, with class mass `Q`: a class
has at most one member per `d` of length, a reflected filled block `(k, h)` with `k c + h g ≡ 0`
forbids it, and a reflected layer holds at most the deficit of the block. -/
structure ClassFacts (d κ g c : ℕ) (a p w : ℝ) (Q : ℝ → ℝ) : Prop where
  /-- One member per `d` of length. -/
  len : ∀ l u : ℝ, l ≤ u → d * (Q u - Q l) ≤ u - l
  /-- The reflected filled block forbids the class. -/
  forb : ∀ k h : ℕ, 1 ≤ k → d ∣ k * c + h * g → 2 * κ ≤ h → ∀ l u : ℝ,
    1 - (h * a + (h - 2 * κ) * w + κ * (κ + 1) * d * p) ≤ k * l →
    k * u ≤ 1 - (h * a + 2 * κ * w - κ * (κ + 1) * d * p) → Q u ≤ Q l
  /-- The reflected layer holds at most the deficit. -/
  charge : ∀ k h : ℕ, 1 ≤ k → d ∣ k * c + h * g → 1 ≤ h → ∀ l u : ℝ,
    1 - h * (a + w) ≤ k * l → k * u ≤ 1 - h * a →
    d * (Q u - Q l) ≤ (min h κ : ℕ) * w - ((min h κ * (min h κ + 1) / 2 * d : ℕ) : ℝ) * p

/-- The facts of the rows for the window masses `X i = Z(23/60 - i a)` of the type
`(d, κ, g)` at `(a, p, w)`: `X 3 = p`, the unsaturated triples within the budget, the pair caps,
and the shadow lemma for the class masses `Q c`, which sum to `X i` on each window. -/
structure Facts (d κ g : ℕ) (a p w : ℝ) (X : ℕ → ℝ) : Prop where
  /-- The bottom window is the donor. -/
  three : X 3 = p
  /-- The unsaturated triples. -/
  tri : ∀ i j k : ℕ, i ≤ 3 → j ≤ 3 → k ≤ 3 → 1 ≤ i + j + k →
    (23 / 60 - i * a) + (23 / 60 - j * a) + (23 / 60 - k * a) ≤ 1 + a → X i + X j + X k ≤ a
  /-- The pair caps. -/
  pair : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 →
    X i + X j ≤ a / 2 + max 0 ((23 / 60 - i * a) + (23 / 60 - j * a) - (1 + a) / 2)
  /-- The shadow lemma. -/
  shadow : ∃ Q : ℕ → ℝ → ℝ, (∀ i ≤ 2, X i = ∑ c ∈ Finset.range d,
      (Q c (23 / 60 - i * a) - Q c (23 / 60 - ((i + 1 : ℕ) : ℝ) * a))) ∧
    ∀ c < d, ClassFacts d κ g c a p w (Q c)

/-! ## Groups and classes -/

/-- A group that passes holds at most its cost. -/
theorem Status.sound {d κ g c : ℕ} {Q : ℝ → ℝ} (hQ : ClassFacts d κ g c a p w Q)
    {cs : List Lin} (hcs : ∀ f ∈ cs, 0 ≤ f.real a p w) {lo hi : Lin} :
    ∀ st : Status, st.ok d κ g c cs lo hi = true →
      d * (Q (hi.real a p w) - Q (lo.real a p w)) ≤ (st.cost d κ lo hi).real a p w
  | .len lam, hst => by
    rw [Status.cost, Lin.real_sub]
    exact hQ.len _ _ (le_of_nonneg hst hcs)
  | .forb k h lamLo lamHi, hst => by
    simp only [Status.ok, admissible, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hst
    obtain ⟨⟨⟨⟨hk, hadm⟩, hh⟩, hlo⟩, hhi⟩ := hst
    have h₁ := le_of_nonneg hlo hcs
    have h₂ := le_of_nonneg hhi hcs
    rw [endY_real] at h₁
    rw [endZ_real] at h₂
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hk'] at h₁
    rw [le_div_iff₀ hk'] at h₂
    have hQ' := hQ.forb k h hk (Nat.dvd_of_mod_eq_zero hadm) hh (lo.real a p w) (hi.real a p w)
      (by linarith) (by linarith)
    rw [Status.cost, T7Donors.Lin.real_zero]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  | .charge k h lamLo lamHi, hst => by
    simp only [Status.ok, admissible, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hst
    obtain ⟨⟨⟨⟨hk, hadm⟩, hh⟩, hlo⟩, hhi⟩ := hst
    have h₁ := le_of_nonneg hlo hcs
    have h₂ := le_of_nonneg hhi hcs
    rw [endB_real] at h₁
    rw [endT_real] at h₂
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hk'] at h₁
    rw [le_div_iff₀ hk'] at h₂
    rw [Status.cost, deficit_real]
    exact hQ.charge k h hk (Nat.dvd_of_mod_eq_zero hadm) hh (lo.real a p w) (hi.real a p w)
      (by linarith) (by linarith)

/-- The groups of a class that pass hold at most their cost. -/
theorem chain_sound {d κ g c : ℕ} {Q : ℝ → ℝ} (hQ : ClassFacts d κ g c a p w Q)
    {cs : List Lin} (hcs : ∀ f ∈ cs, 0 ≤ f.real a p w) {v : Lin} :
    ∀ (lo : Lin) (steps : List (Status × Pt)) (last : Status),
      chainOK d κ g c cs v lo steps last = true →
      d * (Q (v.real a p w) - Q (lo.real a p w)) ≤ (chainCost d κ v lo steps last).real a p w
  | lo, [], last, h => Status.sound hQ hcs last h
  | lo, (st, e) :: rest, last, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    have h₁ := Status.sound hQ hcs st h.1
    have h₂ := chain_sound hQ hcs (e.form d κ) rest last h.2
    rw [chainCost, Lin.real_add]
    linarith

/-- Classes that pass from `c` run up to `d`. -/
theorem classesOK_length {d κ g i : ℕ} {cs : List Lin} :
    ∀ (c : ℕ) (rows : List (List (Status × Pt) × Status)),
      classesOK d κ g i cs c rows = true → c + rows.length = d
  | c, [], h => by
    simp only [classesOK, Nat.beq_eq] at h
    simpa using h
  | c, r :: rest, h => by
    simp only [classesOK, Bool.and_eq_true] at h
    have := classesOK_length (c + 1) rest h.2
    simp only [List.length_cons]
    omega

/-- The classes `c, …, d - 1` that pass hold at most their summed cost. -/
theorem classes_sound {d κ g i : ℕ} {Q : ℕ → ℝ → ℝ} {cs : List Lin}
    (hcs : ∀ f ∈ cs, 0 ≤ f.real a p w) (hQ : ∀ c < d, ClassFacts d κ g c a p w (Q c)) :
    ∀ (c : ℕ) (rows : List (List (Status × Pt) × Status)), classesOK d κ g i cs c rows = true →
      ∑ c' ∈ Finset.Ico c d,
          d * (Q c' ((top i).real a p w) - Q c' ((top (i + 1)).real a p w)) ≤
        (classesCost d κ i rows).real a p w
  | c, [], h => by
    simp only [classesOK, Nat.beq_eq] at h
    subst h
    simp [classesCost, T7Donors.Lin.real_zero]
  | c, r :: rest, h => by
    have hlen := classesOK_length c (r :: rest) h
    simp only [classesOK, Bool.and_eq_true] at h
    have hc : c < d := by
      simp only [List.length_cons] at hlen
      omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hc, classesCost, Lin.real_add]
    have h₁ := chain_sound (hQ c hc) hcs (top (i + 1)) r.1 r.2 h.1
    have h₂ := classes_sound hcs hQ (c + 1) rest h.2
    linarith

/-! ## Rows and leaves -/

/-- A window mass `X i`, `i ≤ 3`, in terms of `X 0`, `X 1`, `X 2` and `X 3 = p`. -/
theorem X_eq {X : ℕ → ℝ} (h3 : X 3 = p) {i : ℕ} (hi : i ≤ 3) :
    X i = (ind i 0 : ℝ) * X 0 + ind i 1 * X 1 + ind i 2 * X 2 + ind i 3 * p := by
  interval_cases i <;> simp [ind, h3]

/-- A row that passes holds. -/
theorem Row.sound {d κ g : ℕ} (hd : 1 ≤ d) {X : ℕ → ℝ} (hX : Facts d κ g a p w X)
    {cs : List Lin} (hcs : ∀ f ∈ cs, 0 ≤ f.real a p w) :
    ∀ r : Row, r.ok d κ g cs = true →
      (r.coef 0 : ℝ) * X 0 + r.coef 1 * X 1 + r.coef 2 * X 2 ≤ (r.bound d κ).real a p w
  | .tri i j k lam, h => by
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hi, hj⟩, hk⟩, hijk⟩, hbud⟩ := h
    have hb := nonneg_real hbud hcs
    rw [Lin.real_sub, budget_real, Lin.real_add, Lin.real_add, top_real, top_real, top_real] at hb
    have ht := hX.tri i j k hi hj hk hijk (by linarith)
    rw [X_eq hX.three hi, X_eq hX.three hj, X_eq hX.three hk] at ht
    simp only [Row.coef, Row.bound]
    rw [triBound_real]
    push_cast
    linarith
  | .pair i j pos lam, h => by
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hi, hj⟩, hbr⟩ := h
    have hp := hX.pair i j hi hj
    rw [X_eq hX.three hi, X_eq hX.three hj] at hp
    have hE := nonneg_real hbr hcs
    simp only [Row.coef, Row.bound]
    rw [Lin.real_add, pairBound_real]
    cases pos
    · simp only [Bool.cond_false, T7Donors.Lin.real_negate, pairExcess_real] at hE
      rw [max_eq_left (by linarith)] at hp
      simp only [Bool.cond_false, T7Donors.Lin.real_zero]
      push_cast
      linarith
    · simp only [Bool.cond_true, pairExcess_real] at hE
      rw [max_eq_right hE] at hp
      simp only [Bool.cond_true, pairExcess_real]
      push_cast
      linarith
  | .shadow i classes, h => by
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hi, hcl⟩ := h
    obtain ⟨Q, hXQ, hQ⟩ := hX.shadow
    have hsum := classes_sound hcs hQ 0 classes hcl
    rw [← Finset.range_eq_Ico, ← Finset.mul_sum, top_real, top_real, ← hXQ i hi] at hsum
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hXi : X i ≤ (classesCost d κ i classes).real a p w / d := by
      rw [le_div_iff₀ hd']
      linarith
    have hXe := X_eq hX.three (by omega : i ≤ 3)
    have h3 : ind i 3 = 0 := by
      interval_cases i <;> rfl
    rw [h3] at hXe
    simp only [Row.coef, Row.bound, Lin.real_divNat]
    push_cast at hXe ⊢
    linarith

/-- The value of a weight that passes `isOne`. -/
theorem isOne_val {q : NQ} (h : isOne q = true) : (q.val : ℝ) = 1 := by
  simp only [isOne, Bool.and_eq_true, NQ.le_iff, NQ.val_ofNat, Nat.cast_one] at h
  exact_mod_cast le_antisymm h.1 h.2

/-- Rows that pass, weighted, bound their weighted window masses by their weighted bounds. -/
theorem lp_sound {d κ g : ℕ} (hd : 1 ≤ d) {X : ℕ → ℝ} (hX : Facts d κ g a p w X)
    {cs : List Lin} (hcs : ∀ f ∈ cs, 0 ≤ f.real a p w) :
    ∀ rows : List (Row × NQ), rows.all (fun r => r.1.ok d κ g cs) = true →
      ((coefSum 0 rows).val : ℝ) * X 0 + (coefSum 1 rows).val * X 1 +
          (coefSum 2 rows).val * X 2 ≤ (boundSum d κ rows).real a p w
  | [], _ => by simp [coefSum, boundSum, NQ.val_ofNat, T7Donors.Lin.real_zero]
  | (r, y) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h₁ := Row.sound hd hX hcs r h.1
    have h₂ := lp_sound hd hX hcs rest h.2
    simp only [coefSum, boundSum, NQ.val_add, NQ.val_mul, NQ.val_ofNat, Lin.real_add,
      Lin.real_smul]
    push_cast
    have hy : (0 : ℝ) ≤ y.val := by exact_mod_cast NQ.val_nonneg y
    nlinarith [mul_le_mul_of_nonneg_left h₁ hy]

/-- A tree that passes bounds `p + X_0 + X_1 + X_2` by `1/12` at every point that satisfies its
constraints and the facts of the rows. -/
theorem Tree.sound {d κ g : ℕ} (hd : 1 ≤ d) {X : ℕ → ℝ} (hX : Facts d κ g a p w X) :
    ∀ (t : Tree) (cs : List Lin), (∀ f ∈ cs, 0 ≤ f.real a p w) → t.ok d κ g cs = true →
      p + X 0 + X 1 + X 2 ≤ 1 / 12
  | .empty lam, cs, hcs, ht => by
    have h := T7Donors.positive_real ht hcs
    rw [T7Donors.Lin.real_zero] at h
    exact absurd h (lt_irrefl 0)
  | .lp rows lam, cs, hcs, ht => by
    simp only [Tree.ok, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨hrows, h0⟩, h1⟩, h2⟩, hfin⟩ := ht
    have hsum := lp_sound hd hX hcs rows hrows
    rw [isOne_val h0, isOne_val h1, isOne_val h2] at hsum
    have hf := nonneg_real hfin hcs
    rw [Lin.real_sub, objective_real] at hf
    linarith
  | .split s l r, cs, hcs, ht => by
    simp only [Tree.ok, Bool.and_eq_true] at ht
    by_cases hs : 0 ≤ s.real a p w
    · refine Tree.sound hd hX l (s :: cs) ?_ ht.1
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hs
      · exact hcs f hf
    · refine Tree.sound hd hX r (T7Donors.Lin.negate s :: cs) ?_ ht.2
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [T7Donors.Lin.real_negate]
        linarith
      · exact hcs f hf

/-! ## Thresholds, types and bands -/

/-- The trees of thresholds from `t` that pass include one for every later threshold up to the
number of arities. -/
theorem treesOK_get {d κ g : ℕ} {bs : List Lin} {hs : List ℕ} :
    ∀ (t : ℕ) (trees : List Tree), treesOK d κ g bs hs t trees = true →
      ∀ t', t ≤ t' → t' ≤ hs.length →
        ∃ tr ∈ trees, tr.ok d κ g (bs ++ thresholds d κ hs t') = true
  | t, [], h, t', h₁, h₂ => by
    simp only [treesOK, Nat.beq_eq] at h
    omega
  | t, tr :: rest, h, t', h₁, h₂ => by
    simp only [treesOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h₁ with rfl | hlt
    · exact ⟨tr, List.mem_cons_self, h.1⟩
    · obtain ⟨tr', hm, hok⟩ := treesOK_get (t + 1) rest h.2 t' hlt h₂
      exact ⟨tr', List.mem_cons_of_mem _ hm, hok⟩

/-- Along a sorted list of arities, where each block starts at or above the target or ends at
or below it and the ends grow with the arity, the first `t` blocks end below the target and the
rest start above it. -/
theorem exists_threshold {A Z : ℕ → ℝ} (hmono : ∀ h h' : ℕ, h ≤ h' → Z h ≤ Z h') :
    ∀ hs : List ℕ, hs.Pairwise (· ≤ ·) → (∀ h ∈ hs, 1 ≤ A h ∨ Z h ≤ 1) →
      ∃ t ≤ hs.length, (∀ h ∈ hs.take t, Z h ≤ 1) ∧ ∀ h ∈ hs.drop t, 1 ≤ A h
  | [], _, _ => ⟨0, le_rfl, by simp, by simp⟩
  | h :: rest, hsort, hsplit => by
    rw [List.pairwise_cons] at hsort
    by_cases hZ : Z h ≤ 1
    · obtain ⟨t, ht, htake, hdrop⟩ := exists_threshold hmono rest hsort.2
        (fun h' hh' => hsplit h' (List.mem_cons_of_mem _ hh'))
      refine ⟨t + 1, by simp [ht], ?_, by simpa using hdrop⟩
      intro h' hh'
      rw [List.take_succ_cons, List.mem_cons] at hh'
      rcases hh' with rfl | hh'
      · exact hZ
      · exact htake h' hh'
    · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
      intro h' hh'
      rw [List.drop_zero] at hh'
      have hZ' : 1 < Z h' := by
        rcases List.mem_cons.mp hh' with rfl | hh'
        · exact lt_of_not_ge hZ
        · exact (lt_of_not_ge hZ).trans_le (hmono h h' (hsort.1 h' hh'))
      exact (hsplit h' hh').resolve_right (not_le.mpr hZ')

/-- The arities are sorted. -/
theorem arities_pairwise (d κ g hmax : ℕ) : (arities d κ g hmax).Pairwise (· ≤ ·) :=
  ((List.pairwise_lt_range' (s := 2 * κ) (n := hmax + 1 - 2 * κ)).imp le_of_lt).filter _

/-- **A type.** A type that passes bounds `p + X_0 + X_1 + X_2` by `1/12` at every point of
case B of the band whose arities have their blocks off the target, given the facts of the
rows. -/
theorem Entry.sound {e : Entry} {lo hi : NQ} {hmax : ℕ} (he : e.ok lo hi hmax = true)
    (hd : 1 ≤ e.d) (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ))
    (hp : -217 / 1000 + 5 * a / 2 ≤ p) (ha : 0 < a) (hp0 : 0 ≤ p)
    (hw₁ : e.d * e.κ * p ≤ w) (hw₂ : w ≤ e.d * (e.κ + 1) * p) (hw₃ : w ≤ 23 / 60 - 4 * a)
    (hthr : ∀ h : ℕ, 2 * e.κ ≤ h → e.d ∣ h * e.g →
      1 ≤ h * a + 2 * e.κ * w - e.κ * (e.κ + 1) * e.d * p ∨
        h * a + (h - 2 * e.κ) * w + e.κ * (e.κ + 1) * e.d * p ≤ 1)
    {X : ℕ → ℝ} (hX : Facts e.d e.κ e.g a p w X) : p + X 0 + X 1 + X 2 ≤ 1 / 12 := by
  set hs := arities e.d e.κ e.g hmax with hhs
  have hw0 : 0 ≤ w := le_trans (by positivity) hw₁
  obtain ⟨t, ht, htake, hdrop⟩ := exists_threshold
    (A := fun h => h * a + 2 * e.κ * w - e.κ * (e.κ + 1) * e.d * p)
    (Z := fun h => h * a + (h - 2 * e.κ) * w + e.κ * (e.κ + 1) * e.d * p)
    (fun h h' hle => by
      have : (h : ℝ) ≤ h' := by exact_mod_cast hle
      nlinarith)
    hs (arities_pairwise _ _ _ _) (fun h hh => by
      simp only [hhs, arities, List.mem_filter, List.mem_range'_1, Nat.beq_eq] at hh
      exact hthr _ hh.1.1 (Nat.dvd_of_mod_eq_zero hh.2))
  obtain ⟨tr, -, htr⟩ := treesOK_get 0 e.trees he t (Nat.zero_le _) ht
  refine Tree.sound hd hX tr _ ?_ htr
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hf
    simp only [NQ.val, NQ.den] at hlo hhi
    push_cast at hlo hhi
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> try rw [Lin.real_sub]
    all_goals
      simp only [capPi, T7Donors.Lin.real, SQ.val_negate, SQ.val_ofNQ,
        SQ.val_ofNat, NQ.val, NQ.den]
      push_cast
      linarith
  · simp only [thresholds, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩
    · rw [oneSubZ_real]
      have := htake h hh
      linarith
    · rw [aSubOne_real]
      have := hdrop h hh
      linarith

/-- The value of the cap at a band end. -/
theorem capPi_eval (x : NQ) :
    ((Cert8A.Aff.eval ⟨capPi.c₀, capPi.ca⟩ x).val : ℝ) = -217 / 1000 + 5 * x.val / 2 := by
  rw [Cert8A.Aff.eval_val]
  simp only [Cert8A.Aff.real, capPi, SQ.val_negate, SQ.val_ofNQ, NQ.val, NQ.den]
  push_cast
  ring

/-- **A band.** On a band that passes, a point of case B with a Lev type `(d, κ)`, `d κ p ≤ w ≤
d (κ + 1) p` and `w ≤ 23/60 - 4a`, and a residue `ρ < d`, has `d ∣ 420` and a unit `u` with
`u ρ ≡ gcd(ρ, d)` modulo `d`; and if the arities have their blocks off the target, the facts of
the rows give `p + X_0 + X_1 + X_2 ≤ 1/12`. -/
theorem Piece.sound {P : Piece} (hP : P.basicOK = true)
    (hent : ∀ e ∈ P.entries, e.ok P.lo P.hi P.hmax = true) (hlo : (P.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (P.hi.val : ℝ)) (hp : -217 / 1000 + 5 * a / 2 < p) {d κ ρ : ℕ} (hd : 1 ≤ d)
    (hκ : 1 ≤ κ) (hρ : ρ < d) (hw₁ : d * κ * p ≤ w) (hw₂ : w ≤ d * (κ + 1) * p)
    (hw₃ : w ≤ 23 / 60 - 4 * a) :
    d ∣ 420 ∧ ∃ u : ℕ, Nat.gcd u d = 1 ∧ u * ρ % d = Nat.gcd ρ d % d ∧
      ((∀ h : ℕ, 2 * κ ≤ h → d ∣ h * Nat.gcd ρ d →
        1 ≤ h * a + 2 * κ * w - κ * (κ + 1) * d * p ∨
          h * a + (h - 2 * κ) * w + κ * (κ + 1) * d * p ≤ 1) →
        ∀ X : ℕ → ℝ, Facts d κ (Nat.gcd ρ d) a p w X → p + X 0 + X 1 + X 2 ≤ 1 / 12) := by
  simp only [Piece.basicOK, endOK, Bool.and_eq_true, NQ.lt_iff, NQ.le_iff, SQ.lt_iff,
    SQ.le_iff] at hP
  obtain ⟨⟨⟨⟨-, -⟩, hπ₀, hM₀⟩, hπ₁, hM₁⟩, htypes⟩ := hP
  -- the cap is positive and bounds the span at both ends, hence between them
  have cast {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
  have castlt {x y : ℚ} (h : x < y) : (x : ℝ) < y := by exact_mod_cast h
  have hπ₀' := castlt hπ₀
  have hπ₁' := castlt hπ₁
  have hM₀' := cast hM₀
  have hM₁' := cast hM₁
  have h2360 : ((⟨23, 59⟩ : NQ).val : ℚ) = 23 / 60 := by
    simp only [NQ.val, NQ.den]
    norm_num
  simp only [SQ.val_ofNat, SQ.val_sub, SQ.val_nsmul, SQ.val_ofNQ, h2360, Nat.cast_zero,
    Rat.cast_zero] at hπ₀' hπ₁' hM₀' hM₁'
  push_cast at hπ₀' hπ₁' hM₀' hM₁'
  rw [capPi_eval] at hπ₀' hπ₁' hM₀' hM₁'
  have hπ : 0 < -217 / 1000 + 5 * a / 2 := by linarith
  have hMa := T7Donors.nonneg_between (u := P.M * (-217 / 1000) - 23 / 60)
    (v := P.M * (5 / 2) + 4) (lo := (P.lo.val : ℝ)) (hi := (P.hi.val : ℝ)) (a := a)
    (by linarith) (by linarith) hlo hhi
  -- every type has `d κ < M`
  have hdk : d * κ < P.M := by
    by_contra! hle
    have hle' : (P.M : ℝ) ≤ d * κ := by exact_mod_cast hle
    have hdk1 : (1 : ℝ) ≤ d * κ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hdM : d < P.M := lt_of_le_of_lt (Nat.le_mul_of_pos_right d hκ) hdk
  have hκM : κ < P.M := lt_of_le_of_lt (Nat.le_mul_of_pos_left κ hd) hdk
  simp only [hasUnit, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Bool.and_eq_true, List.any_eq_true] at htypes
  have htype := htypes d hdM κ hκM
  rcases htype with ((h | h) | h) | ⟨h420, hρs⟩
  · omega
  · omega
  · omega
  obtain ⟨⟨u, -, hu₁, hu₂⟩, e, he, ⟨⟨hed, heκ⟩, heg⟩⟩ := hρs ρ hρ
  refine ⟨Nat.dvd_of_mod_eq_zero h420, u, hu₁, hu₂, fun hthr X hX => ?_⟩
  subst hed heκ
  rw [← heg] at hthr hX
  exact Entry.sound (hent e he) hd hlo hhi hp.le (by linarith) (by linarith) hw₁ hw₂ hw₃ hthr hX

end Erdos361.Certificates.T7Z2
