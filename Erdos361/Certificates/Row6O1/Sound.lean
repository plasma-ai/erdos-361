module

public import Erdos361.Certificates.Row6O1.Checker
public import Erdos361.Certificates.Cert8A.Affine
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Soundness of the row 6 O1 checks

`Case.sound`: a passing case bounds `P(37/84)` by `3/28` at every scale `a` of its interval and
every donor mass `p = P(37/84 - 4a)` and span `w` that satisfy its branch constraints, when each
of its rows holds whenever the branch allows it and its gates are nonnegative (`Row.Holds`). The
terms of the case sum to `P(37/84)` and `μ p`. Each row costs at most its cost, a convex
function of `a` that lies below its chord. The Farkas identity makes `3/28` minus the chord and
`μ p` a nonnegative combination of the constraints plus a nonnegative constant. An empty branch
has infeasible constraints. `intervalOK` and `wideCovers` supply a case for every branch at
every scale of their interval (`intervalOK_cases`, `wideCovers_mem`). -/

@[expose] public section

namespace Erdos361.Certificates.Row6O1

open Cert8A (Aff lerp)

/-! ## Real values -/

/-- The real value of a point at the scale `a`. -/
noncomputable def Pt.real (x : Pt) (a : ℝ) : ℝ := (x.c₀ + x.c₁ * a) / 10080

@[simp] theorem Pt.real_add (x y : Pt) (a : ℝ) : (x.add y).real a = x.real a + y.real a := by
  simp only [Pt.real, Pt.add]
  push_cast
  ring

@[simp] theorem Pt.real_sub (x y : Pt) (a : ℝ) : (x.sub y).real a = x.real a - y.real a := by
  simp only [Pt.real, Pt.sub]
  push_cast
  ring

@[simp] theorem Pt.real_nsmul (n : ℕ) (x : Pt) (a : ℝ) :
    (x.nsmul n).real a = n * x.real a := by
  simp only [Pt.real, Pt.nsmul]
  push_cast
  ring

@[simp] theorem pA_real (a : ℝ) : pA.real a = a := by
  simp only [Pt.real, pA]
  push_cast
  ring

@[simp] theorem pOne_real (a : ℝ) : pOne.real a = 1 := by
  simp only [Pt.real, pOne]
  push_cast
  ring

@[simp] theorem pEdge_real (a : ℝ) : pEdge.real a = 37 / 84 - 4 * a := by
  simp only [Pt.real, pEdge]
  push_cast
  ring

@[simp] theorem pWidth_real (a : ℝ) : pWidth.real a = 37 / 84 - 5 * a := by
  simp only [Pt.real, pWidth]
  push_cast
  ring

@[simp] theorem pS_real (a : ℝ) : pS.real a = 37 / 84 := by
  simp only [Pt.real, pS]
  push_cast
  ring

/-- The value of an integer. -/
@[simp] theorem sqInt_val (z : ℤ) : ((sqInt z).val : ℝ) = z := by
  cases z with
  | ofNat n => simp [sqInt, SQ.val_ofNat]
  | negSucc n =>
    simp only [sqInt, SQ.val_negate, SQ.val_ofNat, Int.cast_negSucc]
    push_cast
    ring

/-- A point as an affine function has its real value. -/
@[simp] theorem Pt.aff_real (x : Pt) (a : ℝ) : x.aff.real a = x.real a := by
  simp only [Pt.aff, Cert8A.Aff.real_mk, SQ.val_divNat, Pt.real]
  push_cast
  rw [sqInt_val, sqInt_val]
  ring

@[simp] theorem one_val : (one.val : ℝ) = 1 := by simp [one, SQ.val_ofNat]

@[simp] theorem neg1_val : (neg1.val : ℝ) = -1 := by
  simp [neg1, one, SQ.val_negate, SQ.val_ofNat]

@[simp] theorem sS_val : (sS.val : ℝ) = 37 / 84 := by
  rw [sS, Cert8A.val_frac 37 (by norm_num)]
  norm_num

@[simp] theorem sT_val : (sT.val : ℝ) = 3 / 28 := by
  rw [sT, Cert8A.val_frac 3 (by norm_num)]
  norm_num

@[simp] theorem aA_real (a : ℝ) : aA.real a = a := by simp [aA]

@[simp] theorem aOne_real (a : ℝ) : aOne.real a = 1 := by simp [aOne]

/-- The value `∑ c P(x)` of a list of terms. -/
noncomputable def termsReal (P : ℝ → ℝ) (a : ℝ) (L : List (Pt × SQ)) : ℝ :=
  (L.map fun t => (t.2.val : ℝ) * P (t.1.real a)).sum

/-- `max(0, f₁(a), …)`. -/
noncomputable def partReal (fs : List Aff) (a : ℝ) : ℝ := fs.foldr (fun f m => max (f.real a) m) 0

/-- The real cost: the base plus the maxima. -/
noncomputable def costReal (c : Aff × List (List Aff)) (a : ℝ) : ℝ :=
  c.1.real a + (c.2.map (partReal · a)).sum

/-- The row holds for the profile `P` at the scale `a` with the parameters `(d, k, d k)`. -/
def Row.Holds (P : ℝ → ℝ) (a : ℝ) (prm : ℕ × ℕ × ℕ) (r : Row) : Prop :=
  termsReal P a (r.terms prm.2.1) ≤ costReal (r.cost prm.1 prm.2.2) a

/-- The value of a branch constraint. -/
def Aff3.real (r : Aff3) (a p w : ℝ) : ℝ :=
  r.c₀.val + r.ca.val * a + r.cp.val * p + r.cw.val * w

/-! ## The checker's arithmetic -/

theorem eqv_val {x y : SQ} (h : eqv x y = true) : (x.val : ℝ) = y.val := by
  simp only [eqv, Bool.and_eq_true, SQ.le_iff] at h
  exact_mod_cast le_antisymm h.1 h.2

theorem nonneg_of_le {x : SQ} (h : SQ.le (SQ.ofNat 0) x = true) : (0 : ℝ) ≤ x.val := by
  rw [SQ.le_iff, SQ.val_ofNat] at h
  exact_mod_cast h

theorem sqMax_val (x y : SQ) : ((sqMax x y).val : ℝ) = max (x.val : ℝ) y.val := by
  unfold sqMax
  cases h : SQ.le x y
  · have : ¬ x.val ≤ y.val := fun h' => by simp [(SQ.le_iff x y).mpr h'] at h
    rw [Bool.cond_false, max_eq_left]
    exact_mod_cast (not_le.mp this).le
  · rw [Bool.cond_true, max_eq_right]
    exact_mod_cast (SQ.le_iff x y).mp h

theorem partAt_val (fs : List Aff) (x : NQ) :
    ((partAt fs x).val : ℝ) = partReal fs (x.val : ℝ) := by
  induction fs with
  | nil => simp [partAt, partReal, SQ.val_ofNat]
  | cons f fs ih =>
    simp only [partAt, partReal, List.foldr_cons] at ih ⊢
    rw [sqMax_val, Cert8A.Aff.eval_val, ih]

theorem rowCostAt_val (c : Aff × List (List Aff)) (x : NQ) :
    ((rowCostAt c x).val : ℝ) = costReal c (x.val : ℝ) := by
  obtain ⟨f, fs⟩ := c
  induction fs with
  | nil => simp [rowCostAt, costReal, Cert8A.Aff.eval_val]
  | cons g gs ih =>
    simp only [rowCostAt, costReal, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [SQ.val_add, Rat.cast_add, partAt_val, ih]
    ring

theorem partReal_lerp_le (fs : List Aff) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (x₀ x₁ : ℝ) :
    partReal fs (lerp μ x₀ x₁) ≤ lerp μ (partReal fs x₀) (partReal fs x₁) := by
  induction fs with
  | nil => simp [partReal, lerp]
  | cons f fs ih =>
    simp only [partReal, List.foldr_cons] at ih ⊢
    rw [Cert8A.Aff.real_lerp]
    refine max_le ?_ ?_
    · exact Cert8A.lerp_le hμ₀ hμ₁ (le_max_left _ _) (le_max_left _ _)
    · exact ih.trans (Cert8A.lerp_le hμ₀ hμ₁ (le_max_right _ _) (le_max_right _ _))

theorem costReal_lerp_le (c : Aff × List (List Aff)) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (x₀ x₁ : ℝ) : costReal c (lerp μ x₀ x₁) ≤ lerp μ (costReal c x₀) (costReal c x₁) := by
  obtain ⟨f, fs⟩ := c
  induction fs with
  | nil => simp [costReal, Cert8A.Aff.real_lerp]
  | cons g gs ih =>
    simp only [costReal, List.map_cons, List.sum_cons] at ih ⊢
    have h := partReal_lerp_le g hμ₀ hμ₁ x₀ x₁
    rw [Cert8A.Aff.real_lerp] at ih ⊢
    unfold lerp at ih h ⊢
    linarith

theorem termsReal_cons (P : ℝ → ℝ) (a : ℝ) (t : Pt × SQ) (L : List (Pt × SQ)) :
    termsReal P a (t :: L) = t.2.val * P (t.1.real a) + termsReal P a L := by
  simp [termsReal]

theorem termsReal_append (P : ℝ → ℝ) (a : ℝ) (L L' : List (Pt × SQ)) :
    termsReal P a (L ++ L') = termsReal P a L + termsReal P a L' := by
  simp [termsReal]

theorem termsReal_addTerm (P : ℝ → ℝ) (a : ℝ) (t : Pt × SQ) (L : List (Pt × SQ)) :
    termsReal P a (addTerm t L) = termsReal P a L + t.2.val * P (t.1.real a) := by
  induction L with
  | nil => simp [addTerm, termsReal]
  | cons e rest ih =>
    simp only [addTerm]
    split_ifs with h
    · rw [termsReal_cons, termsReal_cons, SQ.val_add, Rat.cast_add, h]
      ring
    · rw [termsReal_cons, termsReal_cons, ih]
      ring

theorem termsReal_foldr (P : ℝ → ℝ) (a : ℝ) (L : List (Pt × SQ)) :
    termsReal P a (L.foldr addTerm []) = termsReal P a L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [List.foldr_cons, termsReal_addTerm, ih, termsReal_cons]
    ring

/-- Merged terms with coefficient `1` at `s` and `0` elsewhere sum to `P(s)` per entry at `s`. -/
theorem termsReal_of_cancel (P : ℝ → ℝ) (a : ℝ) (m : List (Pt × SQ))
    (h : ∀ e ∈ m, eqv e.2 (if e.1 = pS then one else SQ.ofNat 0) = true) :
    termsReal P a m = (m.filter fun e => e.1 = pS).length * P (37 / 84) := by
  induction m with
  | nil => simp [termsReal]
  | cons e rest ih =>
    have he := eqv_val (h e (by simp))
    rw [termsReal_cons, ih fun e' he' => h e' (by simp [he']), List.filter_cons]
    by_cases hpS : e.1 = pS
    · simp only [hpS, ↓reduceIte, one_val] at he
      simp only [hpS, decide_true, ↓reduceIte, List.length_cons, he, pS_real]
      push_cast
      ring
    · simp only [hpS, ↓reduceIte, SQ.val_ofNat] at he
      simp only [hpS, decide_false, he]
      simp

theorem termsReal_scale (P : ℝ → ℝ) (a : ℝ) (q : NQ) (L : List (Pt × SQ)) :
    termsReal P a (L.map fun t => (t.1, SQ.mul (SQ.ofNQ q) t.2)) =
      q.val * termsReal P a L := by
  induction L with
  | nil => simp [termsReal]
  | cons t L ih =>
    rw [List.map_cons, termsReal_cons, termsReal_cons, ih, SQ.val_mul, SQ.val_ofNQ]
    push_cast
    ring

/-! ## A passing case -/

/-- The terms of a case: `μ p` and the weighted rows. -/
theorem Case.terms_real (c : Case) (P : ℝ → ℝ) (a : ℝ) :
    termsReal P a c.terms = c.mu.val * P (pEdge.real a) +
      (c.rows.map fun r => (r.1.val : ℝ) * termsReal P a (r.2.terms c.kind.prm.2.1)).sum := by
  obtain ⟨kind, lo, hi, p0, rows, mu, lam⟩ := c
  simp only [Case.terms, termsReal_cons]
  congr 1
  induction rows with
  | nil => simp [termsReal]
  | cons r rows ih =>
    rw [List.flatMap_cons, termsReal_append, termsReal_scale, ih, List.map_cons, List.sum_cons]

/-- The total cost of a case at a rational scale. -/
theorem Case.costAt_val (c : Case) (x : NQ) :
    ((c.costAt x).val : ℝ) = (c.rows.map fun r => (r.1.val : ℝ) *
      costReal (r.2.cost c.kind.prm.1 c.kind.prm.2.2) (x.val : ℝ)).sum := by
  obtain ⟨kind, lo, hi, p0, rows, mu, lam⟩ := c
  simp only [Case.costAt]
  induction rows with
  | nil => simp [SQ.val_ofNat]
  | cons r rows ih =>
    rw [List.foldr_cons, SQ.val_add, SQ.val_mul, SQ.val_ofNQ, Rat.cast_add, Rat.cast_mul,
      rowCostAt_val, ih, List.map_cons, List.sum_cons]

theorem comb_real (lam : List NQ) (cons : List Aff3) (a p w : ℝ) :
    (comb lam cons).real a p w =
      ((lam.zip cons).map fun lr => (lr.1.val : ℝ) * lr.2.real a p w).sum := by
  unfold comb
  generalize lam.zip cons = L
  induction L with
  | nil => simp [Aff3.real, SQ.val_ofNat]
  | cons lr L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [List.foldr_cons, Aff3.real, SQ.val_add, SQ.val_mul, SQ.val_ofNQ]
    push_cast
    ring

theorem comb_nonneg (lam : List NQ) (cons : List Aff3) {a p w : ℝ}
    (h : ∀ r ∈ cons, 0 ≤ r.real a p w) : 0 ≤ (comb lam cons).real a p w := by
  rw [comb_real]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨⟨l, r⟩, hlr, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (by exact_mod_cast NQ.val_nonneg _) (h _ (List.of_mem_zip hlr).2)

theorem inv_val {q : NQ} (hq : 0 < q.val) : (inv q).val = 1 / q.val := by
  have hnum : 0 < q.num := by
    rcases Nat.eq_zero_or_pos q.num with h | h
    · simp [NQ.val, h] at hq
    · exact h
  have hsucc : Nat.succ (q.num - 1) = q.num := by omega
  show ((q.den : ℕ) : ℚ) / ((Nat.succ (q.num - 1) : ℕ) : ℚ) =
    1 / (((q.num : ℕ) : ℚ) / ((q.den : ℕ) : ℚ))
  rw [hsucc, one_div_div]

/-- The weighted rows at an interpolated scale lie below the chord of their costs. -/
theorem rows_le_chord (P : ℝ → ℝ) (prm : ℕ × ℕ × ℕ) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    {a x₀ x₁ : ℝ} (ha : a = lerp μ x₀ x₁) :
    ∀ rows : List (NQ × Row), (∀ r ∈ rows, r.2.Holds P a prm) →
      (rows.map fun r => (r.1.val : ℝ) * termsReal P a (r.2.terms prm.2.1)).sum ≤
        lerp μ (rows.map fun r => (r.1.val : ℝ) * costReal (r.2.cost prm.1 prm.2.2) x₀).sum
          (rows.map fun r => (r.1.val : ℝ) * costReal (r.2.cost prm.1 prm.2.2) x₁).sum
  | [], _ => by simp [lerp]
  | r :: rows, h => by
    simp only [List.map_cons, List.sum_cons]
    have h₂ := costReal_lerp_le (r.2.cost prm.1 prm.2.2) hμ₀ hμ₁ x₀ x₁
    rw [← ha] at h₂
    have hw : (0 : ℝ) ≤ r.1.val := by exact_mod_cast NQ.val_nonneg _
    have h₄ := mul_le_mul_of_nonneg_left ((h r (by simp)).trans h₂) hw
    have h₃ := rows_le_chord P prm hμ₀ hμ₁ ha rows fun r' hr' => h r' (by simp [hr'])
    unfold lerp at h₃ h₄ ⊢
    linarith

/-- **A passing case bounds `P(s)`.** At a scale of its interval, with a donor mass
`p = P(s - 4a)` and a span `w` that satisfy its branch constraints, and rows that hold whenever
the branch allows them and their gates are nonnegative, `P(37/84) ≤ 3/28`. -/
theorem Case.sound {c : Case} (hc : c.ok = true) {P : ℝ → ℝ} {a p w : ℝ}
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    (hcons : ∀ r ∈ c.kind.cons c.lo c.hi c.p0, 0 ≤ r.real a p w)
    (hp : P (37 / 84 - 4 * a) = p)
    (hrows : ∀ r ∈ c.rows, r.2.static c.kind = true → (∀ g ∈ r.2.gates, 0 ≤ g.real a) →
      r.2.Holds P a c.kind.prm) :
    P (37 / 84) ≤ 3 / 28 := by
  have hcomb := comb_nonneg c.lam _ hcons
  have hterms := Case.terms_real c P a
  have hcostv := Case.costAt_val c
  obtain ⟨kind, lo, hi, p0, rows, mu, lam⟩ := c
  generalize hr : comb lam (kind.cons lo hi p0) = r at hcomb
  simp only [Aff3.real] at hcomb
  cases kind
  case empty d k g t =>
    simp only [Case.ok, hr, Bool.and_eq_true] at hc
    obtain ⟨-, ⟨⟨⟨ha, hp'⟩, hw⟩, h0⟩⟩ := hc
    rw [eqv_val ha, eqv_val hp', eqv_val hw] at hcomb
    rw [SQ.lt_iff] at h0
    have h0' : (r.c₀.val : ℝ) < 0 := by exact_mod_cast (by simpa [SQ.val_ofNat] using h0)
    simp [SQ.val_ofNat] at hcomb
    exact absurd h0' (not_lt.mpr (by exact_mod_cast hcomb))
  all_goals
    simp only [Case.ok, hr, Bool.and_eq_true] at hc
    obtain ⟨-, ⟨⟨⟨⟨⟨⟨hlt, hrowsok⟩, hcan⟩, hfa⟩, hfp⟩, hfw⟩, hf0⟩⟩ := hc
    simp only at hlo hhi hcons hrows hrowsok hcan hfa hfp hfw hf0 hterms hcostv ⊢
    rw [NQ.lt_iff] at hlt
    rw [List.all_eq_true] at hrowsok
    -- The interpolation parameter `μ = (a - lo) / (hi - lo)`.
    have hts : (NQ.tsub hi lo).val = hi.val - lo.val := by
      rw [NQ.val_tsub, max_eq_left (by linarith)]
    have hinv := inv_val (q := NQ.tsub hi lo) (by rw [hts]; linarith)
    rw [hts] at hinv
    have hlt' : (lo.val : ℝ) < hi.val := by exact_mod_cast hlt
    have hι : ((inv (NQ.tsub hi lo)).val : ℝ) * (hi.val - lo.val) = 1 := by
      rw [hinv]
      push_cast
      field_simp
    have hι₀ : (0 : ℝ) ≤ (inv (NQ.tsub hi lo)).val := by exact_mod_cast NQ.val_nonneg _
    have hμ₀ : 0 ≤ (a - lo.val) * ((inv (NQ.tsub hi lo)).val : ℝ) :=
      mul_nonneg (by linarith) hι₀
    have hμ₁ : (a - lo.val) * ((inv (NQ.tsub hi lo)).val : ℝ) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hhi (lo.val : ℝ)) hι₀]
    have ha : a = lerp ((a - lo.val) * ((inv (NQ.tsub hi lo)).val : ℝ)) lo.val hi.val := by
      unfold lerp
      linear_combination ((lo.val : ℝ) - a) * hι
    -- The rows hold, since their gates hold at both ends.
    have hgate : ∀ x ∈ rows, ∀ g ∈ x.2.gates, 0 ≤ g.real a := by
      intro x hx g hgx
      have hg := ((Bool.and_eq_true _ _).mp (hrowsok x hx)).2
      rw [List.all_eq_true] at hg
      obtain ⟨h₀, h₁⟩ := (Bool.and_eq_true _ _).mp (hg g hgx)
      have h₀' := nonneg_of_le h₀
      have h₁' := nonneg_of_le h₁
      rw [Cert8A.Aff.eval_val] at h₀' h₁'
      rw [ha, Cert8A.Aff.real_lerp]
      have := Cert8A.lerp_le hμ₀ hμ₁ h₀' h₁'
      rwa [Cert8A.lerp_const] at this
    have hrow := fun x hx => hrows x hx ((Bool.and_eq_true _ _).mp (hrowsok x hx)).1 (hgate x hx)
    -- The terms are exactly `P(s)`.
    rw [← termsReal_foldr] at hterms
    simp only [Case.cancels, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hcan
    rw [termsReal_of_cancel P a _ hcan.1, hcan.2, pEdge_real, hp] at hterms
    -- The cost lies below the chord.
    have hcost := rows_le_chord P _ hμ₀ hμ₁ ha rows hrow
    -- The Farkas identity.
    rw [← hcostv, ← hcostv] at hcost
    have hfa' := eqv_val hfa
    have hfp' := eqv_val hfp
    have hfw' := eqv_val hfw
    rw [SQ.le_iff] at hf0
    have hf0' := (Rat.cast_le (K := ℝ)).mpr hf0
    simp only [Case.target, SQ.val_sub, SQ.val_negate, SQ.val_ofNat, SQ.val_add, SQ.val_mul,
      SQ.val_ofNQ] at hfa' hfp' hfw' hf0'
    push_cast at hfa' hfp' hfw' hf0' hcost hterms
    rw [sT_val] at hf0'
    have e₁ := congrArg (· * a) hfa'
    have e₂ := congrArg (· * p) hfp'
    have e₃ := congrArg (· * w) hfw'
    unfold lerp at hcost
    linarith

/-! ## Coverage -/

/-- A chain of wide cases covering `[lo, hi]` has a case at every scale of it. -/
theorem wideCovers_mem {a : ℝ} : ∀ {lo hi : NQ} {l : List Case}, wideCovers lo hi l = true →
    (lo.val : ℝ) ≤ a → a ≤ hi.val →
      ∃ c ∈ l, c.kind = .wide ∧ c.ok = true ∧ (c.lo.val : ℝ) ≤ a ∧ a ≤ c.hi.val
  | _, _, [], h, _, _ => by simp [wideCovers] at h
  | lo, hi, c :: rest, h, hlo, hhi => by
    simp only [wideCovers, Bool.and_eq_true, Bool.or_eq_true, NQ.le_iff] at h
    obtain ⟨⟨⟨hk, hok⟩, hclo⟩, hhi'⟩ := h
    have hkind : c.kind = .wide := by
      cases hc : c.kind <;> simp_all
    have hclo' : (c.lo.val : ℝ) ≤ a := le_trans (by exact_mod_cast hclo) hlo
    by_cases hca : a ≤ c.hi.val
    · exact ⟨c, by simp, hkind, hok, hclo', hca⟩
    · rcases hhi' with hhi' | hrest
      · exact absurd (hhi.trans (by exact_mod_cast hhi')) hca
      · obtain ⟨c', hc', h'⟩ := wideCovers_mem hrest (le_of_lt (not_le.mp hca)) hhi
        exact ⟨c', by simp [hc'], h'⟩

/-- The checked cases of an interval: the small and eight cases and one case of every Lev
type, each passing on a superset of the interval with the interval's threshold. -/
theorem intervalOK_cases {lo hi p0 : NQ} {small eight : Case} {levs : List Case}
    (h : intervalOK lo hi p0 small eight levs = true) :
    (small.kind = .small ∧ eight.kind = .eight ∧
      ∀ c ∈ small :: eight :: levs, c.ok = true ∧ (c.lo.val : ℝ) ≤ lo.val ∧
        (hi.val : ℝ) ≤ c.hi.val ∧ c.p0.val = p0.val) ∧
    ∀ τ ∈ levTypes, ∃ c ∈ levs, c.kind.type = some τ := by
  simp only [intervalOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, he⟩, hall⟩, htypes⟩ := h
  refine ⟨⟨by cases hc : small.kind <;> simp_all, by cases hc : eight.kind <;> simp_all,
    fun c hc => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨⟨⟨⟨hok, hlo⟩, hhi⟩, hp₁⟩, hp₂⟩ := hall c hc
    exact ⟨hok, by exact_mod_cast hlo, by exact_mod_cast hhi, le_antisymm hp₁ hp₂⟩
  · have : some τ ∈ levs.map fun c => c.kind.type := by
      rw [htypes]
      exact List.mem_map_of_mem hτ
    obtain ⟨c, hc, hct⟩ := List.mem_map.mp this
    exact ⟨c, hc, hct⟩

/-- The exact Lev types with `d k ≤ 7`. -/
theorem mem_levTypes {d k g t : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d * k ≤ 7) (hg : 1 ≤ g)
    (hgd : g ∣ d) (ht : t = 0 ∨ (2 * k ≤ t ∧ t ≤ 13 ∧ d / g ∣ t)) :
    (d, k, g, t) ∈ levTypes := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hd' : d' < 7 := by nlinarith
  have hk' : k' < 7 / (d' + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hdk)
  have hg' : g' < d' + 1 := by
    have := Nat.le_of_dvd (by omega) hgd
    omega
  simp only [levTypes, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map,
    List.mem_cons, Prod.mk.injEq]
  refine ⟨d', hd', k', hk', g', ⟨hg', ?_⟩, t, ?_, rfl, rfl, rfl, rfl⟩
  · simp [Nat.mod_eq_zero_of_dvd hgd]
  · rcases ht with rfl | ⟨h₁, h₂, h₃⟩
    · exact Or.inl rfl
    · right
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
      exact ⟨by omega, h₁, Nat.mod_eq_zero_of_dvd h₃⟩

end Erdos361.Certificates.Row6O1
