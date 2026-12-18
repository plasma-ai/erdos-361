module

public import Erdos361.Certificates.T4Receivers.CellsChecker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Soundness of the adaptive receiver cell checker -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.T4Receivers

/-- Interpret a checker rational as a real number. -/
noncomputable def real (x : NQ) : ℝ := x.val

/-- Lower bounds on the onset of a label, the last expressed by a complement word. -/
structure Onsets (e : ℕ) (ab : Pair) (a t u : ℝ) (lam : ℕ → ℝ) : Prop where
  /-- Every occupied label starts at or after the least positive member. -/
  minimum : ∀ r < e, a ≤ lam r
  /-- Labels absent from the short support start at or after its cutoff. -/
  short : ∀ r < e, maskMem ab.short r = false → t ≤ lam r
  /-- Labels absent from the long support start at or after its cutoff. -/
  long : ∀ r < e, maskMem ab.long r = false → u ≤ lam r
  /-- The `h` copies and the tail word cannot reach the missing target. -/
  tail : ∀ r < e, ∀ h aa bb, witnessOK e ab r (.tail h aa bb) = true →
    1 ≤ (h : ℝ) * lam r + aa.length * u + bb.length * t - (slopeNum e : ℝ) / 44 * a

/-- Feasibility of the scale, two word cutoffs, and target cutoff. -/
structure Feasible (a t u s : ℝ) : Prop where
  /-- Lower scale limit. -/
  scaleLo : 1 / 50 ≤ a
  /-- Upper scale limit. -/
  scaleHi : a ≤ 1 / 25
  /-- The short cutoff lies above the scale. -/
  short : a ≤ t
  /-- The long cutoff lies above the short cutoff. -/
  long : t ≤ u
  /-- The word cutoffs sum to one quarter of the budget. -/
  word : t + u = (1 + a) / 4
  /-- Lower target cutoff. -/
  cutoffLo : 2 / 9 ≤ s
  /-- The whole word lies within the target cutoff. -/
  cutoffWord : u ≤ s
  /-- Upper target cutoff. -/
  cutoffHi : s ≤ 5 / 21

/-- The point `(a,t)` belongs to the box. -/
def Box.Inside (c : Box) (a t : ℝ) : Prop :=
  real (coord c.aLo) ≤ a ∧ a ≤ real (coord c.aHi) ∧
    real (coord c.tLo) ≤ t ∧ t ≤ real (coord c.tHi)

/-- The receiver benchmark as a function of the real cutoff. -/
noncomputable def benchmarkReal (s : ℝ) : ℝ := max ((3 * s - 3 / 10) / 11) (s - 1 / 5)

private theorem real_ofNat (n : ℕ) : real (NQ.ofNat n) = n := by
  simp [real, NQ.val_ofNat]

private theorem real_ofFrac (n : ℕ) {d : ℕ} (hd : 0 < d) :
    real (NQ.ofFrac n d) = (n : ℝ) / d := by
  simp [real, NQ.val_ofFrac n hd]

private theorem real_add (x y : NQ) : real (x.add y) = real x + real y := by
  simp [real, NQ.val_add]

private theorem real_nsmul (n : ℕ) (x : NQ) : real (x.nsmul n) = (n : ℝ) * real x := by
  simp [real, NQ.val_nsmul]

private theorem real_mul (x y : NQ) : real (x.mul y) = real x * real y := by
  simp [real, NQ.val_mul]

private theorem real_divNat (x : NQ) (d : ℕ) : real (x.divNat d) = real x / d := by
  simp [real, NQ.val_divNat]

private theorem real_tsub (x y : NQ) : real (x.tsub y) = max (real x - real y) 0 := by
  simp [real, NQ.val_tsub, Rat.cast_max]

private theorem real_max (x y : NQ) : real (x.max y) = max (real x) (real y) := by
  simp [real, NQ.val_max, Rat.cast_max]

private theorem real_le {x y : NQ} (h : NQ.le x y = true) : real x ≤ real y := by
  exact Rat.cast_le.mpr ((NQ.le_iff x y).mp h)

private theorem real_lt {x y : NQ} (h : NQ.lt x y = true) : real x < real y := by
  exact Rat.cast_lt.mpr ((NQ.lt_iff x y).mp h)

private theorem coord_real (v : ℕ) : real (coord v) = (v : ℝ) / mesh :=
  real_ofFrac v (by decide)

private theorem real_start : real startCut = 2 / 9 := by
  simp [startCut, real_ofFrac _ (by decide : 0 < (9 : ℕ))]

private theorem real_knot : real knot = 19 / 80 := by
  simp [knot, real_ofFrac _ (by decide : 0 < (80 : ℕ))]

private theorem real_end : real endCut = 5 / 21 := by
  simp [endCut, real_ofFrac _ (by decide : 0 < (21 : ℕ))]

private theorem real_longAt (a t : ℕ) :
    real (longAt a t) = max ((1 + real (coord a)) / 4 - real (coord t)) 0 := by
  simp [longAt, real_tsub, real_divNat, real_add, real_ofNat]

private theorem lowerCut_le {c : Box} {a t u s : ℝ} (hc : c.Inside a t)
    (hf : Feasible a t u s) : real c.lowerCut ≤ s := by
  rw [Box.lowerCut, real_max, real_start, real_longAt]
  have hs := hf.cutoffLo
  exact max_le hs (max_le (by linarith [hc.1, hc.2.2.2, hf.word, hf.cutoffWord]) (by linarith))

private theorem lowerCut_ge (c : Box) : 2 / 9 ≤ real c.lowerCut := by
  rw [Box.lowerCut, real_max, ← real_start]
  exact le_max_left _ _

private theorem upperTail_ge {e : ℕ} {c : Box} {a t u s : ℝ} (hc : c.Inside a t)
    (hf : Feasible a t u s) (p q : ℕ) :
    p * u + q * t - (slopeNum e : ℝ) / 44 * a ≤ real (c.upperTail e p q) := by
  let a' := cond (Nat.ble (slopeNum e) (Nat.mul 11 p)) c.aHi c.aLo
  let t' := cond (Nat.ble p q) c.tHi c.tLo
  let A := real (coord a')
  let T := real (coord t')
  have ha : ((p : ℝ) / 4 - slopeNum e / 44) * a ≤ ((p : ℝ) / 4 - slopeNum e / 44) * A := by
    by_cases hd : slopeNum e ≤ 11 * p
    · have hd' : (slopeNum e : ℝ) ≤ 11 * p := by exact_mod_cast hd
      have hA : a ≤ A := by simpa [A, a', Nat.ble_eq.mpr hd] using hc.2.1
      exact mul_le_mul_of_nonneg_left hA (by linarith)
    · have hd' : (11 : ℝ) * p ≤ slopeNum e := by exact_mod_cast (le_of_not_ge hd)
      have hA : A ≤ a := by simpa [A, a', hd] using hc.1
      exact mul_le_mul_of_nonpos_left hA (by linarith)
  have ht : ((q : ℝ) - p) * t ≤ ((q : ℝ) - p) * T := by
    by_cases hd : p ≤ q
    · have hd' : (p : ℝ) ≤ q := by exact_mod_cast hd
      have hT : t ≤ T := by simpa [T, t', Nat.ble_eq.mpr hd] using hc.2.2.2
      exact mul_le_mul_of_nonneg_left hT (by linarith)
    · have hd' : (q : ℝ) ≤ p := by exact_mod_cast (le_of_not_ge hd)
      have hT : T ≤ t := by simpa [T, t', hd] using hc.2.2.1
      exact mul_le_mul_of_nonpos_left hT (by linarith)
  have hu : u = (1 + a) / 4 - t := by linarith [hf.word]
  change _ ≤ real (NQ.tsub (NQ.add (NQ.nsmul p (longAt a' t')) (NQ.nsmul q (coord t')))
    (NQ.mul (NQ.ofFrac (slopeNum e) 44) (coord a')))
  rw [real_tsub, real_add, real_nsmul, real_nsmul, real_mul,
    real_ofFrac _ (by decide : 0 < (44 : ℕ)), real_longAt]
  apply le_max_of_le_left
  change _ ≤ p * max ((1 + A) / 4 - T) 0 + q * T - (slopeNum e : ℝ) / 44 * A
  have hx := mul_le_mul_of_nonneg_left (le_max_left ((1 + A) / 4 - T) (0 : ℝ))
    (Nat.cast_nonneg (α := ℝ) p)
  rw [hu]
  linarith only [ha, ht, hx]

private theorem witnessHeight_le {e : ℕ} {ab : Pair} {c : Box} {a t u s : ℝ}
    {lam : ℕ → ℝ} {r : ℕ} (hr : r < e) (hc : c.Inside a t) (hf : Feasible a t u s)
    (ho : Onsets e ab a t u lam) {w : Witness} (hw : witnessOK e ab r w = true) :
    real (witnessHeight e c w) ≤ lam r := by
  cases w with
  | minimum => exact hc.1.trans (ho.minimum r hr)
  | short => exact hc.2.2.1.trans (ho.short r hr (by simpa [witnessOK] using hw))
  | long =>
    have hr' := ho.long r hr (by simpa [witnessOK] using hw)
    rw [witnessHeight, real_longAt]
    exact max_le (by linarith [hf.word, hc.1, hc.2.2.2]) (by linarith [hf.scaleLo, hf.short, hf.long])
  | tail h aa bb =>
    have htail := ho.tail r hr h aa bb hw
    have hh : (0 : ℝ) < h := by
      have hn : 1 ≤ h := by
        simp only [witnessOK, Bool.and_eq_true, Nat.ble_eq] at hw
        tauto
      exact_mod_cast (show 0 < h by omega)
    have hl := upperTail_ge (e := e) hc hf aa.length bb.length
    have hcombined : 1 ≤ (h : ℝ) * lam r +
        (aa.length * u + bb.length * t - (slopeNum e : ℝ) / 44 * a) := by
      linarith only [htail]
    have hbound := hcombined.trans (add_le_add_right hl ((h : ℝ) * lam r))
    rw [witnessHeight, real_divNat, real_tsub, real_ofNat]
    simp only [Nat.cast_one]
    apply (div_le_iff₀ hh).mpr
    exact max_le (by rw [mul_comm (lam r)]; exact sub_le_iff_le_add.mpr hbound)
      (mul_nonneg (by linarith [hf.scaleLo, ho.minimum r hr]) hh.le)

private theorem score_real (e : ℕ) (c : Box) (ws : List Witness) (s : NQ) :
    real (score e c ws s) =
      ∑ r ∈ Finset.range e, max (real s - real (witnessHeight e c (ws[r]?.getD .minimum))) 0 := by
  let f (r : ℕ) := max (real s - real (witnessHeight e c (ws[r]?.getD .minimum))) 0
  have hl (rs : List ℕ) : real (rs.foldr (fun r rest =>
      s.tsub (witnessHeight e c (ws[r]?.getD .minimum)) |>.add rest) (NQ.ofNat 0)) =
        (rs.map f).sum := by
    induction rs with
    | nil => simp [real_ofNat]
    | cons r rs ih => simp [f, List.foldr, real_add, real_tsub, ← ih]
  rw [score, hl, ← List.sum_toFinset f List.nodup_range]
  have hr : (List.range e).toFinset = Finset.range e := by ext r; simp
  rw [hr]

private theorem benchmark_real {s : NQ} (hs : 2 / 9 ≤ real s) :
    real (benchmark s) = benchmarkReal (real s) := by
  rw [benchmark, real_max, real_divNat, real_tsub, real_tsub, real_nsmul,
    real_ofFrac _ (by decide : 0 < (10 : ℕ)), real_ofFrac _ (by decide : 0 < (5 : ℕ))]
  norm_num only [Nat.cast_ofNat]
  rw [max_eq_left (by linarith : 0 ≤ 3 * real s - 3 / 10),
    max_eq_left (by linarith : 0 ≤ real s - 1 / 5)]
  rfl

private theorem scoreOK_sound {e : ℕ} {c : Box} {ws : List Witness} {s : NQ}
    (hs : 2 / 9 ≤ real s) (h : scoreOK e c ws s = true) :
    ∑ r ∈ Finset.range e, max (real s - real (witnessHeight e c (ws[r]?.getD .minimum))) 0 ≤
      (e : ℝ) * (benchmarkReal (real s) - real (margin e)) := by
  have h' := real_le h
  rw [real_add, real_nsmul, real_nsmul, score_real, benchmark_real hs] at h'
  linarith only [h']

private theorem interpolate {e : ℕ} {f : ℕ → ℝ} {x y s m b : ℝ} (hx : x ≤ s) (hy : s ≤ y)
    (h₁ : ∑ r ∈ Finset.range e, max (x - f r) 0 ≤ m * x + b)
    (h₂ : ∑ r ∈ Finset.range e, max (y - f r) 0 ≤ m * y + b) :
    ∑ r ∈ Finset.range e, max (s - f r) 0 ≤ m * s + b := by
  by_cases hxy : x = y
  · have h : s = x := le_antisymm (by rwa [← hxy] at hy) hx
    simpa [h] using h₁
  have hlen : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne (hx.trans hy) hxy)
  let α := (y - s) / (y - x)
  let β := (s - x) / (y - x)
  have ha : 0 ≤ α := div_nonneg (sub_nonneg.mpr hy) hlen.le
  have hb : 0 ≤ β := div_nonneg (sub_nonneg.mpr hx) hlen.le
  have hab : α + β = 1 := by dsimp [α, β]; field_simp; ring
  have hs : α * x + β * y = s := by dsimp [α, β]; field_simp; ring
  have hr (r : ℕ) : max (s - f r) 0 ≤ α * max (x - f r) 0 + β * max (y - f r) 0 := by
    have hleft := mul_le_mul_of_nonneg_left (le_max_left (x - f r) (0 : ℝ)) ha
    have hright := mul_le_mul_of_nonneg_left (le_max_left (y - f r) (0 : ℝ)) hb
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    nlinarith only [hleft, hright, congrArg (fun w => w * f r) hab, hs]
  calc
    ∑ r ∈ Finset.range e, max (s - f r) 0 ≤
        ∑ r ∈ Finset.range e, (α * max (x - f r) 0 + β * max (y - f r) 0) :=
      Finset.sum_le_sum fun r _ => hr r
    _ = α * (∑ r ∈ Finset.range e, max (x - f r) 0) +
          β * (∑ r ∈ Finset.range e, max (y - f r) 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ α * (m * x + b) + β * (m * y + b) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = m * s + b := by nlinarith only [congrArg (fun w => m * w) hs, congrArg (fun w => w * b) hab]

private theorem benchmark_left {s : ℝ} (hs : s ≤ 19 / 80) :
    benchmarkReal s = (3 * s - 3 / 10) / 11 :=
  max_eq_left (by linarith)

private theorem benchmark_right {s : ℝ} (hs : 19 / 80 ≤ s) :
    benchmarkReal s = s - 1 / 5 :=
  max_eq_right (by linarith)

private theorem leaf_sound {e : ℕ} {ab : Pair} {c : Box} {a t u s : ℝ} {lam : ℕ → ℝ}
    (hc : c.Inside a t) (hf : Feasible a t u s) (ho : Onsets e ab a t u lam)
    {ws : List Witness} (ht : treeOK e ab c (.leaf ws) = true) :
    ∑ r ∈ Finset.range e, max (s - lam r) 0 ≤ (e : ℝ) * (benchmarkReal s - real (margin e)) := by
  have hw : (List.range e).all (fun r => witnessOK e ab r (ws[r]?.getD .minimum)) = true := by
    simp only [treeOK, Bool.and_eq_true] at ht
    tauto
  have hlo : NQ.le c.lowerCut knot = true := by simp only [treeOK, Bool.and_eq_true] at ht; tauto
  have h0 : scoreOK e c ws c.lowerCut = true := by simp only [treeOK, Bool.and_eq_true] at ht; tauto
  have hk : scoreOK e c ws knot = true := by simp only [treeOK, Bool.and_eq_true] at ht; tauto
  have h1 : scoreOK e c ws endCut = true := by simp only [treeOK, Bool.and_eq_true] at ht; tauto
  let f (r : ℕ) := real (witnessHeight e c (ws[r]?.getD .minimum))
  have hle : ∑ r ∈ Finset.range e, max (s - lam r) 0 ≤ ∑ r ∈ Finset.range e, max (s - f r) 0 := by
    refine Finset.sum_le_sum fun r hr => max_le_max (sub_le_sub_left ?_ s) le_rfl
    have hr' := Finset.mem_range.mp hr
    exact witnessHeight_le hr' hc hf ho (List.all_eq_true.mp hw r (List.mem_range.mpr hr'))
  refine hle.trans ?_
  have hLo := lowerCut_le hc hf
  have hx : real c.lowerCut ≤ 19 / 80 := by simpa only [real_knot] using real_le hlo
  have hb0 := scoreOK_sound (lowerCut_ge c) h0
  have hbK := scoreOK_sound (by rw [real_knot]; norm_num) hk
  have hb1 := scoreOK_sound (by rw [real_end]; norm_num) h1
  rw [real_knot] at hbK
  rw [real_end] at hb1
  rcases le_total s (19 / 80) with hs | hs
  · rw [benchmark_left hs]
    rw [benchmark_left hx] at hb0
    have hk' := hbK
    rw [benchmark_left le_rfl] at hk'
    have hi := interpolate (e := e) (f := f) (m := (e : ℝ) * (3 / 11))
      (b := (e : ℝ) * (-3 / 110 - real (margin e))) hLo hs
      (by dsimp [f]; linarith only [hb0]) (by dsimp [f]; linarith only [hk'])
    linarith only [hi]
  · rw [benchmark_right hs]
    rw [benchmark_right le_rfl] at hbK
    rw [benchmark_right (by norm_num)] at hb1
    have hi := interpolate (e := e) (f := f) (m := (e : ℝ))
      (b := (e : ℝ) * (-1 / 5 - real (margin e))) hs hf.cutoffHi
      (by dsimp [f]; linarith only [hbK]) (by dsimp [f]; linarith only [hb1])
    linarith only [hi]

private theorem void_impossible {c : Box} {a t u s : ℝ} (hc : c.Inside a t)
    (hf : Feasible a t u s) (h : voidOK c = true) : False := by
  simp only [voidOK, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (hh | hh) | hh
  · have h' : real (coord c.tHi) < real (coord c.aLo) := by
      rw [coord_real, coord_real]
      exact div_lt_div_of_pos_right (by exact_mod_cast hh) (by norm_num [mesh])
    linarith [hc.1, hc.2.2.2, hf.short]
  · have h' : 1 + real (coord c.aHi) < 8 * real (coord c.tLo) := by
      rw [coord_real, coord_real]
      have hq : (mesh : ℝ) + c.aHi < 8 * c.tLo := by exact_mod_cast hh
      have hm : (0 : ℝ) < mesh := by norm_num [mesh]
      have ht := div_lt_div_of_pos_right hq hm
      rw [add_div, div_self hm.ne', mul_div_assoc] at ht
      exact ht
    linarith [hc.2.1, hc.2.2.1, hf.long, hf.word]
  · have h' := real_lt hh
    rw [real_end] at h'
    linarith [lowerCut_le hc hf, hf.cutoffHi]

/-- A checked subdivision gives the receiver score bound throughout its box. -/
theorem tree_sound {e : ℕ} {ab : Pair} {c : Box} {a t u s : ℝ} {lam : ℕ → ℝ}
    (hc : c.Inside a t) (hf : Feasible a t u s) (ho : Onsets e ab a t u lam)
    {tr : Tree} (ht : treeOK e ab c tr = true) :
    ∑ r ∈ Finset.range e, max (s - lam r) 0 ≤ (e : ℝ) * (benchmarkReal s - real (margin e)) := by
  induction tr generalizing c with
  | void => exact (void_impossible hc hf ht).elim
  | leaf ws => exact leaf_sound hc hf ho ht
  | splitA left right ihL ihR =>
    simp only [treeOK, Bool.and_eq_true] at ht
    rcases le_total a (real (coord c.aMid)) with ha | ha
    · exact ihL (c := { c with aHi := c.aMid }) ⟨hc.1, ha, hc.2.2⟩ ht.1
    · exact ihR (c := { c with aLo := c.aMid }) ⟨ha, hc.2⟩ ht.2
  | splitT left right ihL ihR =>
    simp only [treeOK, Bool.and_eq_true] at ht
    rcases le_total t (real (coord c.tMid)) with ht' | ht'
    · exact ihL (c := { c with tHi := c.tMid }) ⟨hc.1, hc.2.1, hc.2.2.1, ht'⟩ ht.1
    · exact ihR (c := { c with tLo := c.tMid }) ⟨hc.1, hc.2.1, ht', hc.2.2.2⟩ ht.2

/-- A checked root certificate covers the entire feasible parameter region for its pair. -/
theorem root_sound {e : ℕ} {ab : Pair} {a t u s : ℝ} {lam : ℕ → ℝ}
    (hf : Feasible a t u s) (ho : Onsets e ab a t u lam) {tr : Tree}
    (ht : treeOK e ab root tr = true) :
    ∑ r ∈ Finset.range e, max (s - lam r) 0 ≤ (e : ℝ) * (benchmarkReal s - real (margin e)) := by
  refine tree_sound ?_ hf ho ht
  simp only [Box.Inside, root, coord_real, mesh]
  norm_num
  exact ⟨hf.scaleLo, hf.scaleHi, by linarith [hf.scaleLo, hf.short],
    by linarith [hf.word, hf.long, hf.scaleHi]⟩

end Erdos361.Certificates.T4Receivers
