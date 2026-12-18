module

public import Erdos361.Certificates.MovingWidths.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.MovingCells.Sound
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the moving-cutoff width certificates -/

@[expose] public section

namespace Erdos361.Certificates.MovingWidths

open MovingCells (position_spec cast_le cast_max)

/-- The value of an affine function at a real cutoff. -/
noncomputable def Affine.val (f : Affine) (s : ℝ) : ℝ := (f.c0.val : ℝ) + f.c1.val * s

/-- The floor at a real cutoff. -/
noncomputable def floorReal (st : Setting) : Option (ℕ × ℕ) → ℝ → ℝ
  | none, s => st.floor.val s
  | some (h, k), s => (1 - (st.height k).val s) / h

/-- The cap at a real cutoff. -/
noncomputable def capReal (st : Setting) : Cap → ℝ → ℝ
  | .packing f, s => s - floorReal st f s
  | .symmetric h f, s => max (s - 1 / h) (1 / h - floorReal st f s)

/-- The right side of a word row at a real cutoff. -/
noncomputable def WordRow.boundReal (st : Setting) (w : WordRow) (s : ℝ) : ℝ :=
  w.word.length * s - 1 + if w.receiver then 2 * (st.height 1).val s else (st.height w.tail).val s

/-- The right side of the cell's row at a real cutoff, zero without a row. -/
noncomputable def Cell.rowReal (st : Setting) (c : Cell) (s : ℝ) : ℝ :=
  match c.row with
  | none => 0
  | some w => w.boundReal st s

/-- A cap as it enters the load at a real cutoff. -/
noncomputable def Cell.partReal (c : Cell) (v : ℝ) : ℝ := if c.exact then v else max v 0

/-- The weighted caps and row at a real cutoff. -/
noncomputable def Cell.loadReal (st : Setting) (c : Cell) (s : ℝ) : ℝ :=
  c.rowReal st s + ((c.divisor - c.coeff 0 : ℕ) : ℝ) * st.zeroCap.val s +
    (c.caps.map fun x => ((c.divisor - c.coeff x.1 : ℕ) : ℝ) * c.partReal (capReal st x.2 s)).sum

/-- The inequalities satisfied at the cutoff `s` by the widths `m` and first heights `y` of a
support `E` of nonzero labels of the core `C` with target `b`. -/
structure Facts (st : Setting) (b : ℕ) (C : List ℕ) (s : ℝ) (E : Finset ℕ) (m y : ℕ → ℝ) :
    Prop where
  /-- Widths are nonnegative. -/
  nonneg : ∀ i, 0 ≤ m i
  /-- The zero width is capped. -/
  zero : m 0 ≤ st.zeroCap.val s
  /-- First heights lie above the floor. -/
  floor : ∀ r ∈ E, st.floor.val s ≤ y r
  /-- Packing above the first height. -/
  packing : ∀ r ∈ E, m r ≤ s - y r
  /-- A word completed by `k • C` has first heights summing to at least `1 - H_k`. -/
  tail : ∀ w : List ℕ, (∀ r ∈ w, r ∈ E) → ∀ k, 1 ≤ k → k ≤ st.heights.length →
    inMultiple st.order C k (comp st.order b w.sum) = true → 1 - (st.height k).val s ≤ (w.map y).sum
  /-- The symmetric window of a pure arity, above any lower floor. -/
  symmetric : ∀ r ∈ E, ∀ h : ℕ, 2 ≤ h → h * r % st.order = b % st.order → ∀ v : ℝ, v ≤ y r →
    m r ≤ max (s - 1 / h) (1 / h - v)
  /-- A word hitting the target charges twice the zero width. -/
  receiver : ∀ w : List ℕ, w ≠ [] → (∀ r ∈ w, r ∈ E) → w.sum % st.order = b % st.order →
    2 * m 0 + (w.map m).sum ≤ w.length * s - 1 + 2 * (st.height 1).val s

/-- The kernel value of an affine function at a cutoff. -/
theorem Affine.cast_at (f : Affine) (q : NQ) : (((f.at q).val : ℚ) : ℝ) = f.val q.val := by
  simp [Affine.at, Affine.val, SQ.val_add, SQ.val_mul, SQ.val_ofNQ]

/-- Affine functions preserve interpolation. -/
theorem Affine.val_interp (f : Affine) (θ x y : ℝ) :
    f.val ((1 - θ) * x + θ * y) = (1 - θ) * f.val x + θ * f.val y := by
  unfold Affine.val
  ring

/-- `smax` is the maximum. -/
theorem val_smax (x y : SQ) : (smax x y).val = max x.val y.val := by
  unfold smax
  cases h : SQ.le x y
  · have h' : ¬x.val ≤ y.val := fun h'' => by simp [(SQ.le_iff x y).mpr h''] at h
    simp [max_eq_left (le_of_lt (not_le.mp h'))]
  · simp [max_eq_right ((SQ.le_iff x y).mp h)]

/-- The kernel value of a floor. -/
theorem cast_floorAt (st : Setting) (f : Option (ℕ × ℕ)) (q : NQ) :
    (((floorAt st f q).val : ℚ) : ℝ) = floorReal st f q.val := by
  rcases f with _ | ⟨h, k⟩
  · exact Affine.cast_at _ _
  · simp only [floorAt, floorReal, SQ.val_divNat, SQ.val_sub, SQ.val_ofNat]
    push_cast
    rw [Affine.cast_at]

/-- The kernel value of a cap. -/
theorem cast_capAt (st : Setting) (c : Cap) (q : NQ) :
    (((capAt st c q).val : ℚ) : ℝ) = capReal st c q.val := by
  rcases c with f | ⟨h, f⟩
  · simp only [capAt, capReal, SQ.val_sub, SQ.val_ofNQ]
    push_cast
    rw [cast_floorAt]
  · simp only [capAt, capReal, val_smax, SQ.val_sub, SQ.val_ofNQ, SQ.val_divNat, SQ.val_ofNat]
    push_cast
    rw [cast_floorAt]

/-- Floors are affine in the cutoff. -/
theorem floorReal_interp (st : Setting) (f : Option (ℕ × ℕ)) (θ x y : ℝ) :
    floorReal st f ((1 - θ) * x + θ * y) = (1 - θ) * floorReal st f x + θ * floorReal st f y := by
  rcases f with _ | ⟨h, k⟩
  · exact Affine.val_interp _ _ _ _
  · simp only [floorReal, Affine.val_interp]
    ring

/-- A cap with a fixed branch is convex in the cutoff. -/
theorem capReal_le_chord (st : Setting) (c : Cap) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x y : ℝ) :
    capReal st c ((1 - θ) * x + θ * y) ≤ (1 - θ) * capReal st c x + θ * capReal st c y := by
  rcases c with f | ⟨h, f⟩
  · simp only [capReal, floorReal_interp]
    linarith
  · simp only [capReal, floorReal_interp]
    have h0' : 0 ≤ 1 - θ := by linarith
    refine max_le ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x - 1 / (h : ℝ))
        (1 / h - floorReal st f x)) h0', mul_le_mul_of_nonneg_left (le_max_left (y - 1 / (h : ℝ))
        (1 / h - floorReal st f y)) h0]
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_right (x - 1 / (h : ℝ))
        (1 / h - floorReal st f x)) h0', mul_le_mul_of_nonneg_left (le_max_right (y - 1 / (h : ℝ))
        (1 / h - floorReal st f y)) h0]

/-- The positive part of a convex function stays below its chord. -/
theorem max_zero_le_chord {z u v θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hz : z ≤ (1 - θ) * u + θ * v) : max z 0 ≤ (1 - θ) * max u 0 + θ * max v 0 := by
  have h0' : 0 ≤ 1 - θ := by linarith
  have hu := mul_le_mul_of_nonneg_left (le_max_left u 0) h0'
  have hv := mul_le_mul_of_nonneg_left (le_max_left v 0) h0
  have hu' := mul_nonneg h0' (le_max_right u 0)
  have hv' := mul_nonneg h0 (le_max_right v 0)
  exact max_le (by linarith) (by linarith)

/-- A kernel sum by `foldr` is the list sum of the values. -/
theorem cast_foldr {α : Type*} (g : α → SQ) : ∀ l : List α,
    (((l.foldr (fun x acc => SQ.add (g x) acc) (SQ.ofNat 0)).val : ℚ) : ℝ) =
      (l.map fun x => (((g x).val : ℚ) : ℝ)).sum
  | [] => by simp [SQ.val_ofNat]
  | x :: l => by
    simp only [List.foldr_cons, SQ.val_add, Rat.cast_add, List.map_cons, List.sum_cons]
    rw [cast_foldr g l]

/-- The kernel value of the load. -/
theorem cast_load (st : Setting) (c : Cell) (q : NQ) :
    (((c.load st q).val : ℚ) : ℝ) = c.loadReal st q.val := by
  have hrow : (((c.rowAt st q).val : ℚ) : ℝ) = c.rowReal st q.val := by
    unfold Cell.rowAt Cell.rowReal
    rcases c.row with _ | w
    · simp [SQ.val_ofNat]
    · simp only [WordRow.bound, WordRow.boundReal, SQ.val_add, SQ.val_sub, SQ.val_mul,
        SQ.val_ofNat, SQ.val_ofNQ]
      cases w.receiver
      · simp [Affine.cast_at]
      · simp [SQ.val_nsmul, Affine.cast_at]
  have hzero : (((SQ.nsmul (c.divisor - c.coeff 0) (st.zeroCap.at q)).val : ℚ) : ℝ) =
      ((c.divisor - c.coeff 0 : ℕ) : ℝ) * st.zeroCap.val q.val := by
    rw [SQ.val_nsmul]
    push_cast
    rw [Affine.cast_at]
  have hcaps : (c.caps.map fun x =>
      (((SQ.nsmul (c.divisor - c.coeff x.1) (c.part (capAt st x.2 q))).val : ℚ) : ℝ)).sum =
      (c.caps.map fun x => ((c.divisor - c.coeff x.1 : ℕ) : ℝ) *
        c.partReal (capReal st x.2 q.val)).sum := by
    congr 1
    refine List.map_congr_left fun x _ => ?_
    unfold Cell.part Cell.partReal
    cases c.exact
    · rw [SQ.val_nsmul, Bool.cond_false, SQ.val_max0]
      push_cast
      simp [cast_capAt]
    · rw [SQ.val_nsmul, Bool.cond_true]
      push_cast
      simp [cast_capAt]
  unfold Cell.load Cell.loadReal
  rw [SQ.val_add, Rat.cast_add, SQ.val_add, Rat.cast_add, cast_foldr, hrow, hzero, hcaps]
  ring

/-- The load is convex in the cutoff. -/
theorem loadReal_le_chord (st : Setting) (c : Cell) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (x y : ℝ) : c.loadReal st ((1 - θ) * x + θ * y) ≤
      (1 - θ) * c.loadReal st x + θ * c.loadReal st y := by
  have hrow : c.rowReal st ((1 - θ) * x + θ * y) =
      (1 - θ) * c.rowReal st x + θ * c.rowReal st y := by
    unfold Cell.rowReal
    rcases c.row with _ | w
    · simp
    · simp only [WordRow.boundReal, Affine.val_interp]
      split_ifs <;> ring
  have hzero : ((c.divisor - c.coeff 0 : ℕ) : ℝ) * st.zeroCap.val ((1 - θ) * x + θ * y) =
      (1 - θ) * (((c.divisor - c.coeff 0 : ℕ) : ℝ) * st.zeroCap.val x) +
        θ * (((c.divisor - c.coeff 0 : ℕ) : ℝ) * st.zeroCap.val y) := by
    rw [Affine.val_interp]
    ring
  have hpart (x' : ℕ × Cap) : c.partReal (capReal st x'.2 ((1 - θ) * x + θ * y)) ≤
      (1 - θ) * c.partReal (capReal st x'.2 x) + θ * c.partReal (capReal st x'.2 y) := by
    unfold Cell.partReal
    split_ifs
    · exact capReal_le_chord st x'.2 h0 h1 x y
    · exact max_zero_le_chord h0 h1 (capReal_le_chord st x'.2 h0 h1 x y)
  have hcaps : (c.caps.map fun x' => ((c.divisor - c.coeff x'.1 : ℕ) : ℝ) *
      c.partReal (capReal st x'.2 ((1 - θ) * x + θ * y))).sum ≤
      (c.caps.map fun x' => (1 - θ) * (((c.divisor - c.coeff x'.1 : ℕ) : ℝ) *
        c.partReal (capReal st x'.2 x)) + θ * (((c.divisor - c.coeff x'.1 : ℕ) : ℝ) *
        c.partReal (capReal st x'.2 y))).sum := by
    refine List.sum_le_sum fun x' _ => ?_
    have h := mul_le_mul_of_nonneg_left (hpart x')
      (Nat.cast_nonneg (α := ℝ) (c.divisor - c.coeff x'.1))
    linarith
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left] at hcaps
  unfold Cell.loadReal
  rw [hrow]
  nlinarith [hzero, hcaps]

/-- A sum over a support is at most the list sum over labels containing it, when the list
terms dominate on the support and are nonnegative off it. -/
theorem sum_le_list {α : Type*} (f : ℕ → ℝ) (g : ℕ × α → ℝ) :
    ∀ (l : List (ℕ × α)) (E : Finset ℕ), (l.map Prod.fst).Nodup →
      (∀ i ∈ E, i ∈ l.map Prod.fst) → (∀ x ∈ l, x.1 ∉ E → 0 ≤ g x) →
      (∀ x ∈ l, x.1 ∈ E → f x.1 ≤ g x) →
      ∑ i ∈ E, f i ≤ (l.map g).sum
  | [], E, _, hE, _, _ => by
    have hE' : E = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using hE i hi
    simp [hE']
  | x :: l, E, hnd, hE, hg, hfg => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hE' : ∀ i ∈ E.erase x.1, i ∈ l.map Prod.fst := fun i hi => by
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      rcases List.mem_cons.mp (by simpa using hE i hi : i ∈ x.1 :: l.map Prod.fst) with h | h
      · exact absurd h hne
      · exact h
    have ih := sum_le_list f g l (E.erase x.1) hnd.2 hE'
      (fun y hy hyE => by
        by_cases hyx : y.1 = x.1
        · exact absurd (hyx ▸ List.mem_map_of_mem (f := Prod.fst) hy) hnd.1
        · exact hg y (List.mem_cons_of_mem _ hy) fun h => hyE (Finset.mem_erase.mpr ⟨hyx, h⟩))
      (fun y hy hyE => hfg y (List.mem_cons_of_mem _ hy) (Finset.mem_of_mem_erase hyE))
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x.1 ∈ E
    · rw [← Finset.add_sum_erase E f hx]
      linarith [hfg x (List.mem_cons.mpr (Or.inl rfl)) hx]
    · rw [Finset.erase_eq_of_notMem hx] at ih
      linarith [hg x (List.mem_cons.mpr (Or.inl rfl)) hx]

/-- The part of a width left after the row's coefficient is paid by the cap. -/
theorem sub_mul_le {d c : ℕ} {m u : ℝ} (hm : 0 ≤ m) (hu : m ≤ u) :
    ((d : ℝ) - c) * m ≤ ((d - c : ℕ) : ℝ) * u := by
  rcases le_or_gt c d with h | h
  · rw [Nat.cast_sub h]
    exact mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (by exact_mod_cast h))
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by
      have : (d : ℝ) < c := by exact_mod_cast h
      linarith) hm

section Facts

variable {st : Setting} {b : ℕ} {C : List ℕ} {s : ℝ} {E : Finset ℕ} {m y : ℕ → ℝ}

/-- First heights lie below the cutoff. -/
theorem Facts.height_le (hf : Facts st b C s E m y) {r : ℕ} (hr : r ∈ E) : y r ≤ s := by
  linarith [hf.packing r hr, hf.nonneg r]

/-- An available floor lies below the first height. -/
theorem Facts.floor_le (hf : Facts st b C s E m y) {r : ℕ} (hr : r ∈ E) {f : Option (ℕ × ℕ)}
    (hok : floorOK st b C r f = true) : floorReal st f s ≤ y r := by
  rcases f with _ | ⟨h, k⟩
  · exact hf.floor r hr
  · simp only [floorOK, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨hh, hk⟩, hkl⟩, hin⟩ := hok
    have hw := hf.tail (List.replicate h r) (fun x hx => (List.eq_of_mem_replicate hx) ▸ hr) k hk
      hkl (by rwa [List.sum_replicate, smul_eq_mul])
    rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hw
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [floorReal]
    rw [div_le_iff₀ hh']
    linarith

/-- An available cap bounds the width. -/
theorem Facts.cap_le (hf : Facts st b C s E m y) {r : ℕ} (hr : r ∈ E) {c : Cap}
    (hok : capOK st b C r c = true) : m r ≤ capReal st c s := by
  rcases c with f | ⟨h, f⟩
  · simp only [capOK] at hok
    simp only [capReal]
    linarith [hf.packing r hr, hf.floor_le hr hok]
  · simp only [capOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
    obtain ⟨⟨hh, hhit⟩, hfl⟩ := hok
    exact hf.symmetric r hr h hh hhit _ (hf.floor_le hr hfl)

/-- The row holds: the weighted widths are at most the row's right side. -/
theorem Facts.row_le (hf : Facts st b C s E m y) (hE₀ : 0 ∉ E) {c : Cell}
    (hrow : (match c.row with
      | none => true
      | some w => w.valid st b C) = true)
    (hw : match c.row with
      | none => True
      | some w => ∀ r ∈ w.word, r ∈ E) :
    (c.coeff 0 : ℝ) * m 0 + ∑ r ∈ E, (c.coeff r : ℝ) * m r ≤ c.rowReal st s := by
  unfold Cell.coeff Cell.rowReal
  rcases hc : c.row with _ | w
  · simp
  simp only [hc] at hrow hw
  have h₀ : w.word.count 0 = 0 := List.count_eq_zero_of_not_mem fun h => hE₀ (hw 0 h)
  have hsum : ∑ r ∈ E, (w.coeff r : ℝ) * m r = (w.word.map m).sum := by
    rw [Erdos361.Certificates.Dense.sum_map_eq_sum_count hw m]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : (r == 0) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact hE₀ hr
    simp [WordRow.coeff, hr0]
  rw [hsum]
  simp only [WordRow.valid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrow
  obtain ⟨hne, hval⟩ := hrow
  simp only [WordRow.boundReal]
  cases hrec : w.receiver
  · simp only [hrec, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at hval
    obtain ⟨⟨hk, hkl⟩, hin⟩ := hval
    have htail := hf.tail w.word hw w.tail hk hkl hin
    have hpack : (w.word.map m).sum ≤ (w.word.map fun r => s - y r).sum :=
      List.sum_le_sum fun r hr => hf.packing r (hw r hr)
    have hlist : ∀ l : List ℕ, (l.map fun r => s - y r).sum = l.length * s - (l.map y).sum := by
      intro l
      induction l with
      | nil => simp
      | cons r l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        push_cast
        ring
    rw [hlist] at hpack
    simp [WordRow.coeff, h₀, hrec]
    linarith
  · simp only [hrec, Bool.cond_true, beq_iff_eq] at hval
    have hrec' := hf.receiver w.word hne hw hval
    simp [WordRow.coeff, h₀, hrec]
    linarith

end Facts

/-- **A checked cell bounds the total width** of every support it covers, at every cutoff of
its piece. -/
theorem cell_sound {st : Setting} {b : ℕ} {C : List ℕ} {c : Cell} (hc : cellOK st b C c = true)
    {s : ℝ} (hs0 : (c.s0.val : ℝ) ≤ s) (hs1 : s ≤ c.s1.val) {E : Finset ℕ} (hE₀ : 0 ∉ E)
    (hE : ∀ r ∈ E, r ∈ c.caps.map Prod.fst)
    (hexact : c.exact = true → ∀ r ∈ c.caps.map Prod.fst, r ∈ E)
    (hw : match c.row with
      | none => True
      | some w => ∀ r ∈ w.word, r ∈ E)
    {m y : ℕ → ℝ} (hf : Facts st b C s E m y) : m 0 + ∑ r ∈ E, m r ≤ st.bench.val s := by
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hd⟩, hnd⟩, hcaps⟩, hrow⟩, hlo⟩, hhi⟩ := hc
  have hd' : (0 : ℝ) < c.divisor := by exact_mod_cast hd
  obtain ⟨hθ₀, hθ₁, hθ⟩ := position_spec hs0 hs1
  set θ := MovingCells.position (c.s0.val : ℝ) c.s1.val s
  -- The row, the zero width and the label widths.
  have hrowle := hf.row_le hE₀ (c := c) hrow hw
  have hzero := sub_mul_le (d := c.divisor) (c := c.coeff 0) (hf.nonneg 0) hf.zero
  have hlabels : ∑ r ∈ E, ((c.divisor : ℝ) - c.coeff r) * m r ≤
      (c.caps.map fun x => ((c.divisor - c.coeff x.1 : ℕ) : ℝ) *
        c.partReal (capReal st x.2 s)).sum :=
    sum_le_list _ _ c.caps E hnd hE
      (fun x hx hxE => by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        unfold Cell.partReal
        split_ifs with hex
        · exact absurd (hexact hex x.1 (List.mem_map_of_mem hx)) hxE
        · exact le_max_right _ _)
      (fun x hx hxE => sub_mul_le (hf.nonneg _) (by
        have hcap := hf.cap_le hxE (hcaps x hx).2
        unfold Cell.partReal
        split_ifs
        · exact hcap
        · exact hcap.trans (le_max_left _ _)))
  have hload : (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) ≤ c.loadReal st s := by
    have hsplit : (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) =
        ((c.coeff 0 : ℝ) * m 0 + ∑ r ∈ E, (c.coeff r : ℝ) * m r) +
          (((c.divisor : ℝ) - c.coeff 0) * m 0 + ∑ r ∈ E, ((c.divisor : ℝ) - c.coeff r) * m r) := by
      have h₁ : ∑ r ∈ E, (c.divisor : ℝ) * m r = ∑ r ∈ E, (c.coeff r : ℝ) * m r +
          ∑ r ∈ E, ((c.divisor : ℝ) - c.coeff r) * m r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [mul_add, Finset.mul_sum, h₁]
      ring
    unfold Cell.loadReal
    linarith
  -- The ends.
  have hlo' : c.loadReal st c.s0.val ≤ c.divisor * st.bench.val c.s0.val := by
    have h := (SQ.le_iff _ _).mp hlo
    have h' : (((c.load st c.s0).val : ℚ) : ℝ) ≤
        (((SQ.nsmul c.divisor (st.bench.at c.s0)).val : ℚ) : ℝ) := by exact_mod_cast h
    rwa [cast_load, SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at] at h'
  have hhi' : c.loadReal st c.s1.val ≤ c.divisor * st.bench.val c.s1.val := by
    have h := (SQ.le_iff _ _).mp hhi
    have h' : (((c.load st c.s1).val : ℚ) : ℝ) ≤
        (((SQ.nsmul c.divisor (st.bench.at c.s1)).val : ℚ) : ℝ) := by exact_mod_cast h
    rwa [cast_load, SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at] at h'
  have hchord := loadReal_le_chord st c hθ₀ hθ₁ (c.s0.val : ℝ) c.s1.val
  have hbench := Affine.val_interp st.bench θ (c.s0.val : ℝ) c.s1.val
  rw [hθ] at hchord hbench
  have hgap : 0 ≤ (1 - θ) * (c.divisor * st.bench.val c.s0.val - c.loadReal st c.s0.val) +
      θ * (c.divisor * st.bench.val c.s1.val - c.loadReal st c.s1.val) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hθ₀ (by linarith))
  have hfinal : (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) ≤ c.divisor * st.bench.val s := by
    rw [hbench]
    nlinarith
  exact le_of_mul_le_mul_left hfinal hd'

/-- A chain from `reach` covers every cutoff up to `finish` past `reach`. -/
theorem chainFrom_sound {finish : NQ} {s : ℝ} (hs : s ≤ (finish.val : ℝ)) :
    ∀ (cs : List Cell) (reach : NQ), chainFrom finish cs reach = true →
      s ≤ (reach.val : ℝ) ∨ ∃ c ∈ cs, (c.s0.val : ℝ) ≤ s ∧ s ≤ c.s1.val
  | [], reach, h => Or.inl (hs.trans (cast_le h))
  | c :: cs, reach, h => by
    simp only [chainFrom, Bool.and_eq_true] at h
    rcases chainFrom_sound hs cs _ h.2 with h' | ⟨c', hc', h'⟩
    · rw [cast_max] at h'
      by_cases hr : s ≤ (reach.val : ℝ)
      · exact Or.inl hr
      · refine Or.inr ⟨c, List.mem_cons.mpr (Or.inl rfl), ?_, ?_⟩
        · linarith [cast_le h.1, not_le.mp hr]
        · rcases le_max_iff.mp h' with h'' | h''
          · exact absurd h'' hr
          · exact h''
    · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-- A checked chain has a cell at every cutoff of `[start, finish]`. -/
theorem chainOK_sound {start finish : NQ} {cs : List Cell} (h : chainOK start finish cs = true)
    {s : ℝ} (hs0 : (start.val : ℝ) ≤ s) (hs1 : s ≤ finish.val) :
    ∃ c ∈ cs, (c.s0.val : ℝ) ≤ s ∧ s ≤ c.s1.val := by
  rcases cs with _ | ⟨c, cs⟩
  · simp [chainOK] at h
  simp only [chainOK, Bool.and_eq_true] at h
  rcases chainFrom_sound hs1 cs _ h.2 with h' | ⟨c', hc', h'⟩
  · exact ⟨c, List.mem_cons.mpr (Or.inl rfl), (cast_le h.1).trans hs0, h'⟩
  · exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-- **A checked core bounds the total width.** At a cutoff of `[start, finish]` where
`s + H_2 < 1` and `2 s + H_1 < 1`, every support of nonzero labels satisfying the width facts
has total width, zero included, at most the benchmark. -/
theorem core_sound {st : Setting} {start finish : NQ} {K : CoreCert}
    (hK : coreOK st start finish K = true) {s : ℝ} (hs0 : (start.val : ℝ) ≤ s)
    (hs1 : s ≤ finish.val) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1) {E : Finset ℕ} (hE : ∀ r ∈ E, 0 < r ∧ r < st.order)
    {m y : ℕ → ℝ} (hf : Facts st K.target K.support s E m y) :
    m 0 + ∑ r ∈ E, m r ≤ st.bench.val s := by
  simp only [coreOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hK
  obtain ⟨⟨⟨-, hlen⟩, hcases⟩, hcover⟩ := hK
  let l := (eligible st.order K.target K.support).filter fun r => decide (r ∈ E)
  have hsingle : ∀ r ∈ E, inMultiple st.order K.support 2 (comp st.order K.target r) = false := by
    intro r hr
    by_contra hin
    have h := hf.tail [r] (by simpa using hr) 2 (by norm_num) hlen
      (by simpa using Bool.not_eq_false _ |>.mp hin)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    linarith [hf.height_le hr]
  have hmem : ∀ r, r ∈ l ↔ r ∈ E := by
    intro r
    simp only [l, eligible, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
      Bool.not_eq_true']
    constructor
    · exact fun h => h.2
    · intro hr
      obtain ⟨h0, he⟩ := hE r hr
      exact ⟨⟨⟨h0, by omega⟩, hsingle r hr⟩, hr⟩
  have hpair : pairFree st.order K.target K.support l = true := by
    simp only [pairFree, List.all_eq_true, Bool.not_eq_true']
    intro r hr t ht
    by_contra hin
    have hr' := (hmem r).mp hr
    have ht' := (hmem t).mp ht
    have h := hf.tail [r, t] (by simp [hr', ht']) 1 le_rfl (by omega)
      (by simpa using Bool.not_eq_false _ |>.mp hin)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    linarith [hf.height_le hr', hf.height_le ht']
  have hsub : l ∈ (eligible st.order K.target K.support).sublists.filter
      (pairFree st.order K.target K.support) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, hpair⟩
  obtain ⟨cs, hcs, hcov⟩ := List.any_eq_true.mp (hcover l hsub)
  obtain ⟨hcells, hchain⟩ := hcases cs hcs
  obtain ⟨c, hc, hcs0, hcs1⟩ := chainOK_sound hchain hs0 hs1
  have hcovc := List.all_eq_true.mp hcov c hc
  simp only [Cell.covers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcovc
  obtain ⟨⟨hlab, hex⟩, hword⟩ := hcovc
  refine cell_sound (hcells c hc) hcs0 hcs1 (fun h => lt_irrefl 0 (hE 0 h).1)
    (fun r hr => hlab r ((hmem r).mpr hr)) (fun hx r hr => (hmem r).mp ?_) ?_ hf
  · simp only [hx, Bool.not_true, Bool.false_or, List.all_eq_true, List.contains_iff_mem] at hex
    exact hex r hr
  rcases hrow : c.row with _ | w
  · trivial
  · simp only [hrow, List.all_eq_true, List.contains_iff_mem] at hword
    exact fun r hr => (hmem r).mp (hword r hr)

end Erdos361.Certificates.MovingWidths
