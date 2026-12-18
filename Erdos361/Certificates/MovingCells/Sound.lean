module

public import Erdos361.Certificates.MovingCells.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the moving-cutoff dual cells -/

@[expose] public section

namespace Erdos361.Certificates.MovingCells

/-- `count` counts copies. -/
theorem count_eq (x : ℕ) (l : List ℕ) : count x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [count, cond_beq, List.count_cons, ih]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]

/-- The signed coefficient of column `i` in a row. -/
noncomputable def coeff (r : Row) (i : ℕ) : ℝ := (r.pos.count i : ℝ) - r.neg.count i

/-- The bilinear interpolation of a row's corner costs, at the fractions `θ` of the cutoff
interval and `φ` of the scale interval. -/
noncomputable def Row.cost (r : Row) (θ φ : ℝ) : ℝ :=
  (1 - θ) * ((1 - φ) * (r.cost00.val : ℝ) + φ * r.cost01.val) +
    θ * ((1 - φ) * (r.cost10.val : ℝ) + φ * r.cost11.val)

/-- The fraction of the way from `lo` to `hi` at `x`, and `0` when the interval is a point. -/
noncomputable def position (lo hi x : ℝ) : ℝ :=
  if hi - lo = 0 then 0 else (x - lo) / (hi - lo)

/-- The position of a point of `[lo, hi]` lies in `[0, 1]` and interpolates it. -/
theorem position_spec {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    0 ≤ position lo hi x ∧ position lo hi x ≤ 1 ∧
      (1 - position lo hi x) * lo + position lo hi x * hi = x := by
  unfold position
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one, by linarith⟩
  · have hpos : 0 < hi - lo := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp
    ring

/-- The real value of a kernel sum over rows. -/
theorem cast_foldr_nq (f : Row → NQ) : ∀ rs : List Row,
    ((rs.foldr (fun r acc => NQ.add (f r) acc) (NQ.ofNat 0)).val : ℝ) =
      (rs.map fun r => ((f r).val : ℝ)).sum
  | [] => by simp [NQ.val_ofNat]
  | r :: rs => by simp [NQ.val_add, cast_foldr_nq f rs]

/-- The real value of a signed kernel sum over rows. -/
theorem cast_foldr_sq (f : Row → SQ) : ∀ rs : List Row,
    ((rs.foldr (fun r acc => SQ.add (f r) acc) (SQ.ofNat 0)).val : ℝ) =
      (rs.map fun r => ((f r).val : ℝ)).sum
  | [] => by simp [SQ.val_ofNat]
  | r :: rs => by simp [SQ.val_add, cast_foldr_sq f rs]

/-- The real value of the load from one sign of the row coefficients. -/
theorem cast_loads (indices : Row → List ℕ) (c : Cell) (i : ℕ) :
    ((loads indices c i).val : ℝ) =
      (c.rows.map fun r => (r.weight.val : ℝ) * ((indices r).count i : ℝ)).sum := by
  unfold loads
  rw [cast_foldr_nq]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [NQ.val_nsmul, count_eq, Rat.cast_mul, Rat.cast_natCast, mul_comm]

/-- The real value of a weighted corner cost. -/
theorem cast_costs (corner : Row → SQ) (c : Cell) :
    ((costs corner c).val : ℝ) =
      (c.rows.map fun r => (r.weight.val : ℝ) * (corner r).val).sum := by
  unfold costs
  rw [cast_foldr_sq]
  simp only [SQ.val_mul, SQ.val_ofNQ, Rat.cast_mul]

/-- The weighted interpolated cost is the interpolation of the weighted corner costs. -/
theorem weighted_cost (θ φ : ℝ) : ∀ rs : List Row,
    (rs.map fun r => (r.weight.val : ℝ) * r.cost θ φ).sum =
      (1 - θ) * ((1 - φ) * (rs.map fun r => (r.weight.val : ℝ) * r.cost00.val).sum +
        φ * (rs.map fun r => (r.weight.val : ℝ) * r.cost01.val).sum) +
      θ * ((1 - φ) * (rs.map fun r => (r.weight.val : ℝ) * r.cost10.val).sum +
        φ * (rs.map fun r => (r.weight.val : ℝ) * r.cost11.val).sum)
  | [] => by simp
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons]
    rw [weighted_cost θ φ rs]
    unfold Row.cost
    ring

/-- The signed load is the difference of the two sign loads. -/
theorem cast_load_sub (rs : List Row) (i : ℕ) :
    (rs.map fun r => (r.weight.val : ℝ) * coeff r i).sum =
      (rs.map fun r => (r.weight.val : ℝ) * (r.pos.count i : ℝ)).sum -
      (rs.map fun r => (r.weight.val : ℝ) * (r.neg.count i : ℝ)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold coeff
    ring

/-- The real benchmark at a cutoff. -/
theorem cast_bench (c : Cell) (s : NQ) :
    ((bench c s).val : ℝ) = c.slope.val * s.val + c.intercept.val := by
  simp [bench, SQ.val_add, SQ.val_mul, SQ.val_ofNQ]

/-- A kernel comparison also holds between the real values. -/
theorem cast_le {a b : NQ} (h : NQ.le a b = true) : (a.val : ℝ) ≤ b.val := by
  exact_mod_cast (NQ.le_iff a b).mp h

/-- A signed kernel comparison also holds between the real values. -/
theorem cast_sle {a b : SQ} (h : SQ.le a b = true) : (a.val : ℝ) ≤ b.val := by
  exact_mod_cast (SQ.le_iff a b).mp h

/-- **Soundness.** A checked cell bounds nonnegative masses that satisfy its rows at the
interpolated costs by the benchmark at the interpolated cutoff. -/
theorem cell_sound {c : Cell} (hc : cellOK c = true) {θ φ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hrows : ∀ r ∈ c.rows, ∑ i ∈ Finset.range c.bins, coeff r i * m i ≤ r.cost θ φ) :
    ∑ i ∈ Finset.range c.bins, m i ≤
      (c.slope.val : ℝ) * ((1 - θ) * c.s0.val + θ * c.s1.val) + c.intercept.val := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hloads, h00⟩, h01⟩, h10⟩, h11⟩, -⟩ := hc
  have hweights : ∀ r ∈ c.rows, 0 ≤ (r.weight.val : ℝ) :=
    fun r _ => by exact_mod_cast NQ.val_nonneg r.weight
  have hsum := sum_le_of_dual c.rows c.bins (fun r => (r.weight.val : ℝ)) coeff
    (fun r => r.cost θ φ) m hm hweights hrows (fun i hi => by
      have h := hloads i hi
      rw [NQ.val_add, NQ.val_ofNat, Nat.cast_one] at h
      have h' : (1 : ℝ) + ((loads Row.neg c i).val : ℝ) ≤ (loads Row.pos c i).val := by
        exact_mod_cast h
      rw [cast_loads, cast_loads] at h'
      rw [cast_load_sub]
      linarith)
  rw [weighted_cost, ← cast_costs, ← cast_costs, ← cast_costs, ← cast_costs] at hsum
  have e00 := cast_sle h00
  have e01 := cast_sle h01
  have e10 := cast_sle h10
  have e11 := cast_sle h11
  rw [cast_bench] at e00 e01 e10 e11
  have hφ₁' : 0 ≤ 1 - φ := by linarith
  have hθ₁' : 0 ≤ 1 - θ := by linarith
  have hlo : (1 - φ) * ((costs Row.cost00 c).val : ℝ) + φ * (costs Row.cost01 c).val ≤
      c.slope.val * c.s0.val + c.intercept.val := by
    nlinarith [mul_le_mul_of_nonneg_left e00 hφ₁', mul_le_mul_of_nonneg_left e01 hφ₀]
  have hhi : (1 - φ) * ((costs Row.cost10 c).val : ℝ) + φ * (costs Row.cost11 c).val ≤
      c.slope.val * c.s1.val + c.intercept.val := by
    nlinarith [mul_le_mul_of_nonneg_left e10 hφ₁', mul_le_mul_of_nonneg_left e11 hφ₀]
  nlinarith [mul_le_mul_of_nonneg_left hlo hθ₁', mul_le_mul_of_nonneg_left hhi hθ₀]

/-- The columns of a checked cell reach its least scale. -/
theorem cellOK_reach {c : Cell} (hc : cellOK c = true) :
    (c.s1.val : ℝ) ≤ ((c.bins : ℝ) + 1) * c.a0.val := by
  simp only [cellOK, Bool.and_eq_true] at hc
  have h := cast_le hc.2
  rw [NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Nat.cast_succ] at h
  exact h

/-- The maximum operation commutes with interpreting endpoints as reals. -/
theorem cast_max (a b : NQ) : ((NQ.max a b).val : ℝ) = max (a.val : ℝ) (b.val : ℝ) := by
  rw [NQ.val_max, Rat.cast_max]

/-- A checked scale cover gives a cell containing `(s, a)` for every cutoff of `[lo, hi]` and
every scale from the reach to the finish. -/
theorem scaleCover_sound {lo hi finish : NQ} {s a : ℝ} (hslo : (lo.val : ℝ) ≤ s)
    (hshi : s ≤ (hi.val : ℝ)) (hafin : a ≤ (finish.val : ℝ)) :
    ∀ (cs : List Cell) (reach : NQ), (reach.val : ℝ) ≤ a → (reach.val : ℝ) < finish.val →
      scaleCover lo hi finish cs reach = true →
      ∃ c ∈ cs, (c.s0.val : ℝ) ≤ s ∧ s ≤ c.s1.val ∧ (c.a0.val : ℝ) ≤ a ∧ a ≤ c.a1.val := by
  intro cs
  induction cs with
  | nil =>
    intro reach _ hreach h
    exact False.elim (hreach.not_ge (cast_le h))
  | cons c cs ih =>
    intro reach hra hreach hcov
    simp only [scaleCover, Bool.and_eq_true] at hcov
    obtain ⟨⟨⟨hlo, hhi⟩, hal⟩, hrest⟩ := hcov
    by_cases har : a ≤ (c.a1.val : ℝ)
    · exact ⟨c, by simp, (cast_le hlo).trans hslo, hshi.trans (cast_le hhi),
        (cast_le hal).trans hra, har⟩
    · have hstep : ((NQ.max reach c.a1).val : ℝ) ≤ a := by
        rw [cast_max]
        exact max_le hra (le_of_not_ge har)
      have hlt : ((NQ.max reach c.a1).val : ℝ) < finish.val := by
        rw [cast_max]
        exact max_lt hreach ((lt_of_not_ge har).trans_le hafin)
      obtain ⟨x, hx, hrest⟩ := ih _ hstep hlt hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, hrest⟩

/-- A checked slab gives a checked cell containing `(s, a)` for every cutoff of the slab and
every scale of `[start, stop]`. -/
theorem slabOK_sound {start stop : NQ} {slab : Slab} (h : slabOK start stop slab = true)
    {s a : ℝ} (hslo : (slab.lo.val : ℝ) ≤ s) (hshi : s ≤ (slab.hi.val : ℝ))
    (ha₀ : (start.val : ℝ) ≤ a) (ha₁ : a ≤ (stop.val : ℝ)) (hlt : (start.val : ℝ) < stop.val) :
    ∃ c ∈ slab.cells, cellOK c = true ∧ (c.s0.val : ℝ) ≤ s ∧ s ≤ c.s1.val ∧
      (c.a0.val : ℝ) ≤ a ∧ a ≤ c.a1.val := by
  simp only [slabOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨c, hc, hrest⟩ := scaleCover_sound hslo hshi ha₁ slab.cells start ha₀ hlt h.2
  exact ⟨c, hc, h.1 c hc, hrest⟩

/-- Checked cutoff intervals give an interval containing every cutoff from the reach to the
finish. -/
theorem cutoffCover_sound {finish : NQ} {s : ℝ} (hs : s ≤ (finish.val : ℝ)) :
    ∀ (is : List (NQ × NQ)) (reach : NQ), (reach.val : ℝ) ≤ s →
      (reach.val : ℝ) < finish.val → cutoffCover finish is reach = true →
      ∃ i ∈ is, (i.1.val : ℝ) ≤ s ∧ s ≤ i.2.val := by
  intro is
  induction is with
  | nil =>
    intro reach _ hreach h
    exact False.elim (hreach.not_ge (cast_le h))
  | cons i is ih =>
    intro reach hreach hreachmax hcover
    simp only [cutoffCover, Bool.and_eq_true] at hcover
    obtain ⟨hlo, hcover⟩ := hcover
    by_cases hhi : s ≤ (i.2.val : ℝ)
    · exact ⟨i, by simp, (cast_le hlo).trans hreach, hhi⟩
    · have hnext : ((NQ.max reach i.2).val : ℝ) ≤ s := by
        rw [cast_max]
        exact max_le hreach (le_of_not_ge hhi)
      have hnextmax : ((NQ.max reach i.2).val : ℝ) < finish.val := by
        rw [cast_max]
        exact max_lt hreachmax ((lt_of_not_ge hhi).trans_le hs)
      obtain ⟨x, hx, hxs⟩ := ih _ hnext hnextmax hcover
      exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩

end Erdos361.Certificates.MovingCells
