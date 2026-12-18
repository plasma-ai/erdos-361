module

public import Erdos361.Certificates.Row20Joint.Checker
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the joint certificates for Row 20 -/

@[expose] public section

namespace Erdos361.Row20.Joint

open Erdos361.Certificates

/-- The real value of a kernel sum of row quantities. -/
theorem cast_sum (f : Row → NQ) : ∀ rs : List Row,
    ((sum f rs).val : ℝ) = (rs.map (fun r => ((f r).val : ℝ))).sum
  | [] => by simp [sum, NQ.val_ofNat]
  | r :: rs => by simp [sum, NQ.val_add, cast_sum]

/-- The signed coefficient of a window in a row. -/
noncomputable def coeff (r : Row) (i : ℕ) : ℝ := (r.pos.count i : ℝ) - r.neg.count i

/-- The affine interpolant of the two endpoint costs, with `θ` measured from the left. -/
noncomputable def cost (θ : ℝ) (r : Row) : ℝ :=
  (1 - θ) * (r.costLo.val : ℝ) + θ * (r.costHi.val : ℝ)

/-- A certificate applies to masses satisfying its rows at the interpolated costs. -/
def RowsHold (c : Cell) (θ : ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ r ∈ c.rows, ∑ i ∈ Finset.range c.bins, coeff r i * m i ≤ cost θ r

/-- The real value of the load from one sign of the row coefficients. -/
theorem cast_loads (indices : Row → List ℕ) (c : Cell) (i : ℕ) :
    ((loads indices c i).val : ℝ) =
      (c.rows.map fun r => (r.weight.val : ℝ) * ((indices r).count i : ℝ)).sum := by
  unfold loads
  rw [cast_sum]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [NQ.val_nsmul, Dense.Kernel.count_eq, Rat.cast_mul, Rat.cast_natCast, mul_comm]

/-- The real value of a kernel weighted cost. -/
theorem cast_costs (endpoint : Row → NQ) (c : Cell) :
    ((costs endpoint c).val : ℝ) =
      (c.rows.map fun r => (r.weight.val : ℝ) * (endpoint r).val).sum := by
  rw [costs, cast_sum]
  simp only [NQ.val_mul, Rat.cast_mul]

/-- Weighted interpolated costs are the interpolation of the two weighted endpoint costs. -/
theorem weighted_cost (θ : ℝ) : ∀ rs : List Row,
    (rs.map fun r => (r.weight.val : ℝ) * cost θ r).sum =
      (1 - θ) * (rs.map fun r => (r.weight.val : ℝ) * (r.costLo.val : ℝ)).sum +
      θ * (rs.map fun r => (r.weight.val : ℝ) * (r.costHi.val : ℝ)).sum
  | [] => by simp
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons]
    rw [weighted_cost θ rs]
    unfold cost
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

/-- The real value of the sampling cutoff. -/
theorem cast_sampling (c : Cell) : ((sampling c).val : ℝ) =
    if c.fixed then (921 / 3080 : ℝ) else c.sHi.val := by
  cases h : c.fixed <;> norm_num [sampling, h, NQ.val_ofFrac]

/-- The last column reaches the minimum scale at every point of the cell. -/
theorem sampled_le_bins {c : Cell} (hc : cellOK c = true) :
    ((sampling c).val : ℝ) ≤ (c.bins + 1 : ℕ) * (c.aLo.val : ℝ) := by
  simp only [cellOK, Bool.and_eq_true, NQ.le_iff, NQ.val_nsmul] at hc
  exact_mod_cast hc.2

/-- A checked cell bounds any row-satisfying masses by its recorded budget. -/
theorem cell_sound {c : Cell} (hc : cellOK c = true) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i) (hrows : RowsHold c θ m) :
    ∑ i ∈ Finset.range c.bins, m i ≤ (budget c).val := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, List.mem_range] at hc
  obtain ⟨⟨⟨hloads, hlo⟩, hhi⟩, -⟩ := hc
  have hweights : ∀ r ∈ c.rows, 0 ≤ (r.weight.val : ℝ) :=
    fun r _ => by exact_mod_cast NQ.val_nonneg r.weight
  have hsum := sum_le_of_dual c.rows c.bins (fun r => (r.weight.val : ℝ)) coeff (cost θ) m
    hm hweights hrows (fun i hi => by
      have h := hloads i hi
      rw [NQ.val_add, NQ.val_ofNat, Nat.cast_one] at h
      have h' : (1 : ℝ) + ((loads Row.neg c i).val : ℝ) ≤ (loads Row.pos c i).val := by
        exact_mod_cast h
      rw [cast_loads, cast_loads] at h'
      rw [cast_load_sub]
      linarith)
  rw [weighted_cost, ← cast_costs, ← cast_costs] at hsum
  have hlo' : ((costs Row.costLo c).val : ℝ) ≤ (budget c).val := by exact_mod_cast hlo
  have hhi' : ((costs Row.costHi c).val : ℝ) ≤ (budget c).val := by exact_mod_cast hhi
  have h₁ := mul_le_mul_of_nonneg_left hlo' (sub_nonneg.mpr hθ₁)
  have h₂ := mul_le_mul_of_nonneg_left hhi' hθ₀
  nlinarith

/-- A kernel interval comparison also holds between the real endpoints. -/
theorem cast_le {a b : NQ} (h : NQ.le a b = true) : (a.val : ℝ) ≤ b.val := by
  exact_mod_cast (NQ.le_iff a b).mp h

/-- The maximum operation commutes with interpreting endpoints as reals. -/
theorem cast_max (a b : NQ) : ((NQ.max a b).val : ℝ) = max (a.val : ℝ) (b.val : ℝ) := by
  rw [NQ.val_max, Rat.cast_max]

/-- Every selected cell belongs to the input list of checked cells. -/
theorem Slab.mem_of_select {slab : Slab} {cells : List Cell} {c : Cell}
    (hc : c ∈ slab.select cells) : c ∈ cells := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hc
  exact List.mem_of_getElem? hi

/-- The checked overlapping intervals give a cell at every scale of a slab. -/
theorem scaleCover_sound {lo hi finish : NQ} {s a : ℝ} (hslo : (lo.val : ℝ) ≤ s)
    (hshi : s ≤ (hi.val : ℝ)) (hafin : a ≤ (finish.val : ℝ)) :
    ∀ (cs : List Cell) (reach : NQ), (reach.val : ℝ) ≤ a →
      (reach.val : ℝ) < finish.val → scaleCover lo hi finish cs reach = true →
      ∃ c ∈ cs, (c.sLo.val : ℝ) ≤ s ∧ s ≤ c.sHi.val ∧
        (c.aLo.val : ℝ) ≤ a ∧ a ≤ c.aHi.val := by
  intro cs
  induction cs with
  | nil =>
    intro reach _ hreach h
    exact False.elim (hreach.not_ge (cast_le h))
  | cons c cs ih =>
    intro reach hra hreach hcov
    simp only [scaleCover, Bool.and_eq_true] at hcov
    obtain ⟨⟨⟨hlo, hhi⟩, hal⟩, hrest⟩ := hcov
    by_cases har : a ≤ (c.aHi.val : ℝ)
    · exact ⟨c, by simp, (cast_le hlo).trans hslo, hshi.trans (cast_le hhi),
        (cast_le hal).trans hra, har⟩
    · have hstep : ((NQ.max reach c.aHi).val : ℝ) ≤ a := by
        rw [cast_max]
        exact max_le hra (le_of_not_ge har)
      have hlt : ((NQ.max reach c.aHi).val : ℝ) < finish.val := by
        rw [cast_max]
        exact max_lt hreach ((lt_of_not_ge har).trans_le hafin)
      obtain ⟨x, hx, hrest⟩ := ih _ hstep hlt hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, hrest⟩

/-- The checked slab union covers every cutoff in the row. -/
theorem cutoffCover_sound {s : ℝ} (hs : s ≤ 3 / 10) :
    ∀ (slabs : List Slab) (reach : NQ), (reach.val : ℝ) ≤ s →
      (reach.val : ℝ) < 3 / 10 → cutoffCover slabs reach = true →
      ∃ slab ∈ slabs, (slab.lo.val : ℝ) ≤ s ∧ s ≤ slab.hi.val := by
  intro slabs
  induction slabs with
  | nil =>
    intro reach _ hreach h
    have top := cast_le h
    norm_num [NQ.val_ofFrac] at top
    linarith
  | cons slab slabs ih =>
    intro reach hreach hreachmax hcover
    simp only [cutoffCover, Bool.and_eq_true] at hcover
    obtain ⟨hlo, hcover⟩ := hcover
    by_cases hhi : s ≤ (slab.hi.val : ℝ)
    · exact ⟨slab, by simp, (cast_le hlo).trans hreach, hhi⟩
    · have hnext : ((NQ.max reach slab.hi).val : ℝ) ≤ s := by
        rw [cast_max]
        exact max_le hreach (le_of_not_ge hhi)
      have hnextmax : ((NQ.max reach slab.hi).val : ℝ) < 3 / 10 := by
        rw [cast_max]
        exact max_lt hreachmax ((lt_of_not_ge hhi).trans_le hs)
      obtain ⟨x, hx, hxs⟩ := ih _ hnext hnextmax hcover
      exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩

end Erdos361.Row20.Joint
