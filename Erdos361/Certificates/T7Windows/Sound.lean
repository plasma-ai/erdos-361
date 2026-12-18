module

public import Erdos361.Certificates.T7Windows.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the window-LP cell checker

`cell_sound`: if `cellOK c`, every scale `a` of the cell and nonnegative masses that satisfy the
rows of `Row.Holds` give `m 0 + m 2 + ∑_{i ≤ M} m (i + 3) ≤ 1/12`. Write `a = θ lo + (1 - θ) hi`.
Every gate is affine in `a`, so it holds at `a` when it holds at both ends. Every right side is
convex in `a`: a positive part of an affine term, a multiple of `a`, or `P_Lev` of a positive
affine height (`T7.convexOn_levPrefix`). So the weighted rows give at most
`θ f(lo) + (1 - θ) f(hi) ≤ 1/12`, where `f` is the weighted right sides that the checker
evaluates exactly at each end. `chain_sound` finds the cell of a chain that contains a scale.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

open Kernel

/-! ### Kernel values -/

private theorem le_real {x y : NQ} (h : NQ.le x y = true) : (x.val : ℝ) ≤ y.val :=
  Rat.cast_le.mpr ((NQ.le_iff _ _).mp h)

private theorem lt_real {x y : NQ} (h : NQ.lt x y = true) : (x.val : ℝ) < y.val :=
  Rat.cast_lt.mpr ((NQ.lt_iff _ _).mp h)

private theorem val_offset (c : Cell) (a : NQ) : ((offset c a).val : ℝ) = c.offset a.val := by
  simp [offset, Cell.offset, NQ.val_add, NQ.val_mul]

private theorem val_height (c : Cell) (a : NQ) (v : ℕ) :
    ((height c a v).val : ℝ) = max (c.height a.val v) 0 := by
  simp [height, Cell.height, NQ.val_tsub, NQ.val_nsmul, ← val_offset]

/-- A checked nonnegative height is the height. -/
private theorem height_of_nonneg {c : Cell} {a : NQ} {v : ℕ} (h : nonneg c a v = true) :
    0 ≤ c.height a.val v ∧ ((height c a v).val : ℝ) = c.height a.val v := by
  have h' := le_real h
  rw [NQ.val_nsmul, val_offset] at h'
  push_cast at h'
  have hh : 0 ≤ c.height a.val v := by unfold Cell.height; linarith
  exact ⟨hh, by rw [val_height, max_eq_left hh]⟩

/-- The checked Lev index gives the Lev bound. -/
theorem val_levQ {t C : NQ} (ht : 0 < (t.val : ℝ)) (hk : levIndexOK t C = true) :
    ((levQ t C).val : ℝ) = T7.levBound t.val C.val := by
  rw [levIndexOK, Bool.and_eq_true] at hk
  have h₁ := le_real hk.1
  have h₂ := lt_real hk.2
  rw [NQ.val_nsmul] at h₁ h₂
  push_cast at h₁ h₂
  have hC : (0 : ℝ) ≤ C.val := by exact_mod_cast NQ.val_nonneg C
  have hfloor : ⌊(C.val : ℝ) / t.val⌋₊ = levIndex t C := by
    rw [Nat.floor_eq_iff (div_nonneg hC ht.le)]
    exact ⟨(le_div_iff₀ ht).mpr h₁, (div_lt_iff₀ ht).mpr h₂⟩
  have hq : (C.val : ℝ) / (levIndex t C + 1) < t.val :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hq₀ : (0 : ℝ) ≤ C.val / (levIndex t C + 1) := by positivity
  unfold T7.levBound
  rw [hfloor, levQ, NQ.val_divNat, NQ.val_tsub, NQ.val_nsmul, NQ.val_divNat]
  push_cast
  rw [max_eq_left (by linarith)]
  ring

/-- The checked Lev indices give `P_Lev`. -/
theorem val_plevQ {t : NQ} (ht : 0 < (t.val : ℝ)) (hok : plevOK t = true) :
    ((plevQ t).val : ℝ) = T7.levPrefix (7 / 20) (7 / 20) (2 / 15) t.val := by
  simp only [plevOK, Bool.and_eq_true] at hok
  obtain ⟨⟨h₁, h₈⟩, h₁₃⟩ := hok
  have e₁ : ((NQ.ofNat 1).val : ℝ) = 1 := by simp [NQ.val_ofNat]
  have e₈ : ((⟨7, 19⟩ : NQ).val : ℝ) = 7 / 20 := by norm_num [NQ.val, NQ.den]
  have e₁₃ : ((⟨2, 14⟩ : NQ).val : ℝ) = 2 / 15 := by norm_num [NQ.val, NQ.den]
  simp only [plevQ, NQ.val_max, NQ.val_divNat, Rat.cast_max, Rat.cast_div, Rat.cast_natCast]
  rw [val_levQ ht h₁, val_levQ ht h₈, val_levQ ht h₁₃, e₁, e₈, e₁₃]
  norm_num [T7.levPrefix]

/-! ### Mixing the ends -/

/-- A scale of a cell is a mixture of its ends. -/
theorem exists_mix {lo hi a : ℝ} (hlo : lo ≤ a) (hhi : a ≤ hi) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ a = θ * lo + (1 - θ) * hi := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with h | h
  · exact ⟨1, zero_le_one, le_rfl, by subst h; linarith⟩
  · refine ⟨(hi - a) / (hi - lo), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    field_simp
    ring

/-- Inequalities at both ends give the mixed inequality. -/
private theorem mix_le {θ x₀ x₁ y₀ y₁ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (h₀ : x₀ ≤ y₀)
    (h₁ : x₁ ≤ y₁) : θ * x₀ + (1 - θ) * x₁ ≤ θ * y₀ + (1 - θ) * y₁ := by
  nlinarith

/-- The positive part is convex. -/
private theorem max_mix {θ x y : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    max (θ * x + (1 - θ) * y) 0 ≤ θ * max x 0 + (1 - θ) * max y 0 := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left x 0) hθ₀
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left y 0) (sub_nonneg.mpr hθ₁)
  have h₃ := mul_nonneg hθ₀ (le_max_right x 0)
  have h₄ := mul_nonneg (sub_nonneg.mpr hθ₁) (le_max_right y 0)
  exact max_le (by linarith) (by linarith)

/-- The offset is affine. -/
private theorem offset_mix (c : Cell) (θ lo hi : ℝ) :
    c.offset (θ * lo + (1 - θ) * hi) = θ * c.offset lo + (1 - θ) * c.offset hi := by
  unfold Cell.offset
  ring

/-- Heights are affine. -/
private theorem height_mix (c : Cell) (θ lo hi : ℝ) (v : ℕ) :
    c.height (θ * lo + (1 - θ) * hi) v = θ * c.height lo v + (1 - θ) * c.height hi v := by
  unfold Cell.height Cell.offset
  ring

/-! ### Interval sums -/

/-- The sum of the masses of a list of intervals of variables. -/
noncomputable def ivSum (m : ℕ → ℝ) (L : List (ℕ × ℕ)) : ℝ := (L.map fun iv => run m iv.1 iv.2).sum

/-- The number of intervals that contain `t`. -/
private theorem hits_cons (t : ℕ) (iv : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    (hits t (iv :: L) : ℝ) = (if iv.1 ≤ t ∧ t < iv.1 + iv.2 then 1 else 0) + hits t L := by
  rw [hits]
  by_cases h : iv.1 ≤ t ∧ t < iv.1 + iv.2
  · have hb : (Nat.ble iv.1 t && Nat.blt t (Nat.add iv.1 iv.2)) = true := by
      simp [Nat.ble_eq, Nat.blt_eq, h.1, h.2]
    simp only [hb, Bool.cond_true, h, and_self, ite_true]
    push_cast
    ring
  · have hb : (Nat.ble iv.1 t && Nat.blt t (Nat.add iv.1 iv.2)) = false :=
      Bool.eq_false_iff.mpr fun hb => h (by simpa [Nat.ble_eq, Nat.blt_eq] using hb)
    simp only [hb, Bool.cond_false, h, ite_false, zero_add]

/-- Weighting the variables by their hit counts sums the intervals. -/
private theorem sum_hits {N : ℕ} {L : List (ℕ × ℕ)} (hL : ∀ iv ∈ L, iv.1 + iv.2 ≤ N)
    (m : ℕ → ℝ) : ∑ t ∈ Finset.range N, (hits t L : ℝ) * m t = ivSum m L := by
  induction L with
  | nil => simp [hits, ivSum]
  | cons iv L ih =>
    have hiv := hL iv List.mem_cons_self
    have hone : ∑ t ∈ Finset.range N, (if iv.1 ≤ t ∧ t < iv.1 + iv.2 then (1 : ℝ) else 0) * m t =
        run m iv.1 iv.2 := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilter : (Finset.range N).filter (fun t => iv.1 ≤ t ∧ t < iv.1 + iv.2) =
          Finset.Ico iv.1 (iv.1 + iv.2) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, run]
    simp only [hits_cons, add_mul, Finset.sum_add_distrib, hone,
      ih fun iv' h => hL iv' (List.mem_cons_of_mem _ h), ivSum, List.map_cons, List.sum_cons]

/-- The interval sums of a row's two sides. -/
private theorem ivSum_pair (m : ℕ → ℝ) (x y : ℕ) :
    ivSum m [(x, 1), (y, 1)] = m x + m y := by
  simp [ivSum, run]

/-! ### Rows -/

/-- The cap gate of a class at one end `x` of a cell with left end `lo`. -/
private def CapEnd (lo x u v : ℝ) : Cap → Prop
  | .trunc j => j < 8 ∧ capScale j ≤ lo ∧ u + v ≤ capCeiling j + 3 * x / 2
  | .full7 => True

private theorem capEnd_of_capOK {lo x uq vq : NQ} {u v : ℝ} {cap : Cap}
    (h : capOK lo x uq vq cap = true) (hu : (uq.val : ℝ) = u) (hv : (vq.val : ℝ) = v) :
    CapEnd lo.val x.val u v cap := by
  cases cap with
  | full7 => trivial
  | trunc j =>
    simp only [capOK, Bool.and_eq_true] at h
    obtain ⟨⟨hj, hl⟩, hC⟩ := h
    have e := le_real hC
    simp only [NQ.val_add, NQ.val_divNat, NQ.val_nsmul, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, Rat.cast_natCast, hu, hv] at e
    exact ⟨by simpa [Nat.blt_eq] using hj, le_real hl,
      by unfold capCeiling; push_cast at e; linarith⟩

private theorem capGate_mix {θ lo hi a u₀ u₁ v₀ v₁ : ℝ} {cap : Cap} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : a = θ * lo + (1 - θ) * hi) (hloa : lo ≤ a) (h₀ : CapEnd lo lo u₀ v₀ cap)
    (h₁ : CapEnd lo hi u₁ v₁ cap) :
    cap.Gate a (θ * u₀ + (1 - θ) * u₁) (θ * v₀ + (1 - θ) * v₁) := by
  cases cap with
  | full7 => trivial
  | trunc j =>
    obtain ⟨hj, hl, e₀⟩ := h₀
    obtain ⟨-, -, e₁⟩ := h₁
    refine ⟨hj, hl.trans hloa, ?_⟩
    have := mix_le hθ₀ hθ₁ e₀ e₁
    subst ha
    linarith

/-- The gates of a pair row at one end. -/
private theorem pair_end {c : Cell} {x : NQ} {i j : ℕ} {cap : Cap}
    (h : gateOK c x (.pair i j cap) = true) :
    0 ≤ c.height x.val i ∧ 0 ≤ c.height x.val j ∧
      2 * (c.height x.val i + c.height x.val j) ≤ 1 + x.val ∧
      CapEnd c.lo.val x.val (c.height x.val i) (c.height x.val j) cap := by
  simp only [gateOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hi, hj⟩, hb⟩, hc⟩ := h
  obtain ⟨hi₀, hi₁⟩ := height_of_nonneg hi
  obtain ⟨hj₀, hj₁⟩ := height_of_nonneg hj
  have e := le_real hb
  simp only [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast, hi₁, hj₁] at e
  push_cast at e
  exact ⟨hi₀, hj₀, e, capEnd_of_capOK hc hi₁ hj₁⟩

/-- The gates of a top pair row at one end. -/
private theorem pairTop_end {c : Cell} {x : NQ} {i : ℕ} {cap : Cap}
    (h : gateOK c x (.pairTop i cap) = true) :
    0 ≤ c.height x.val i ∧ 2 * (c.height x.val i + 23 / 60) ≤ 1 + x.val ∧
      CapEnd c.lo.val x.val (c.height x.val i) (23 / 60) cap := by
  simp only [gateOK, Bool.and_eq_true] at h
  obtain ⟨⟨hi, hb⟩, hc⟩ := h
  obtain ⟨hi₀, hi₁⟩ := height_of_nonneg hi
  have hs : ((cutoff.val : ℚ) : ℝ) = 23 / 60 := by norm_num [cutoff, NQ.val, NQ.den]
  have e := le_real hb
  simp only [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast, hi₁, hs] at e
  push_cast at e
  exact ⟨hi₀, e, capEnd_of_capOK hc hi₁ hs⟩

/-- The gates of a block row at one end. -/
private theorem blk_end {c : Cell} {x : NQ} {k p q j : ℕ}
    (h : gateOK c x (.blk k p q j) = true) :
    2 ≤ k ∧ ¬ 13 ∣ k ∧ 0 ≤ c.height x.val p ∧ 0 ≤ c.height x.val q ∧
      2 * (c.height x.val p + c.height x.val q) ≤ 1 + k * x.val ∧ j < 8 ∧
      capScale j ≤ c.lo.val ∧
      c.height x.val p + c.height x.val q ≤ capCeiling j + 3 * (k * x.val) / 2 := by
  simp only [gateOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, h13⟩, hp⟩, hq⟩, hb⟩, hj⟩, hl⟩, hC⟩ := h
  obtain ⟨hp₀, hp₁⟩ := height_of_nonneg hp
  obtain ⟨hq₀, hq₁⟩ := height_of_nonneg hq
  have e := le_real hb
  have e' := le_real hC
  simp only [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat, NQ.val_divNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_div, Rat.cast_natCast, hp₁, hq₁, Nat.mul_eq] at e e'
  push_cast at e e'
  refine ⟨Nat.le_of_ble_eq_true hk, fun hdvd => ?_, hp₀, hq₀, e, by simpa [Nat.blt_eq] using hj,
    le_real hl, by unfold capCeiling; linarith⟩
  rw [show Nat.mod k 13 = 0 from Nat.mod_eq_zero_of_dvd hdvd] at h13
  exact Bool.false_ne_true h13.symm

/-- The right side of a shell row at one end. -/
private theorem val_rhs_shell (c : Cell) (x : NQ) :
    ((rhsQ c x .shell).val : ℝ) = max (23 / 60 - c.offset x.val) 0 := by
  have hs : ((cutoff.val : ℚ) : ℝ) = 23 / 60 := by norm_num [cutoff, NQ.val, NQ.den]
  simp [rhsQ, NQ.val_tsub, hs, val_offset]

/-- The interval sum of a Lev or elementary prefix row. -/
private theorem ivSum_tail (m : ℕ → ℝ) (c : Cell) (k : ℕ) :
    ivSum m [(2, 1), (Nat.add k 3, Nat.sub (Nat.succ c.M) k)] =
      m 2 + run m (k + 3) (c.M + 1 - k) := by
  simp [ivSum, run]

/-- One row whose gates hold at both ends and which holds at the mixed scale `a` is at most
the mixture of its right sides at the ends. -/
private theorem row_sound {c : Cell} {r : Row} {θ a : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : a = θ * c.lo.val + (1 - θ) * c.hi.val) (hloa : (c.lo.val : ℝ) ≤ a)
    (hlo : gateOK c c.lo r = true) (hhi : gateOK c c.hi r = true) {m : ℕ → ℝ}
    (hr : r.Holds c a m) :
    ivSum m (plus c r) - ivSum m (minus r) ≤
      θ * (rhsQ c c.lo r).val + (1 - θ) * (rhsQ c c.hi r).val := by
  have hθ₁' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hoff : c.offset a = θ * c.offset c.lo.val + (1 - θ) * c.offset c.hi.val := by
    rw [ha]
    exact offset_mix c θ _ _
  have hh (v : ℕ) : c.height a v = θ * c.height c.lo.val v + (1 - θ) * c.height c.hi.val v := by
    rw [ha]
    exact height_mix c θ _ _ v
  cases r with
  | shell =>
    have h := hr
    simp only [Row.Holds, hoff] at h
    rw [val_rhs_shell, val_rhs_shell]
    simp only [plus, minus, ivSum, run, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Finset.sum_range_one, add_zero, sub_zero]
    refine h.trans (le_of_eq_of_le ?_ (max_mix hθ₀ hθ₁))
    congr 1
    ring
  | pos i =>
    have h : m (i + 3) ≤ max (c.height a (i + 1)) 0 := hr
    rw [hh] at h
    simp only [rhsQ, val_height]
    simp only [plus, minus, ivSum, run, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Finset.sum_range_one, add_zero, sub_zero, Nat.add_eq]
    exact h.trans (max_mix hθ₀ hθ₁)
  | posP k =>
    simp only [gateOK] at hlo
    have h := hr (Nat.le_of_ble_eq_true hlo)
    rw [hh] at h
    simp only [rhsQ, val_height, plus, minus, ivSum_tail]
    simp only [ivSum, List.map_nil, List.sum_nil, sub_zero]
    exact h.trans (max_mix hθ₀ hθ₁)
  | lev k =>
    simp only [gateOK, Bool.and_eq_true] at hlo hhi
    obtain ⟨⟨hk, hlt₀⟩, hok₀⟩ := hlo
    obtain ⟨⟨-, hlt₁⟩, hok₁⟩ := hhi
    have pos_end {x : NQ} (hlt : NQ.lt (NQ.nsmul k x) (offset c x) = true) :
        0 < c.height x.val k ∧ ((height c x k).val : ℝ) = c.height x.val k := by
      have e := lt_real hlt
      rw [NQ.val_nsmul, val_offset] at e
      push_cast at e
      have hp : 0 < c.height x.val k := by unfold Cell.height; linarith
      exact ⟨hp, by rw [val_height, max_eq_left hp.le]⟩
    obtain ⟨hp₀, he₀⟩ := pos_end hlt₀
    obtain ⟨hp₁, he₁⟩ := pos_end hlt₁
    have hpa : 0 < c.height a k := by
      rw [hh]
      nlinarith [mul_nonneg hθ₀ hp₀.le, mul_nonneg hθ₁' hp₁.le]
    have h := hr (Nat.le_of_ble_eq_true hk) hpa
    simp only [rhsQ, plus, minus, ivSum_tail]
    simp only [ivSum, List.map_nil, List.sum_nil, sub_zero]
    rw [val_plevQ (he₀ ▸ hp₀) hok₀, val_plevQ (he₁ ▸ hp₁) hok₁, he₀, he₁]
    refine h.trans ?_
    rw [hh]
    have hconv := (T7.convexOn_levPrefix (by norm_num : (0 : ℝ) ≤ 7 / 20)
      (by norm_num : (0 : ℝ) ≤ 7 / 20) (by norm_num : (0 : ℝ) ≤ 2 / 15)).2
      (Set.mem_Ioi.mpr hp₀) (Set.mem_Ioi.mpr hp₁) hθ₀ hθ₁' (by ring)
    simpa only [smul_eq_mul] using hconv
  | mono p =>
    simp only [gateOK] at hlo
    have h := hr (Nat.le_of_ble_eq_true hlo)
    simp only [rhsQ, plus, minus, ivSum, run, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Finset.sum_range_one, add_zero, NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero,
      mul_zero, Nat.add_eq]
    linarith
  | monoTop =>
    simp only [gateOK] at hlo hhi
    have hs : ((cutoff.val : ℚ) : ℝ) = 23 / 60 := by norm_num [cutoff, NQ.val, NQ.den]
    have e₀ := le_real hlo
    have e₁ := le_real hhi
    rw [val_offset, hs] at e₀ e₁
    have h := hr (by rw [hoff]; nlinarith [mul_le_mul_of_nonneg_left e₀ hθ₀,
      mul_le_mul_of_nonneg_left e₁ hθ₁'])
    simp only [rhsQ, plus, minus, ivSum, run, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Finset.sum_range_one, add_zero, NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero,
      mul_zero]
    linarith
  | pair i j cap =>
    obtain ⟨hi₀, hj₀, hb₀, hc₀⟩ := pair_end hlo
    obtain ⟨hi₁, hj₁, hb₁, hc₁⟩ := pair_end hhi
    have h := hr (by rw [hh]; nlinarith [mul_nonneg hθ₀ hi₀, mul_nonneg hθ₁' hi₁])
      (by rw [hh]; nlinarith [mul_nonneg hθ₀ hj₀, mul_nonneg hθ₁' hj₁])
      (by rw [hh, hh, ha]; nlinarith [mul_le_mul_of_nonneg_left hb₀ hθ₀,
        mul_le_mul_of_nonneg_left hb₁ hθ₁'])
      (by rw [hh, hh]; exact capGate_mix hθ₀ hθ₁ ha hloa hc₀ hc₁)
    simp only [plus, minus, Nat.add_eq, ivSum_pair]
    simp only [ivSum, List.map_nil, List.sum_nil, sub_zero]
    refine h.trans (le_of_eq ?_)
    cases cap <;> simp [rhsQ, Cap.rate, NQ.val_divNat, NQ.val_nsmul, ha] <;> ring
  | pairTop i cap =>
    obtain ⟨hi₀, hb₀, hc₀⟩ := pairTop_end hlo
    obtain ⟨hi₁, hb₁, hc₁⟩ := pairTop_end hhi
    have h := hr (by rw [hh]; nlinarith [mul_nonneg hθ₀ hi₀, mul_nonneg hθ₁' hi₁])
      (by rw [hh, ha]; nlinarith [mul_le_mul_of_nonneg_left hb₀ hθ₀,
        mul_le_mul_of_nonneg_left hb₁ hθ₁'])
      (by rw [hh, show (23 / 60 : ℝ) = θ * (23 / 60) + (1 - θ) * (23 / 60) by ring]
          exact capGate_mix hθ₀ hθ₁ ha hloa hc₀ hc₁)
    simp only [plus, minus, Nat.add_eq, ivSum_pair]
    simp only [ivSum, List.map_nil, List.sum_nil, sub_zero]
    refine h.trans (le_of_eq ?_)
    cases cap <;> simp [rhsQ, Cap.rate, NQ.val_divNat, NQ.val_nsmul, ha] <;> ring
  | blk k p q j =>
    obtain ⟨hk, h13, hp₀, hq₀, hb₀, hj, hl, hC₀⟩ := blk_end hlo
    obtain ⟨-, -, hp₁, hq₁, hb₁, -, -, hC₁⟩ := blk_end hhi
    have h := hr hk h13 (by rw [hh]; nlinarith [mul_nonneg hθ₀ hp₀, mul_nonneg hθ₁' hp₁])
      (by rw [hh]; nlinarith [mul_nonneg hθ₀ hq₀, mul_nonneg hθ₁' hq₁])
      (by rw [hh, hh, ha]; nlinarith [mul_le_mul_of_nonneg_left hb₀ hθ₀,
        mul_le_mul_of_nonneg_left hb₁ hθ₁'])
      hj (hl.trans hloa)
      (by rw [hh, hh, ha]; nlinarith [mul_le_mul_of_nonneg_left hC₀ hθ₀,
        mul_le_mul_of_nonneg_left hC₁ hθ₁'])
    simp only [plus, minus, Nat.add_eq]
    simp only [ivSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sub_zero]
    refine h.trans (le_of_eq ?_)
    simp [rhsQ, NQ.val_divNat, NQ.val_nsmul, ha]
    ring

/-! ### Cells -/

/-- The weighted rows bound the weighted load. -/
private theorem rows_sound {c : Cell} {θ a : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : a = θ * c.lo.val + (1 - θ) * c.hi.val) (hloa : (c.lo.val : ℝ) ≤ a) {m : ℕ → ℝ}
    (hrows : ∀ r : Row, r.Holds c a m) :
    ∀ rows : List (Row × NQ),
      (∀ r ∈ rows, varsOK c r.1 = true ∧ gateOK c c.lo r.1 = true ∧
        gateOK c c.hi r.1 = true) →
      ∑ t ∈ Finset.range (c.M + 4), (((load (plus c) t rows).val : ℝ) -
          (load (fun r => minus r) t rows).val) * m t ≤
        θ * (value c c.lo rows).val + (1 - θ) * (value c c.hi rows).val := by
  intro rows hok
  induction rows with
  | nil => simp [load, value, NQ.val_ofNat]
  | cons r rs ih =>
    obtain ⟨hv, hg₀, hg₁⟩ := hok r List.mem_cons_self
    have ih := ih fun r' h => hok r' (List.mem_cons_of_mem _ h)
    simp only [varsOK, Bool.and_eq_true, List.all_eq_true] at hv
    have hplus := sum_hits (N := c.M + 4) (L := plus c r.1)
      (fun iv h => Nat.le_of_ble_eq_true (hv.1 iv h)) m
    have hminus := sum_hits (N := c.M + 4) (L := minus r.1)
      (fun iv h => Nat.le_of_ble_eq_true (hv.2 iv h)) m
    have hrow := row_sound hθ₀ hθ₁ ha hloa hg₀ hg₁ (hrows r.1)
    have hw : (0 : ℝ) ≤ r.2.val := by exact_mod_cast NQ.val_nonneg r.2
    simp only [load, value, NQ.val_add, NQ.val_nsmul, NQ.val_mul, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast]
    have hsplit : ∑ t ∈ Finset.range (c.M + 4), (((hits t (plus c r.1) : ℝ) * r.2.val +
        (load (plus c) t rs).val) - ((hits t (minus r.1) : ℝ) * r.2.val +
        (load (fun r => minus r) t rs).val)) * m t =
        r.2.val * (∑ t ∈ Finset.range (c.M + 4), (hits t (plus c r.1) : ℝ) * m t -
          ∑ t ∈ Finset.range (c.M + 4), (hits t (minus r.1) : ℝ) * m t) +
        ∑ t ∈ Finset.range (c.M + 4), (((load (plus c) t rs).val : ℝ) -
          (load (fun r => minus r) t rs).val) * m t := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, hplus, hminus]
    nlinarith [mul_le_mul_of_nonneg_left hrow hw]

/-- The objective is the sum of `q`, `R` and the windows. -/
private theorem sum_objective (c : Cell) (m : ℕ → ℝ) :
    ∑ t ∈ Finset.range (c.M + 4), ((objective t).val : ℝ) * m t =
      m 0 + m 2 + run m 3 (c.M + 1) := by
  rw [show c.M + 4 = c.M + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', run]
  simp [objective, NQ.val_ofNat, add_comm, add_left_comm, add_assoc]

/-- **Soundness of a cell.** If `cellOK c`, then at every scale of the cell, nonnegative masses
that satisfy every row have `m 0 + m 2 + ∑_{i ≤ M} m (i + 3) ≤ 1/12`. -/
theorem cell_sound {c : Cell} (hc : cellOK c = true) {a : ℝ} (hlo : (c.lo.val : ℝ) ≤ a)
    (hhi : a ≤ c.hi.val) {m : ℕ → ℝ} (hm : ∀ t, 0 ≤ m t) (hrows : ∀ r : Row, r.Holds c a m) :
    m 0 + m 2 + run m 3 (c.M + 1) ≤ 1 / 12 := by
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨-, hrowsok⟩, hloads⟩, hv₀⟩, hv₁⟩ := hc
  obtain ⟨θ, hθ₀, hθ₁, ha⟩ := exists_mix hlo hhi
  have hb : ((bound.val : ℚ) : ℝ) = 1 / 12 := by norm_num [bound, NQ.val, NQ.den]
  have e₀ := le_real hv₀
  have e₁ := le_real hv₁
  rw [hb] at e₀ e₁
  have hrs := rows_sound hθ₀ hθ₁ ha hlo hrows c.rows fun r h =>
    ⟨(hrowsok r h).1.1, (hrowsok r h).1.2, (hrowsok r h).2⟩
  rw [← sum_objective]
  refine le_trans (Finset.sum_le_sum fun t ht => ?_) (hrs.trans (by nlinarith))
  refine mul_le_mul_of_nonneg_right ?_ (hm t)
  have h := le_real (hloads t (List.mem_range.mpr (Finset.mem_range.mp ht)))
  rw [NQ.val_add] at h
  push_cast at h
  linarith

/-- **A chain covers its scales.** If `chainOK start finish cs` for a nonempty `cs` and
`start ≤ a ≤ finish`, some cell of `cs` passes `cellOK` and contains `a`. -/
theorem chain_sound {start finish : NQ} {cs : List Cell} (hc : chainOK start finish cs = true)
    (hne : cs ≠ []) {a : ℝ} (hl : (start.val : ℝ) ≤ a) (hr : a ≤ finish.val) :
    ∃ c ∈ cs, cellOK c = true ∧ (c.lo.val : ℝ) ≤ a ∧ a ≤ c.hi.val := by
  induction cs generalizing start with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    simp only [chainOK, Bool.and_eq_true] at hc
    obtain ⟨⟨hb, hok⟩, hrest⟩ := hc
    by_cases h : a ≤ c.hi.val
    · exact ⟨c, List.mem_cons_self, hok, (le_real hb).trans hl, h⟩
    · have hne' : cs ≠ [] := by
        rintro rfl
        exact h (hr.trans (le_real hrest))
      obtain ⟨c', hc', h'⟩ := ih hrest hne' (le_of_not_ge h)
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

end Erdos361.Certificates.T7Windows
