module

public import Erdos361.Certificates.Row24Phase.Spec
public import Erdos361.Certificates.Cert8A.Rows
public import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rows of a signed-phase cell

At a point `(a, s)` where the edges `E r` of a cell decrease from `E 0 = s` to `E K = a` and
the gates of a row hold, the row bounds the bin masses its coefficients select by its cost
(`Row.sound`):

* `pair`: the pair cap at the least scale in its trimmed form (`pairCap_trim`, from
  `WindowPairCap` and the Lipschitz bound of the profile); a window of mode `2` holds the bins
  from `s` down to `E i'` and its mass is at most `Z_a(E i' + a)`;
* `growth` and `reflect`: growth and reflection of shifted sums (`growthRow`, `reflectRow`);
* `g31`: the repeated-slot triple (`Shared.repeatedSlotTriple`) at the period `k x`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.Row24Phase

open Erdos361 Erdos361.Shared Cert8A

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- **The trimmed pair cap.** The pair cap at the least scale holds for all nonnegative cutoffs
with the excess of `u + v` over `(1 + a)/2` added. -/
theorem pairCap_trim (hP : IsProfile (U : Filter ℕ) S P) (ha : 0 ≤ a) (hcap : WindowPairCap P a)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
  rcases le_or_gt (2 * (u + v)) (1 + a) with h | h
  · exact (hcap u v hu hv h).trans (le_add_of_nonneg_right (le_max_left _ _))
  -- Lower `u` to `u'` and `v` to `v'` with `u' + v' = (1 + a)/2`.
  have hZ {x y : ℝ} (hxy : x ≤ y) : windowMass P a y ≤ windowMass P a x + (y - x) := by
    unfold windowMass
    have h₁ := profile_sub_le hP hxy
    have h₂ := profile_monotone hP (by linarith : x - a ≤ y - a)
    linarith
  set u' := min u ((1 + a) / 2)
  have hu' : u' ≤ u := min_le_left _ _
  have hu'₁ : u' ≤ (1 + a) / 2 := min_le_right _ _
  have hu'₀ : 0 ≤ u' := le_min hu (by linarith)
  have hv' : (1 + a) / 2 - u' ≤ v := by
    rcases le_total u ((1 + a) / 2) with h' | h'
    · rw [show u' = u from min_eq_left h']
      linarith
    · rw [show u' = (1 + a) / 2 from min_eq_right h']
      linarith
  have h₁ := hcap u' ((1 + a) / 2 - u') hu'₀ (by linarith) (by linarith)
  have h₂ := hZ hu'
  have h₃ := hZ hv'
  rw [max_eq_right (by linarith)]
  linarith

/-- The value of an edge at the point. -/
local notation "Ev" c:max i:max => Form.val (Cell.edge c i) a s

/-- The top of a window of mode `0` or `1` is its first edge. -/
theorem Cell.top_eq (c : Cell) {w : ℕ × ℕ × ℕ} (hw : w.2.2 ≤ 1) : c.top w = c.edge w.1 := by
  have : Nat.beq w.2.2 2 = false := Bool.eq_false_iff.mpr fun h => by rw [Nat.beq_eq] at h; omega
  simp [Cell.top, this]

/-- **The window sum.** The bins of a checked window of the period `k a` whose gates hold carry
at most its window mass at its top. -/
theorem Cell.window_le {c : Cell} (hP : IsProfile (U : Filter ℕ) S P)
    (hzero : ∀ z ≤ a, P z = 0) (hE₀ : Ev c 0 = s) (hEK : Ev c c.K = a) {k : ℕ}
    {w : ℕ × ℕ × ℕ}
    (hw : c.windowOK k w = true) (hf : windowFacts c (fun F => 0 ≤ F.val a s) k w) :
    ∑ r ∈ Finset.range c.K, (ind w.1 w.2.1 r : ℝ) * (P (Ev c r) - P (Ev c (r + 1))) ≤
      windowMass P (k * a) ((c.top w).val a s) := by
  simp only [Cell.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hw
  rw [sum_ind_mul (fun r => P (Ev c r)) h₁.le, min_eq_left (by omega), min_eq_left h₂]
  obtain ⟨hf₁, hf₂⟩ := hf
  rcases hm : w.2.2 with _ | _ | _ | m <;> rw [hm] at h₃
  · have he := congrArg (Form.val · a s) (Form.eq_of_beq h₃)
    simp only [Form.val_sub, Form.val_scale] at he
    rw [c.top_eq (by omega), windowMass, he]
    push_cast
    apply le_of_eq
    ring_nf
  · simp only [Nat.beq_eq] at h₃
    have hg := hf₁ hm
    simp only [Form.val_sub, Form.val_scale] at hg
    push_cast at hg
    rw [c.top_eq (by omega), windowMass, h₃, hEK, hzero a le_rfl,
      hzero (Ev c w.1 - k * a) (by linarith)]
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h₃
    obtain ⟨hw0, rfl⟩ := h₃
    have hg := hf₂ hm
    simp only [Form.val_sub, Form.val_add, Form.val_scale, hE₀] at hg
    simp only [Cell.top, hm, show Nat.beq 2 2 = true from rfl, Bool.cond_true, Form.val_add,
      Form.val_scale, windowMass, hw0, hE₀, Nat.cast_one, one_mul]
    push_cast
    have := profile_monotone hP (show s ≤ Ev c w.2.1 + a by linarith)
    have e : Ev c w.2.1 + 88 * a / 88 = Ev c w.2.1 + a := by ring
    rw [e, add_sub_cancel_right]
    linarith
  · simp at h₃

/-- The top of a checked window lies at or above `a`. -/
theorem Cell.top_ge {c : Cell} (hE : ∀ i j, i ≤ j → j ≤ c.K → Ev c j ≤ Ev c i)
    (hEK : Ev c c.K = a) (ha : 0 ≤ a) {k : ℕ} {w : ℕ × ℕ × ℕ} (hw : c.windowOK k w = true) :
    a ≤ (c.top w).val a s := by
  simp only [Cell.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
  obtain ⟨⟨h₁, h₂⟩, -⟩ := hw
  unfold Cell.top
  cases Nat.beq w.2.2 2
  · simpa [hEK] using hE w.1 c.K (by omega) le_rfl
  · simp only [Bool.cond_true, Form.val_add, Form.val_scale]
    have := hE w.2.1 c.K h₂ le_rfl
    linarith

/-- The value of the positive part of a repeated-slot triple cost. -/
theorem Row.g31Part_val (c : Cell) (k j : ℕ) (w v : ℕ × ℕ × ℕ) (tail : Bool) :
    (Row.g31Part c k j w v tail).val a s = (1 - 2 * j) * (k * a) +
      j * (if tail then Ev c w.1 - a else k * a) +
      j * (Ev c w.1 - (1 - j * Ev c w.1 - ((3 - j : ℕ) : ℝ) * Ev c v.1 + 2 * (k * a))) := by
  unfold Row.g31Part
  cases tail <;> simp only [Form.val_add, Form.val_sub, Form.val_smul, Form.val_scale,
    Form.val_const, Bool.cond_true, Bool.cond_false, ite_true] <;> push_cast <;> ring

/-- The repeated-slot triple bound, with its positive part `X` raised to `A`, is at most the cost
`(coef (A)₊ + 48 Y)/48` when `coef / 48 = 1/(8 (j + 1))`. -/
theorem g31_bound {j : ℕ} {coef Y Zt ZT X A : ℝ} (hc : coef / 48 = 1 / (8 * (j + 1)))
    (hXA : X ≤ A)
    (hT : (3 - j) * ZT + j * Zt ≤ Y + max 0 (X / (j + 1)) / 8) :
    (3 - j) * ZT + j * Zt ≤ (coef * max 0 A + 48 * Y) / 48 := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hm : max 0 (X / (j + 1)) ≤ max 0 A / (j + 1) :=
    max_le (by positivity) ((div_le_div_iff_of_pos_right hj).mpr (hXA.trans (le_max_right _ _)))
  have hm' : coef * max 0 A / 48 = max 0 A / (j + 1) / 8 := by
    rw [mul_div_right_comm, hc]
    field_simp
  have : max 0 (X / (j + 1)) / 8 ≤ max 0 A / (j + 1) / 8 := by linarith
  linarith

/-- **Row soundness.** At a point where the edges decrease from `s` to `a`, a checked row
whose gates hold bounds the bin masses its coefficients select by its cost. -/
theorem Row.sound (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in (U : Filter ℕ), 420 ∣ n)
    (ha : 0 < a) (hs : s ≤ 1) (hcap : WindowPairCap P a) {c : Cell}
    (hE : ∀ i j, i ≤ j → j ≤ c.K → Ev c j ≤ Ev c i) (hE₀ : Ev c 0 = s) (hEK : Ev c c.K = a)
    {row : Row} (hok : row.ok c = true) (hf : row.facts c fun F => 0 ≤ F.val a s) :
    ∑ r ∈ Finset.range c.K, (row.coef r : ℝ) * (P (Ev c r) - P (Ev c (r + 1))) ≤
      costVal (row.cost c) a s / 48 := by
  have hzero : ∀ z ≤ a, P z = 0 := fun z hz =>
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  have hx := leastPositive_actualPeriod hP ha
  have hsum {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.K) :
      ∑ r ∈ Finset.range c.K, (ind i j r : ℝ) * (P (Ev c r) - P (Ev c (r + 1))) =
        P (Ev c i) - P (Ev c j) := by
    rw [sum_ind_mul (fun r => P (Ev c r)) hij, min_eq_left (hij.trans hj), min_eq_left hj]
  have hpos {i : ℕ} (hi : i ≤ c.K) : a ≤ Ev c i := by
    have := hE i c.K hi le_rfl
    rwa [hEK] at this
  cases row with
  | pair w v =>
    simp only [Row.ok, Bool.and_eq_true] at hok
    obtain ⟨hfw, hfv⟩ := hf
    have h₁ := c.window_le hP.toIsProfile hzero hE₀ hEK hok.1 hfw
    have h₂ := c.window_le hP.toIsProfile hzero hE₀ hEK hok.2 hfv
    have hcap' := pairCap_trim hP.toIsProfile ha.le hcap
      (ha.le.trans (c.top_ge hE hEK ha.le hok.1)) (ha.le.trans (c.top_ge hE hEK ha.le hok.2))
    simp only [Nat.cast_one, one_mul] at h₁ h₂
    simp only [Row.coef]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    simp only [Row.cost, costVal, List.foldr_cons, List.foldr_nil, Form.val_sub, Form.val_add,
      Form.val_scale, Form.val_mk]
    have hm : (c.top w).val a s + (c.top v).val a s - (44 + 44 * a + 0 * s) / 88 =
        (c.top w).val a s + (c.top v).val a s - (1 + a) / 2 := by ring
    push_cast
    rw [hm]
    linarith
  | growth i j h p g l =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, hh⟩ := hok
    have hrow := growthRow hP.toIsProfile hx hh p (ha.le.trans (hpos hjK)) (hE i j hij hjK)
      (Ev c l) (Ev c g)
    simp only [Row.coef]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, hsum hij hjK, hsum hgl hlK]
    simp only [Row.cost, costVal, List.foldr_cons, List.foldr_nil, Form.val_sub, Form.val_add,
      Form.val_smul, Form.val_scale, Form.val_zero]
    push_cast
    have e₁ : (h : ℝ) * Ev c i + 88 * (p : ℝ) * a / 88 - Ev c g = h * Ev c i + p * a - Ev c g := by
      ring
    have e₂ : Ev c l - ((h : ℝ) * Ev c j + 88 * (p : ℝ) * a / 88) = Ev c l - (h * Ev c j + p * a) :=
      by ring
    rw [e₁, e₂]
    linarith
  | reflect i j h p g l =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjK⟩, hgl⟩, hlK⟩, hh⟩ := hok
    have hrow := reflectRow hP.toIsProfile hP.omits hx hh p (ha.le.trans (hpos hjK))
      (hE i j hij hjK) (ha.le.trans (hpos hlK)) (hE g l hgl hlK)
    simp only [Row.coef]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, hsum hij hjK, hsum hgl hlK]
    simp only [Row.cost, costVal, List.foldr_cons, List.foldr_nil, Form.val_sub, Form.val_add,
      Form.val_smul, Form.val_scale, Form.val_const]
    push_cast
    have e₁ : 88 / 88 - ((h : ℝ) * Ev c i + 88 * (p : ℝ) * a / 88) - Ev c l =
        1 - (h * Ev c i + p * a) - Ev c l := by ring
    have e₂ : Ev c g - 88 / 88 + (h : ℝ) * Ev c j + 88 * (p : ℝ) * a / 88 =
        Ev c g - 1 + (h * Ev c j + p * a) := by ring
    rw [e₁, e₂]
    linarith
  | g31 k j w v tail =>
    simp only [Row.ok, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨⟨hk, hj⟩, hw2⟩, hv2⟩, hw⟩, hv⟩ := hok
    obtain ⟨hfw, hfv, hb, hb₂⟩ := hf
    have h₁ := c.window_le hP.toIsProfile hzero hE₀ hEK hw hfw
    have h₂ := c.window_le hP.toIsProfile hzero hE₀ hEK hv hfv
    rw [c.top_eq hw2] at h₁
    rw [c.top_eq hv2] at h₂
    have hwK : w.1 ≤ c.K := by
      simp only [Cell.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hw
      omega
    have hvK : v.1 ≤ c.K := by
      simp only [Cell.windowOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
      omega
    have ht₁ : Ev c w.1 ≤ 1 := (hE 0 w.1 (Nat.zero_le _) hwK).trans (hE₀.symm ▸ hs)
    have h3 : ((3 - j : ℕ) : ℝ) = 3 - j := by rcases hj with rfl | rfl <;> norm_num
    have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj₃ : (0 : ℝ) ≤ 3 - j := by rcases hj with rfl | rfl <;> norm_num
    simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_scale, Form.val_const] at hb hb₂
    push_cast at hb hb₂
    rw [h3] at hb
    have hT := repeatedSlotTriple U S P a _ _ _ _ j hP h420 (actualPeriod_mul hP ha hk) hj
      (hpos hwK) ht₁ (ha.le.trans (hpos hvK)) (by linarith)
      (fun hj2 => by have := hb₂ hj2; linarith)
    have hpart := Row.g31Part_val (a := a) (s := s) c k j w v tail
    rw [h3] at hpart
    have hmin : min (k * a) (Ev c w.1 - a) ≤ if tail then Ev c w.1 - a else k * a := by
      split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
    have hXA := mul_le_mul_of_nonneg_left hmin hj₀
    have hcost : costVal ((Row.g31 k j w v tail).cost c) a s =
        (cond (Nat.beq j 1) 3 2 : ℕ) * max 0 ((Row.g31Part c k j w v tail).val a s) +
          48 * (k * a) := by
      simp only [Row.cost, costVal, List.foldr_cons, List.foldr_nil, Form.val_smul,
        Form.val_scale]
      push_cast
      ring
    have hfin := g31_bound (j := j) (coef := (cond (Nat.beq j 1) 3 2 : ℕ)) (Y := k * a)
      (by rcases hj with rfl | rfl <;> norm_num)
      (show _ ≤ (Row.g31Part c k j w v tail).val a s by rw [hpart]; linarith) hT
    simp only [Row.coef]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcost, h3]
    have := mul_le_mul_of_nonneg_left h₁ hj₀
    have := mul_le_mul_of_nonneg_left h₂ hj₃
    linarith

end Erdos361.Certificates.Row24Phase
