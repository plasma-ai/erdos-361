module

public import Erdos361.Certificates.BandsCoupled.ViewSound
public import Erdos361.UpperBound.Outer.Bands.Mixed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cells of the coupled checker

A cell fixes the number of sampled rows on a range of spacings. The terminal bound combines
the plateau, tail and cap alternatives of the last row. A mixed word replaces two row values
by one pair bound from a shared own index. The chain of cells covers every spacing from the
end of the initial interval to the trim.
-/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open BandsScalar (top baseline frozenArity real le_real real_top real_baseline)

/-- Division by a natural number. -/
theorem real_divNat (x : NQ) (n : ℕ) : real (x.divNat n) = real x / n := by
  simp only [BandsScalar.real, NQ.val_divNat, Rat.cast_div, Rat.cast_natCast]

/-- The mass of the terminal row is below its literal bound. -/
theorem lastBound_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {l u : NQ} (hl : real l ≤ a)
    (hu : a ≤ real u) (hM : 0 < ⌊bandJoin k / a⌋₊) :
    mass (⌊bandJoin k / a⌋₊ - 1) ≤
      real (lastBound v (lowHeight k) (top k) l u ⌊bandJoin k / a⌋₊) := by
  set M := ⌊bandJoin k / a⌋₊ with hMdef
  have hi : M - 1 < M := by omega
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  obtain ⟨h0, hle⟩ := frozenArity_le hk ha hl hi
  have hl0 := real_nonneg l
  have hτ : bandJoin k - ((M - 1 : ℕ) : ℝ) * a ≤
      real ((top k).tsub (NQ.nsmul (M - 1) l)) := by
    rw [real_tsub, real_nsmul, real_top]
    have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (M - 1))
    exact le_max_of_le_left (by linarith)
  obtain ⟨low, anchor, hmin, hmin0, hlow, han, htab, hcaps⟩ :=
    pick_sound (by omega) hv (rowHeight_pos ha hi) hτ
  have hR := hmodel.row (M - 1) hi low anchor hlow han
  have hL := hmodel.last hM low anchor hlow han
  set X := mass (M - 1)
  set h := frozenArity (top k) l (M - 1)
  set specs := layerSpecs tp alt anchor
  have hwa : 0 ≤ bandJoin k - M * a := sub_nonneg.mpr (rowCount_mul_le ha)
  set W := real ((top k).tsub (NQ.nsmul M l)) with hWdef
  have hW : bandJoin k - M * a ≤ W := by
    rw [hWdef, real_tsub, real_nsmul, real_top]
    have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) M)
    exact le_max_of_le_left (by linarith)
  have hW0 : 0 ≤ W := hwa.trans hW
  have hX1 : X ≤ a := hR.1
  have hXw : X ≤ W := hL.1.trans hW
  have hXc : X ≤ real u * ((capsUp specs).1 / grid) := by
    have h₁ := le_capsUp_dens ha.le hR.1 hR.2.1
    rw [mul_div_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have hXs : X ≤ W * ((capsUp specs).2 / grid) := by
    have h₁ := le_capsUp_strip hwa hL.1 hL.2.1
    rw [mul_div_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hW (by positivity))
  have hown : X ≤ max (min (real u * ((tableAt (v.pick (lowHeight k)
      ((top k).tsub (NQ.nsmul (M - 1) l))).1 h).dens / grid))
        (W * ((tableAt (v.pick (lowHeight k) ((top k).tsub (NQ.nsmul (M - 1) l))).1 h).strip
          / grid)))
      (max (W * min ((tailNum h : ℝ) / grid) ((capsUp specs).2 / grid))
        (real u * min ((ceilDiv grid h : ℝ) / grid) ((capsUp specs).1 / grid))) := by
    obtain ⟨d, j, hd, hdm, hjd, hr, hsmall, hlarge⟩ := hL.2.2
    rcases Nat.lt_or_ge d ownBound with hdo | hdo
    · apply le_max_of_le_left
      rcases tableAt_sound htab hmin0 h with hdef | ⟨hp, hs, hsh⟩
      · rw [hdef]
        simp only [div_self hg.ne', mul_one]
        exact le_min (hX1.trans hu) hXw
      · obtain ⟨hj, hden, hstr⟩ := plateau_bounds hp hs (hsh.trans hle) hd hdm hdo hjd hr
        obtain ⟨⟨hown, hjoint⟩, hsown, hsjoint⟩ := hsmall hdo _ hj (Nat.min_le_right _ _)
        refine le_min ?_ ?_
        · refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
          rcases hden with h₁ | ⟨sp, hsp, h₁⟩
          · exact hown.trans (mul_le_mul_of_nonneg_left h₁ ha.le)
          · exact (hjoint sp hsp).trans (mul_le_mul_of_nonneg_left h₁ ha.le)
        · refine le_trans ?_ (mul_le_mul_of_nonneg_right hW (by positivity))
          rcases hstr with h₁ | ⟨sp, hsp, h₁⟩
          · exact hsown.trans (mul_le_mul_of_nonneg_left h₁ hwa)
          · exact (hsjoint sp hsp).trans (mul_le_mul_of_nonneg_left h₁ hwa)
    · have hh : 1 / (scalarArity a (bandJoin k - ((M - 1 : ℕ) : ℝ) * a) : ℝ) ≤ 1 / (h : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast h0) (by exact_mod_cast hle)
      apply le_max_of_le_right
      rcases hlarge hdo with h₁ | h₁
      · apply le_max_of_le_left
        rw [mul_min_of_nonneg _ _ hW0]
        refine le_min ?_ hXs
        refine h₁.trans ((mul_le_mul_of_nonneg_left ((add_le_add hh le_rfl).trans
          (tail_le_tailNum h0)) hwa).trans (mul_le_mul_of_nonneg_right hW (by positivity)))
      · apply le_max_of_le_right
        rw [mul_min_of_nonneg _ _ (real_nonneg u)]
        refine le_min ?_ hXc
        refine h₁.trans ((mul_le_mul_of_nonneg_left (hh.trans (recip_le_grid h)) ha.le).trans
          (mul_le_mul_of_nonneg_right hu (by positivity)))
  simp only [lastBound, Nat.sub_eq, real_min, real_max, real_mul, real_gq]
  rw [hcaps]
  exact le_min (le_min (le_min hown hXs) hXc) hXw

/-- Natural sums of a list agree with list sums. -/
theorem sumNat_eq : ∀ xs : List ℕ, sumNat xs = xs.sum
  | [] => rfl
  | x :: xs => by rw [sumNat, sumNat_eq xs, List.sum_cons]; rfl

/-- List sums over a range agree with finite sums. -/
theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The grid values of a set of nonterminal rows bound their masses. -/
theorem sum_le_rowValues {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {l : NQ} (hl : real l ≤ a)
    {s : Finset ℕ} (hs : ∀ i ∈ s, i < ⌊bandJoin k / a⌋₊) :
    ∑ i ∈ s, mass i ≤
      a * ((∑ i ∈ s, rowValue v (lowHeight k) (top k) l i : ℕ) : ℝ) / grid := by
  rw [Nat.cast_sum, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_div_assoc]
  exact rowValue_sound hk hv hmodel ha hl (hs i hi)

/-- A mixed word at an enumerated own index bounds its two rows by its pair bound. -/
theorem word_enum {m k : ℕ} {tp : Spec} {a : ℝ} (ha : 0 < a) {w : Word} {R₁ R₂ : ℕ} {X Y : ℝ}
    (hR₁ : X ≤ a * (R₁ : ℝ) / grid) (hR₂ : Y ≤ a * (R₂ : ℝ) / grid) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hr : 0 < w.r) (hu : 0 < w.u) {d j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : w.r * (j - 1) + w.u * (j' - 1) + 2 ≤ d) (hX : (d : ℝ) * X ≤ a * j)
    (hY : (d : ℝ) * Y ≤ a * j') (hd : 0 < d) (hdm : ¬ d ∣ m)
    (hjd : j ≤ d) (hj'd : j' ≤ d)
    (hhalf : d < halfBound k → 2 * (d : ℝ) * X ≤ a * j ∧ 2 * (d : ℝ) * Y ≤ a * j')
    (htp₁ : ∀ j₁, j ≤ j₁ → j₁ ≤ d → X ≤ a * tp.dens d j₁)
    (htp₂ : ∀ j₂, j' ≤ j₂ → j₂ ≤ d → Y ≤ a * tp.dens d j₂)
    (hdo : d < mixedBound)
    (hord : allFrom (mixedOrderOK m (halfBound k) tp w R₁ R₂) (mixedBound - 2) 2 = true) :
    X + Y ≤ a * (w.bound : ℝ) / grid := by
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have h2 := two_le_of_not_dvd hd hdm
  have hm := allFrom_sound hord d h2 (by
    show d < 2 + (mixedBound - 2)
    unfold mixedBound at hdo ⊢
    omega)
  simp only [mixedOrderOK, beq_mod_false hdm, Bool.false_or, List.all_eq_true,
    List.mem_range] at hm
  have hjr : (j - 1) * w.r ≤ d - 2 := by
    have : w.r * (j - 1) ≤ d - 2 := by omega
    rw [Nat.mul_comm]; exact this
  have hmem : j - 1 < Nat.succ ((d - 2) / w.r) :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hr).mpr hjr)
  have hbody := hm (j - 1) hmem
  have hble : Nat.ble (Nat.succ (j - 1)) d = true := by rw [Nat.ble_eq]; omega
  simp only [hble, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.add_eq] at hbody
  have hsj : Nat.succ (j - 1) = j := by omega
  rw [hsj] at hbody
  set j₂ := Nat.min (Nat.succ (Nat.div (Nat.sub (Nat.sub d 2) (Nat.mul w.r (j - 1))) w.u)) d
  have hj₂ : j' ≤ j₂ := by
    have h₁ : (j' - 1) * w.u ≤ d - 2 - w.r * (j - 1) := by
      have : w.u * (j' - 1) ≤ d - 2 - w.r * (j - 1) := by omega
      rw [Nat.mul_comm]; exact this
    have h₂ := (Nat.le_div_iff_mul_le hu).mpr h₁
    show j' ≤ min (Nat.succ ((d - 2 - w.r * (j - 1)) / w.u)) d
    exact le_min (by omega) hj'd
  -- each row is below its enumerated mixed density
  have mixed_le {X : ℝ} {i : ℕ} (hX0 : 0 ≤ X) (hown : (d : ℝ) * X ≤ a * i)
      (hhalf : d < halfBound k → 2 * (d : ℝ) * X ≤ a * i) (htp : X ≤ a * tp.dens d i) :
      X ≤ a * (mixedDens (halfBound k) tp d i : ℝ) / grid := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    unfold mixedDens
    rw [natMin_eq, Nat.cast_min, mul_min_of_nonneg _ _ ha.le, ← min_div_div_right hg.le]
    refine le_min ?_ ?_
    · rw [mul_div_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_ceilDiv_grid _ _) ha.le)
      cases hb : Nat.blt d (halfBound k)
      · simp only [Bool.cond_false]
        rw [mul_div_assoc', le_div_iff₀ hd']
        linarith
      · have hlt : d < halfBound k := by rw [← Nat.blt_eq]; exact hb
        simp only [Bool.cond_true, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith [hhalf hlt]
    · rw [mul_div_assoc]
      refine htp.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
      cases tp with
      | scalar c s => exact real_le_gridUp c
      | fixed d₀ j₀ => exact div_le_ceilDiv_grid _ _
  have h₁ : X ≤ a * (Nat.min (mixedDens (halfBound k) tp d j) R₁ : ℝ) / grid := by
    rw [natMin_eq, Nat.cast_min, mul_min_of_nonneg _ _ ha.le, ← min_div_div_right hg.le]
    exact le_min (mixed_le hX0 hX (fun h => (hhalf h).1) (htp₁ j le_rfl hjd)) hR₁
  have h₂ : Y ≤ a * (Nat.min (mixedDens (halfBound k) tp d j₂) R₂ : ℝ) / grid := by
    rw [natMin_eq, Nat.cast_min, mul_min_of_nonneg _ _ ha.le, ← min_div_div_right hg.le]
    have hj₂' : (j' : ℝ) ≤ j₂ := by exact_mod_cast hj₂
    refine le_min (mixed_le hY0 (hY.trans (mul_le_mul_of_nonneg_left hj₂' ha.le))
      (fun h => (hhalf h).2.trans (mul_le_mul_of_nonneg_left hj₂' ha.le))
      (htp₂ j₂ hj₂ (Nat.min_le_right _ _))) hR₂
  have hsum : ((Nat.min (mixedDens (halfBound k) tp d j) R₁ : ℕ) : ℝ) +
      ((Nat.min (mixedDens (halfBound k) tp d j₂) R₂ : ℕ) : ℝ) ≤ w.bound := by
    exact_mod_cast hbody
  have h₃ : a * ((Nat.min (mixedDens (halfBound k) tp d j) R₁ : ℕ) : ℝ) / grid +
      a * ((Nat.min (mixedDens (halfBound k) tp d j₂) R₂ : ℕ) : ℝ) / grid ≤
      a * (w.bound : ℝ) / grid := by
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ha.le) hg.le
  linarith

/-- The real value of the budget constant. -/
theorem real_tailConst {w : Word} (hr : 0 < w.r) (hu : 0 < w.u) :
    real (tailConst w) = 1 + ((w.r : ℝ) + w.u - 2) / mixedBound := by
  have h₁ : (NQ.ofFrac (Nat.sub (Nat.add w.r w.u) 2) mixedBound).den = mixedBound := rfl
  have h₂ : (NQ.ofNat 1).den = 1 := rfl
  rw [tailConst, real_add, real_eq (NQ.ofNat 1), real_eq (NQ.ofFrac _ _), h₁, h₂]
  have h₃ : (NQ.ofFrac (Nat.sub (Nat.add w.r w.u) 2) mixedBound).num = w.r + w.u - 2 := rfl
  have h₄ : (NQ.ofNat 1).num = 1 := rfl
  rw [h₃, h₄, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The large-index alternative of a mixed word with `r ≤ u`. -/
theorem tail_pair_le {r u : ℕ} {C x₁ x₂ L₁ L₂ : ℝ} (hr : (0 : ℝ) < r) (hru : (r : ℝ) ≤ u)
    (hx₁ : x₁ ≤ L₁) (hx₂ : x₂ ≤ L₂) (hy₂ : 0 ≤ x₂) (hbudget : r * x₁ + u * x₂ ≤ C) :
    x₁ + x₂ ≤ min L₁ (C / r) + min L₂ (max (C - r * min L₁ (C / r)) 0 / u) := by
  have hu : (0 : ℝ) < u := hr.trans_le hru
  have hb := mixedRowMass_le_of_budget hr hru hx₁ hx₂ hy₂ hbudget
  dsimp only at hb
  have k₁ : min L₂ ((C - r * min L₁ (C / r)) / u) ≤
      min L₂ (max (C - r * min L₁ (C / r)) 0 / u) :=
    min_le_min le_rfl (div_le_div_of_nonneg_right (le_max_left _ _) hu.le)
  linarith

/-- The split of a pair budget bounds every pair within its caps and budget. -/
theorem tailSplit_sound {C L₁ L₂ : NQ} {r u : ℕ} {x₁ x₂ : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx₁ : x₁ ≤ real L₁) (hx₂ : x₂ ≤ real L₂) (hy₁ : 0 ≤ x₁) (hy₂ : 0 ≤ x₂)
    (hb : r * x₁ + u * x₂ ≤ real C) : x₁ + x₂ ≤ real (tailSplit C L₁ L₂ r u) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  unfold tailSplit
  rcases Bool.eq_false_or_eq_true (Nat.ble r u) with h | h
  · rw [h, Bool.cond_true]
    simp only [real_add, real_min, real_divNat, real_tsub, real_nsmul]
    exact tail_pair_le hr' (by exact_mod_cast Nat.le_of_ble_eq_true h) hx₁ hx₂ hy₂ hb
  · have hur : u ≤ r := by
      have : ¬ r ≤ u := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
      omega
    rw [h, Bool.cond_false]
    simp only [real_add, real_min, real_divNat, real_tsub, real_nsmul]
    have h₁ := tail_pair_le hu' (by exact_mod_cast hur) hx₂ hx₁ hy₁ (by linarith)
    rw [min_comm (max _ _ / _)]
    linarith

/-- A mixed word at a large own index bounds its two rows by its pair bound. -/
theorem word_tail {a : ℝ} (ha : 0 < a) {w : Word} {R₁ R₂ : ℕ} {X Y : ℝ}
    (hR₁ : X ≤ a * (R₁ : ℝ) / grid) (hR₂ : Y ≤ a * (R₂ : ℝ) / grid) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hr : 0 < w.r) (hu : 0 < w.u) {d j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : w.r * (j - 1) + w.u * (j' - 1) + 2 ≤ d) (hX : (d : ℝ) * X ≤ a * j)
    (hY : (d : ℝ) * Y ≤ a * j')
    (hdo : mixedBound ≤ d) (htail : mixedTailOK w R₁ R₂ = true) :
    X + Y ≤ a * (w.bound : ℝ) / grid := by
  have hD : (0 : ℕ) < mixedBound := Nat.succ_pos _
  have htail' := mixedRowMass_le_indexTail hD hdo hr hu ha.le hj hj' hrank hX hY
  have hnorm : (w.r : ℝ) * (X / a) + w.u * (Y / a) ≤ real (tailConst w) := by
    rw [real_tailConst hr hu, mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ ha]
    linarith
  have hx₁ : X / a ≤ real (gq R₁) := by
    rw [real_gq, div_le_iff₀ ha]
    rw [mul_div_assoc] at hR₁
    linarith
  have hx₂ : Y / a ≤ real (gq R₂) := by
    rw [real_gq, div_le_iff₀ ha]
    rw [mul_div_assoc] at hR₂
    linarith
  have hy₁ : 0 ≤ X / a := div_nonneg hX0 ha.le
  have hy₂ : 0 ≤ Y / a := div_nonneg hY0 ha.le
  have hfin := le_real htail
  rw [real_gq] at hfin
  have hpair : X / a + Y / a ≤ (w.bound : ℝ) / grid :=
    (tailSplit_sound hr hu hx₁ hx₂ hy₁ hy₂ hnorm).trans hfin
  rw [← add_div, div_le_iff₀ ha] at hpair
  rw [mul_div_assoc]
  linarith

/-- A passing mixed word bounds its two rows by its pair bound. -/
theorem word_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {l : NQ} (hl : real l ≤ a)
    {w : Word}
    (hw : wordOK m (halfBound k) tp v (lowHeight k) (top k) l ⌊bandJoin k / a⌋₊ w = true) :
    w.first < w.second ∧ w.second + 1 < ⌊bandJoin k / a⌋₊ ∧
      mass w.first + mass w.second ≤ a * (w.bound : ℝ) / grid := by
  set M := ⌊bandJoin k / a⌋₊
  simp only [wordOK, Bool.and_eq_true, Nat.blt_eq, Nat.sub_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨h12, h2M⟩, hr⟩, hu⟩, _⟩, hbud⟩, hord⟩, htail⟩ := hw
  refine ⟨h12, by omega, ?_⟩
  set R₁ := rowValue v (lowHeight k) (top k) l w.first
  set R₂ := rowValue v (lowHeight k) (top k) l w.second
  have hR₁ : mass w.first ≤ a * (R₁ : ℝ) / grid :=
    rowValue_sound hk hv hmodel ha hl (by omega)
  have hR₂ : mass w.second ≤ a * (R₂ : ℝ) / grid :=
    rowValue_sound hk hv hmodel ha hl (by omega)
  have hl0 := real_nonneg l
  have hbudget : (w.r : ℝ) * (bandJoin k - w.first * a) + w.u * (bandJoin k - w.second * a) <
      1 + a := by
    have h₁ := lt_real hbud
    simp only [real_add, real_nsmul, real_tsub, real_top, real_eq (NQ.ofNat 1)] at h₁
    have e₁ : ((NQ.ofNat 1).num : ℝ) / (NQ.ofNat 1).den = 1 := by simp [NQ.ofNat, NQ.den]
    rw [e₁] at h₁
    have hf := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) w.first)
    have hs := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) w.second)
    have m₁ : bandJoin k - w.first * a ≤ max (bandJoin k - w.first * real l) 0 :=
      le_max_of_le_left (by linarith)
    have m₂ : bandJoin k - w.second * a ≤ max (bandJoin k - w.second * real l) 0 :=
      le_max_of_le_left (by linarith)
    have := mul_le_mul_of_nonneg_left m₁ (Nat.cast_nonneg (α := ℝ) w.r)
    have := mul_le_mul_of_nonneg_left m₂ (Nat.cast_nonneg (α := ℝ) w.u)
    linarith
  obtain ⟨d, j, j', hd, hdm, hj, hjd, hj', hj'd, hrank, hX, hY, hhalf, htp₁, htp₂⟩ :=
    hmodel.mixed w.first w.second w.r w.u h12 (by omega) hr hu hbudget
  have hX0 := hmodel.nonneg w.first
  have hY0 := hmodel.nonneg w.second
  rcases Nat.lt_or_ge d mixedBound with hdo | hdo
  · exact word_enum ha hR₁ hR₂ hX0 hY0 hr hu hj hj' hrank hX hY hd hdm hjd hj'd hhalf htp₁ htp₂
      hdo hord
  · exact word_tail ha hR₁ hR₂ hX0 hY0 hr hu hj hj' hrank hX hY hdo htail

/-- A passing cell bounds the rows of every spacing it contains for a realized view. -/
theorem cellBound_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {lo : NQ} {c : Cell}
    (hlo : real lo ≤ a) (hhi : a ≤ real c.hi) (hM : ⌊bandJoin k / a⌋₊ = c.rows)
    (hrows : 0 < c.rows)
    (hc : cellBoundOK m (halfBound k) k tp v (lowHeight k) lo c = true) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i < bandBaseline k := by
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have hlast := lastBound_sound hk hv hmodel ha hlo hhi (hM ▸ hrows)
  have hsplit : ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i =
      ∑ i ∈ Finset.range (c.rows - 1), mass i + mass (c.rows - 1) := by
    rw [hM, ← Finset.sum_range_succ, Nat.sub_add_cancel hrows]
  have hrange : ∀ i ∈ Finset.range (c.rows - 1), i < ⌊bandJoin k / a⌋₊ := fun i hi => by
    have := Finset.mem_range.mp hi
    omega
  have hbase : rowsSum v (lowHeight k) (top k) lo (c.rows - 1) =
      ∑ i ∈ Finset.range (c.rows - 1), rowValue v (lowHeight k) (top k) lo i := by
    unfold rowsSum
    rw [sumNat_eq, sum_map_range]
  rw [hsplit, ← real_baseline]
  rw [hM] at hlast
  unfold cellBoundOK at hc
  rcases hw : c.word with _ | ⟨w, ws⟩
  · simp only [hw, Nat.sub_eq] at hc
    have h₁ := lt_real hc
    rw [real_add, real_mul, real_gq, hbase] at h₁
    have h₂ := sum_le_rowValues hk hv hmodel ha hlo hrange
    have h₃ : a * ((∑ i ∈ Finset.range (c.rows - 1),
        rowValue v (lowHeight k) (top k) lo i : ℕ) : ℝ) / grid ≤
        real c.hi * ((∑ i ∈ Finset.range (c.rows - 1),
          rowValue v (lowHeight k) (top k) lo i : ℕ) / grid) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith
  · simp only [hw, Nat.sub_eq, Nat.add_eq, Bool.and_eq_true] at hc
    obtain ⟨hwok, hc⟩ := hc
    rw [← hM] at hwok
    obtain ⟨h12, h2M, hpair⟩ := word_sound hk hv hmodel ha hlo hwok
    set R := rowValue v (lowHeight k) (top k) lo
    set S := Finset.range (c.rows - 1)
    have m₁ : w.first ∈ S := Finset.mem_range.mpr (by omega)
    have m₂ : w.second ∈ S.erase w.first :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    set T := (S.erase w.first).erase w.second
    have hR : ∑ i ∈ S, R i = R w.first + (R w.second + ∑ i ∈ T, R i) := by
      rw [Finset.add_sum_erase _ _ m₂, Finset.add_sum_erase _ _ m₁]
    have hmass : ∑ i ∈ S, mass i = mass w.first + (mass w.second + ∑ i ∈ T, mass i) := by
      rw [Finset.add_sum_erase _ _ m₂, Finset.add_sum_erase _ _ m₁]
    have hT : ∀ i ∈ T, i < ⌊bandJoin k / a⌋₊ := fun i hi =>
      hrange i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    have h₂ := sum_le_rowValues hk hv hmodel ha hlo hT
    have hnat : rowsSum v (lowHeight k) (top k) lo (c.rows - 1) - R w.first - R w.second +
        w.bound = ∑ i ∈ T, R i + w.bound := by
      rw [hbase, hR]
      omega
    have h₁ := lt_real hc
    rw [real_add, real_mul, real_gq, hnat] at h₁
    have h₃ : a * ((∑ i ∈ T, R i + w.bound : ℕ) : ℝ) / grid ≤
        real c.hi * ((∑ i ∈ T, R i + w.bound : ℕ) / grid) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hhi (by positivity)
    have h₄ : a * ((∑ i ∈ T, R i + w.bound : ℕ) : ℝ) / grid =
        a * ((∑ i ∈ T, R i : ℕ) : ℝ) / grid + a * (w.bound : ℝ) / grid := by
      push_cast
      ring
    rw [hmass]
    linarith

/-- A passing anchor height has, for every anchor choice of the model, an alternative whose
view is realized. -/
theorem anchor_realized {m k : ℕ} (hk : 1 ≤ k) {tp : Spec} {alt : NQ → Spec} {b : Branch}
    (hplain : layeredOK m (halfBound k) k (topHalf k tp) [tp] k b.tabs = true)
    (halt : ∀ t₀ : NQ, 0 < t₀.num → t₀.le (top k) = true →
      alt t₀ ∈ anchorSpecs m (anchorArity t₀)) {an : Anchor}
    (hok : anchorOK m (halfBound k) k (topHalf k tp) tp an = true) :
    ∃ q ∈ (anchorViews m tp b an).zip an.alts, Realized m k tp alt q.1 := by
  simp only [anchorOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hnum, htop⟩, hlen⟩, halts⟩ := hok
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem (halt an.height hnum htop)
  have hp' : p < an.alts.length := hlen ▸ hp
  have hpz : p < ((anchorSpecs m (anchorArity an.height)).zip an.alts).length := by
    rw [List.length_zip]
    exact lt_min hp hp'
  have hq := halts _ (List.getElem_mem hpz)
  simp only [List.getElem_zip, hpe, altOK] at hq
  have hpv : p < (anchorViews m tp b an).length := by
    unfold anchorViews
    rw [List.length_map]
    exact hpz
  have hpvz : p < ((anchorViews m tp b an).zip an.alts).length := by
    rw [List.length_zip]
    exact lt_min hpv hp'
  refine ⟨_, List.getElem_mem hpvz, ?_⟩
  simp only [List.getElem_zip, anchorViews, List.getElem_map, hpe]
  refine ⟨hplain, rfl, Or.inr ⟨Nat.max k (anchorArity an.height), ?_, htop, hq, rfl⟩⟩
  rw [natMax_eq]
  omega

/-- The views of a branch whose tables pass contain, at every anchor height, a view
realized for every anchor choice of the model. -/
theorem branchViews_realized {m k : ℕ} (hk : 1 ≤ k) {tp : Spec} {alt : NQ → Spec}
    {b : Branch} (ht : tablesOK m k tp b = true) (has : anchorsOK m k tp b.anchors = true)
    (halt : ∀ t₀ : NQ, 0 < t₀.num → t₀.le (top k) = true →
      alt t₀ ∈ anchorSpecs m (anchorArity t₀))
    {vs : List View} (hvs : vs ∈ branchViews m tp b) :
    ∃ v ∈ vs, Realized m k tp alt v := by
  have hplain : layeredOK m (halfBound k) k (topHalf k tp) [tp] k b.tabs = true := ht
  rcases List.mem_cons.mp hvs with rfl | hvs
  · exact ⟨plainView tp b, List.mem_singleton_self _, hplain, rfl, Or.inl rfl⟩
  obtain ⟨an, hmem, rfl⟩ := List.mem_map.mp hvs
  obtain ⟨q, hq, hreal⟩ :=
    anchor_realized hk hplain halt (List.all_eq_true.mp has an hmem)
  exact ⟨q.1, (List.of_mem_zip hq).1, hreal⟩

/-- A passing chain of cells bounds the rows of every spacing from its start to the trim. -/
theorem chainOK_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec}
    {views : List (List View)} (hviews : ∀ vs ∈ views, ∃ v ∈ vs, Realized m k tp alt v)
    {a : ℝ} {mass : ℕ → ℝ} (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a)
    {A : NQ} (hA : a ≤ real A) :
    ∀ (lo : NQ) (cs : List Cell), real lo < a →
      chainOK m (halfBound k) k tp views (lowHeight k) A lo cs = true →
      ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i < bandBaseline k
  | lo, [], hlo, hc => by
    have := le_real (show A.le lo = true from hc)
    linarith
  | lo, c :: cs, hlo, hc => by
    simp only [chainOK, Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨⟨-, hrows⟩, hup⟩, hdown⟩, hmatch⟩, hrest⟩ := hc
    rcases le_or_gt a (real c.hi) with hhi | hhi
    · rcases hvs : views[c.anchor]? with _ | vs
      · rw [hvs] at hmatch
        cases hmatch
      rw [hvs] at hmatch
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at hmatch
      obtain ⟨v, hv, hreal⟩ := hviews vs (List.mem_of_getElem? hvs)
      have hs : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
      have hup' := le_real hup
      have hdown' := le_real hdown
      rw [real_nsmul, real_top] at hup' hdown'
      have hM : ⌊bandJoin k / a⌋₊ = c.rows := by
        rw [Nat.floor_eq_iff (div_nonneg hs ha.le), le_div_iff₀ ha, div_lt_iff₀ ha]
        have hr : (0 : ℝ) ≤ c.rows := Nat.cast_nonneg _
        constructor
        · nlinarith
        · push_cast at hdown'
          nlinarith
      exact cellBound_sound hk hreal hmodel ha hlo.le hhi hM hrows (hmatch.2 v hv)
    · exact chainOK_sound hk hviews hmodel ha hA c.hi cs hhi hrest

end Erdos361.Certificates.BandsCoupled
