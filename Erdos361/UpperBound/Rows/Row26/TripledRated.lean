module

public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.UpperBound.Rows.Row26.Basic
public import Erdos361.UpperBound.Rows.Row26.TripledPair
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A15.TripledQuotient
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Erdos361.UpperBound.Rows.Row20.ShortTripledExceptional
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Mathlib.Data.Rat.Cast.Order
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rated tripled pairs on multiples of 4620

The physical quotient extraction uses no hypothesis on the score cutoff. This separates the
four scaled pair rates from the cutoff-dependent width comparisons.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row26

open Shared A15

/-- The four strengths of the tripled gate used on the rectangle ranges. -/
inductive TripledStrength where
  | full
  | nineTenths
  | fourFifths
  | threeQuarters
  deriving DecidableEq

def TripledStrength.rate : TripledStrength → ℚ
  | .full => 359 / 1000
  | .nineTenths => 179 / 500
  | .fourFifths => 89 / 250
  | .threeQuarters => 71 / 200

def TripledStrength.width : TripledStrength → ℚ
  | .full => 1
  | .nineTenths => 9 / 10
  | .fourFifths => 4 / 5
  | .threeQuarters => 3 / 4

/-- An actual bounded tripled quotient from a strict rate violation. -/
structure RatedTripledPair (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a t u rate : ℝ) (e : ℕ) where
  smaller : ℕ → ℕ
  larger : ℕ → ℕ
  target : ZMod e
  leftLabels : Finset (ZMod e)
  rightLabels : Finset (ZMod e)
  order_pos : 0 < e
  order_lt : e < 62
  order_not_dvd : ¬ e ∣ 4620
  left_zero : 0 ∈ leftLabels
  right_zero : 0 ∈ rightLabels
  omits : target ∉ tripled leftLabels rightLabels
  aperiodic : Aperiodic (tripled leftLabels rightLabels)
  smaller_limit : Tendsto (fun n => (smaller n : ℝ) / n) U (𝓝 t)
  larger_limit : Tendsto (fun n => (larger n : ℝ) / n) U (𝓝 u)
  left_mass : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (smaller n)).card : ℝ) / n)
    U (𝓝 (windowMass P a t))
  right_mass : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (larger n)).card : ℝ) / n)
    U (𝓝 (windowMass P a u))
  labels : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧ (n : ZMod e) = target ∧
    (rowResidues (S n) (leastPositive (S n)) (smaller n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = leftLabels ∧
    (rowResidues (S n) (leastPositive (S n)) (larger n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = rightLabels
  budget : ∀ᶠ n in U,
    smaller n ≤ larger n ∧ 3 * (smaller n + larger n) + 1 ≤ n + leastPositive (S n)
  excess : rate * a < windowMass P a t + windowMass P a u
  finite_excess : ∀ᶠ n in U, rate * leastPositive (S n) <
    ((rowResidues (S n) (leastPositive (S n)) (smaller n)).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) (larger n)).card

private theorem rated_finite_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ} {rate : ℝ}
    (hrate : 71 / 200 ≤ rate) (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hclass : 4620 ∣ n)
    (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hviol : rate * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∃ e, e < 62 ∧ ¬ e ∣ 4620 ∧ ActualTripledQuotient S n x e T V := by
  obtain ⟨e, hQ⟩ := exists_actualTripledQuotient hn hx hx₀ hbudget
  have hrecord := hQ
  obtain ⟨he₀, he, hmiss, haper, -⟩ := hQ
  have : NeZero x := ⟨hx₀.ne'⟩
  have : NeZero e := ⟨he₀.ne'⟩
  let π := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  let X := (rowResidues S x T).image π
  let Y := (rowResidues S x V).image π
  have hX : (0 : ZMod e) ∈ X := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hY : (0 : ZMod e) ∈ Y := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hC : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  change (n : ZMod e) ∉ tripled X Y at hmiss
  change Aperiodic (tripled X Y) at haper
  have heD : ¬ e ∣ 4620 := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)] at hmiss
    have h₂ : (0 : ZMod e) ∈ (X + Y) + (X + Y) := Finset.mem_add.mpr ⟨0, hC, 0, hC, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, h₂, 0, hC, zero_add _⟩)
  have hXc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x T)
  have hYc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x V)
  simp only [ZMod.card] at hXc hYc
  have hcx : (e : ℝ) * (rowResidues S x T).card ≤ (X.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hXc
  have hcy : (e : ℝ) * (rowResidues S x V).card ≤ (Y.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hYc
  have hlarge : rate * e < (X.card : ℝ) + Y.card := by
    apply lt_of_mul_lt_mul_right (a := (x : ℝ)) _ (Nat.cast_nonneg x)
    have h := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he₀)
    linarith only [h, hcx, hcy]
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, hX⟩ ⟨0, hY⟩ haper hmiss
  have hk' : X.card + Y.card ≤ (e + 1) / 3 + 1 := by omega
  have hquot : (3 : ℝ) * (((e + 1) / 3 : ℕ) : ℝ) ≤ (e : ℝ) + 1 := by
    exact_mod_cast (Nat.mul_div_le (e + 1) 3)
  have hslots : (X.card : ℝ) + Y.card ≤ (((e + 1) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hk'
  have hsmall : (e : ℝ) < 62 := by
    have hrate' := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) e)
    linarith only [hlarge, hquot, hslots, hrate']
  exact ⟨e, by exact_mod_cast hsmall, heD, hrecord⟩

/-- Extract the same actual tripled quotient for every rate at least `71/200`. -/
theorem exists_ratedTripledPair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u rate : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hrate : 71 / 200 ≤ rate)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ht : 0 ≤ t) (htu : t ≤ u) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hviol : rate * a < windowMass P a t + windowMass P a u) :
    ∃ e, Nonempty (RatedTripledPair U S P a t u rate e) := by
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let samples : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hnonneg (i : Fin 6) : 0 ≤ samples i := by
    fin_cases i <;> first | exact ht | exact ht.trans htu
  have hsum : (∑ i, samples i) ≤ 1 + a := by simp [samples, Fin.sum_univ_six]; linarith
  obtain ⟨W, -, hlim, hb, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 samples
    hP.toIsProfile hx hone (by linarith) hnonneg hsum
  have hW (n : ℕ) (i j : Fin 6) (hij : samples i = samples j) : W i n = W j n :=
    le_antisymm (horder i j hij.le n) (horder j i hij.ge n)
  have hbud : ∀ᶠ n in U, W 0 n ≤ W 1 n ∧ 3 * (W 0 n + W 1 n) + 1 ≤ n + x n := by
    filter_upwards [hb] with n hn
    refine ⟨horder 0 1 htu n, ?_⟩
    rw [Fin.sum_univ_six, hW n 2 0 rfl, hW n 3 1 rfl, hW n 4 0 rfl, hW n 5 1 rfl] at hn
    omega
  have hmass' := ((hmass 0).add (hmass 1)).sub (hx.tendsto.const_mul rate)
  have hbig := hmass'.eventually (lt_mem_nhds (sub_pos.mpr hviol))
  have hfinite : ∀ᶠ n in U, rate * (x n : ℝ) <
      ((rowResidues (S n) (x n) (W 0 n)).card : ℝ) + (rowResidues (S n) (x n) (W 1 n)).card := by
    filter_upwards [hbig, hP.le_atTop (eventually_gt_atTop 0)] with n hgt hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hgt' := sub_pos.mp hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt'
  let good (n e : ℕ) := e < 62 ∧ ¬ e ∣ 4620 ∧
    ActualTripledQuotient (S n) n (x n) e (W 0 n) (W 1 n)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hfinite] with n hn hom hxn hbu hv
    exact rated_finite_quotient hrate hom hxn hn.2 hn.1 hbu.2 hv
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 61 := hgood.mono fun _ h => Nat.le_of_lt_succ h.1
  obtain ⟨e, -, hconst⟩ := boundedEventuallyConst U eₙ 61 hstop
  have hgood' : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hc hg
    simpa only [hc] using hg
  have hQ : ∀ᶠ n in U, ActualTripledQuotient (S n) n (x n) e (W 0 n) (W 1 n) :=
    hgood'.mono fun _ hn => hn.2.2
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ := exists_fixed_tripled_labels hQ
  obtain ⟨n, hn⟩ := hgood'.exists
  exact ⟨e, ⟨W 0, W 1, b, X, Y, hn.2.2.1, hn.1, hn.2.1, hX, hY, hmiss, haper,
    hlim 0, hlim 1, hmass 0, hmass 1, hlabels, hbud, hviol, hfinite⟩⟩

/-- The finite orders of the nonspecial rated width comparisons. -/
def TripledStrength.orders : TripledStrength → Finset ℕ
  | .full => insert 25 (insert 50 tripledOrders)
  | .nineTenths => tripledOrders
  | .fourFifths | .threeQuarters => tripledOrders.erase 36

private theorem rate_order (strength : TripledStrength) :
    ∀ e : Fin 62, 0 < e.val → ¬ e.val ∣ 4620 →
      strength.rate * e.val < (((e.val + 1) / 3 : ℕ) : ℚ) + strength.width →
      e.val = 8 ∨ ((e.val = 9 ∨ e.val = 27 ∨ e.val ∈ strength.orders) ∧
        (((e.val + 1) / 3 : ℕ) : ℚ) ≤ strength.rate * e.val) := by
  cases strength <;> decide +kernel

private theorem window_le_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t w : ℝ} {T : ℕ → ℕ} {e : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hw : 0 ≤ w)
    (ht : w = 1 ∨ t ≤ (1 + w) * a) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hB : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B) :
    (e : ℝ) * windowMass P a t ≤ (B.card : ℝ) * (w * a) := by
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_cases hta : t ≤ a
  · unfold windowMass
    rw [hzero t hta, hzero (t - a) (by linarith), sub_self, mul_zero]
    positivity
  let l := max a (t - a)
  have hlt : l ≤ t := max_le (le_of_not_ge hta) (sub_le_self _ ha.le)
  have hl : 0 ≤ l := ha.le.trans (le_max_left _ _)
  have hlen : t - l ≤ w * a := by
    rcases ht with rfl | hcut
    · have h : t - a ≤ l := le_max_right _ _
      linarith only [h]
    · have h : a ≤ l := le_max_left _ _
      linarith only [h, hcut]
  have hPl : P l = P (t - a) := by
    unfold l
    rcases le_total a (t - a) with hs | hs
    · rw [max_eq_right hs]
    · rw [max_eq_left hs, hzero a le_rfl, hzero (t - a) hs]
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hB] with n hn z hz hzn
    rw [← hn.2]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzn, ZMod.cast_natCast hn.1 z⟩
  have h := Row3.window_layer hP hT hlab hl hlt le_rfl
  rw [hPl, ← windowMass, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg _))

/-- Shortening the smaller sample removes extra orders and leaves saturated cores
outside order eight. -/
theorem RatedTripledPair.ranks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} {strength : TripledStrength}
    (Q : RatedTripledPair U S P a t u strength.rate e) (hP : StandingProfile U S P a)
    (ha : 0 < a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (ht : strength = .full ∨ t ≤ (1 + (strength.width : ℝ)) * a) :
    e = 8 ∨ (e ∈ strength.orders ∧
      (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 ∧
      Q.leftLabels.card + Q.rightLabels.card = (e + 1) / 3 + 1) := by
  let _ : NeZero e := ⟨Q.order_pos.ne'⟩
  let w : ℝ := strength.width
  have hw : 0 ≤ w := by cases strength <;> norm_num [w, TripledStrength.width]
  have hw₁ : w ≤ 1 := by cases strength <;> norm_num [w, TripledStrength.width]
  have ht' : w = 1 ∨ t ≤ (1 + w) * a := by
    rcases ht with rfl | h
    · left
      norm_num [w, TripledStrength.width]
    · exact Or.inr h
  have hL := window_le_width hP ha hw ht' Q.smaller_limit (Q.labels.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hR := window_le_width (w := 1) hP ha zero_le_one (Or.inl rfl) Q.larger_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.2⟩)
  have hpos : (0 : ℝ) < e := by exact_mod_cast Q.order_pos
  have hsum : ((strength.rate : ℝ) * e) * a < ((Q.leftLabels.card : ℝ) * w + Q.rightLabels.card) * a := by
    have h := mul_lt_mul_of_pos_left Q.excess hpos
    nlinarith only [hL, hR, h]
  have hsum' := lt_of_mul_lt_mul_right hsum ha.le
  have hX₁ : (1 : ℝ) ≤ Q.leftLabels.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, Q.left_zero⟩
  have hW : (Q.leftLabels.card : ℝ) * w + Q.rightLabels.card ≤
      (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 + w := by
    have h := mul_nonneg (sub_nonneg.mpr hX₁) (sub_nonneg.mpr hw₁)
    nlinarith only [h]
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, Q.left_zero⟩ ⟨0, Q.right_zero⟩ Q.aperiodic Q.omits
  have hk' : Q.leftLabels.card + Q.rightLabels.card ≤ (e + 1) / 3 + 1 := by omega
  have hslots : (Q.leftLabels.card : ℝ) + Q.rightLabels.card ≤ (((e + 1) / 3 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hk'
  have htest : strength.rate * e < (((e + 1) / 3 : ℕ) : ℚ) + strength.width := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast]
    change (strength.rate : ℝ) * e < (((e + 1) / 3 : ℕ) : ℝ) + w
    linarith only [hsum', hW, hslots]
  rcases rate_order strength ⟨e, Q.order_lt⟩ Q.order_pos Q.order_not_dvd htest with h8 | ⟨horders, hsize⟩
  · exact Or.inl h8
  have hsize' : (((e + 1) / 3 : ℕ) : ℝ) ≤ (strength.rate : ℝ) * e := by exact_mod_cast hsize
  have hlarge : (e + 1) / 3 < Q.leftLabels.card + Q.rightLabels.card := by
    exact_mod_cast (show (((e + 1) / 3 : ℕ) : ℝ) < (Q.leftLabels.card : ℝ) + Q.rightLabels.card by
      linarith only [hsize', hsum', hW, hw₁])
  have hcore : (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 := by omega
  have hinputs : Q.leftLabels.card + Q.rightLabels.card = (e + 1) / 3 + 1 := by omega
  obtain ⟨n, hn, -, hbn, -, -⟩ := (hclass.and Q.labels).exists
  have hn₃ := (by decide : 3 ∣ 4620).trans hn
  have hmiss : (n : ZMod e) ∉ tripled Q.leftLabels Q.rightLabels := by rw [hbn]; exact Q.omits
  rcases horders with h9 | h27 | he
  · change e = 9 at h9
    subst e
    exact (hmiss (no_order9_core _ hn₃ (by omega))).elim
  · change e = 27 at h27
    subst e
    exact (hmiss (no_order27_core _ hn₃ (by omega))).elim
  · exact Or.inr ⟨he, hcore, hinputs⟩

/-- The pair occupancy guaranteed at a saturated nonspecial order. -/
def ratedFiber (strength : TripledStrength) (e : ℕ) : ℚ :=
  strength.rate * e - (((e + 1) / 3 : ℕ) : ℚ) + 1

private theorem strength_rank (strength : TripledStrength) :
    ∀ e : Fin 62, e.val ∈ strength.orders → (((e.val + 1) / 3 : ℕ) : ℚ) ≤ strength.rate * e.val := by
  cases strength <;> decide +kernel

/-- The moving-cutoff tail heights read by the left and right width tables. -/
noncomputable def ratedHeight (strength : TripledStrength) (e k : ℕ) (s lower upper : ℝ) : ℝ :=
  if 1 ≤ (k : ℚ) * (2 * ratedFiber strength e - 2) then
    (k : ℝ) * (1 / 3 + (1 / 3 - (ratedFiber strength e : ℝ)) * lower)
  else (k : ℝ) * min ((1 - s) / 2) ((1 + upper) / 3)

/-- The same tail transport serves either cutoff interval. -/
theorem RatedTripledPair.width_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u s lower upper : ℝ} {e k : ℕ} {strength : TripledStrength}
    (Q : RatedTripledPair U S P a t u strength.rate e) (hP : StandingProfile U S P a)
    (hx₀ : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : 0 < a)
    (he : e ∈ strength.orders) (hslots : Q.leftLabels.card + Q.rightLabels.card = (e + 1) / 3 + 1)
    (hlo : lower ≤ a) (hau : a ≤ upper) (hhi : a ≤ (1 - 3 * s) / 2) (hb : 3 * (t + u) ≤ 1 + a)
    (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod e) r (ratedHeight strength e k s lower upper) := by
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hQ : ∀ᶠ n in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (Q.smaller n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q.leftLabels ∧
      (rowResidues (S n) (x n) (Q.larger n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q.rightLabels := by
    filter_upwards [hx₀, Q.labels] with n hn hlabel
    exact ⟨hn, hlabel.1, hlabel.2.2⟩
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = (((e + 1) / 3 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hslots
  have hsat : (((e + 1) / 3 : ℕ) : ℝ) ≤ (strength.rate : ℝ) * e := by
    exact_mod_cast strength_rank strength ⟨e, Q.order_lt⟩ he
  let f : ℝ := ratedFiber strength e
  have hf : f = 2 - ((Q.leftLabels.card : ℝ) + Q.rightLabels.card - (strength.rate : ℝ) * e) := by
    simp only [f, ratedFiber, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one]
    rw [hslots']
    ring
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (strength.rate : ℝ) * e := by
    rw [hslots']
    linarith only [hsat]
  have hf₁ : 1 ≤ f := by linarith only [hf, hsmall]
  obtain ⟨hrough, hshort⟩ := repeated_core_profile_tails Q.order_pos hx hP.le_atTop
    Q.smaller_limit Q.larger_limit Q.left_mass Q.right_mass hQ hsmall Q.excess hk hr
  unfold ratedHeight
  split_ifs with hfit
  · have hfit' : 1 ≤ (k : ℝ) * (2 * f - 2) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hfit
      simpa only [f, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_ofNat] using h
    have hs := hshort (by nlinarith only [hfit', congrArg (fun z : ℝ => (k : ℝ) * 2 * z) hf])
    refine ProfileTail.transport hs ?_ (fun _ h => h)
    rw [← hf]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (α := ℝ) k)
    have h := mul_le_mul_of_nonpos_left hlo (show 1 / 3 - f ≤ 0 by linarith only [hf₁])
    linarith only [h, hb]
  · refine ProfileTail.transport hrough ?_ (fun _ h => h)
    exact mul_le_mul_of_nonneg_left (le_min (by linarith only [hhi, hb]) (by linarith only [hau, hb]))
      (Nat.cast_nonneg _)

/-- The physical width comparisons at a chosen cutoff and admissible lower scale. -/
structure RatedWidths (strength : TripledStrength) (s lower upper : ℝ) : Prop where
  orderEight :
    ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ},
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
      lower ≤ a → a ≤ upper → a ≤ (1 - 3 * s) / 2 → u ≤ s →
      RatedTripledPair U S P a t u strength.rate 8 → P s ≤ bound s
  ordinary :
    ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ} {e : ℕ},
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
      lower ≤ a → a ≤ upper → a ≤ (1 - 3 * s) / 2 → u ≤ s →
      (Q : RatedTripledPair U S P a t u strength.rate e) → e ∈ strength.orders →
      (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels),
        ProfileTail U S (1 : ZMod e) r (ratedHeight strength e k s lower upper)) → P s ≤ bound s

/-- The rated pair gate reduces to the two width comparisons at the actual cutoff. -/
theorem ratedTripledGate_of_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u s lower upper : ℝ} {strength : TripledStrength} (widths : RatedWidths strength s lower upper)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hlo : lower ≤ a) (hau : a ≤ upper) (hhi : a ≤ (1 - 3 * s) / 2) (hex : bound s < P s)
    (ht : 0 ≤ t) (htu : t ≤ u) (hus : u ≤ s) (hb : 3 * (t + u) ≤ 1 + a)
    (hshort : strength = .full ∨ t ≤ (1 + (strength.width : ℝ)) * a) :
    windowMass P a t + windowMass P a u ≤ (strength.rate : ℝ) * a := by
  by_contra! hviol
  have hrate : 71 / 200 ≤ (strength.rate : ℝ) := by cases strength <;> norm_num [TripledStrength.rate]
  obtain ⟨e, ⟨Q⟩⟩ := exists_ratedTripledPair hP ha hrate hclass ht htu hb hviol
  rcases Q.ranks hP ha (hclass.mono fun _ h => h.1) hshort with rfl | ⟨he, hcore, hslots⟩
  · exact hex.not_ge (widths.orderEight hP hclass hlo hau hhi hus Q)
  · refine hex.not_ge (widths.ordinary hP hclass hlo hau hhi hus Q he hcore ?_)
    intro k hk _ r hr
    exact Q.width_tail hP (hclass.mono fun _ h => h.2) ha he hslots hlo hau hhi hb hk hr

/-- At rates at least `179/500`, the existing order-eight comparison applies on both cutoffs. -/
theorem RatedTripledPair.profile_le_of_orderEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u s rate : ℝ} (Q : RatedTripledPair U S P a t u rate 8)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hrate : 179 / 500 ≤ rate) (ha : 0 < a) (hau : a ≤ 1 / 25)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (hu : u ≤ s) : P s ≤ bound s := by
  have hL := window_le_width (w := 1) hP ha zero_le_one (Or.inl rfl) Q.smaller_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hR := window_le_width (w := 1) hP ha zero_le_one (Or.inl rfl) Q.larger_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.2⟩)
  have hx : (8 : ℝ) * (179 / 500) < (Q.leftLabels.card : ℝ) + Q.rightLabels.card := by
    apply lt_of_mul_lt_mul_right (a := a) _ ha.le
    have h := mul_lt_mul_of_pos_left Q.excess (by norm_num : (0 : ℝ) < 8)
    have hweak := mul_le_mul_of_nonneg_right hrate ha.le
    norm_num at hL hR
    linarith only [hL, hR, h, hweak]
  have hslot : 8 * 179 < 500 * (Q.leftLabels.card + Q.rightLabels.card) := by
    exact_mod_cast (show (8 : ℝ) * 179 < 500 * ((Q.leftLabels.card : ℝ) + Q.rightLabels.card) by
      linarith only [hx])
  let Q₈ : Row20.ActualOrderEightPair U S u :=
    ⟨Q.smaller, Q.larger, Q.target, Q.leftLabels, Q.rightLabels, Q.left_zero, Q.right_zero, Q.omits,
      Q.aperiodic, hslot, Q.larger_limit, Q.labels, Q.budget,
      Q.finite_excess.mono fun n hn =>
        (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)).trans_lt hn⟩
  have h420 := hclass.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  have h := Row26.profile_le_of_orderEight Q₈ hP h420 (hclass.mono fun _ h => h.2) hau
    (by linarith only [hs₀]) (by linarith only [hs₁]) hu
  unfold bound
  linarith only [h, hs₁]

/-- The order-eight support classification holds at all four rated thresholds. -/
theorem RatedTripledPair.eight_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u rate : ℝ} (Q : RatedTripledPair U S P a t u rate 8)
    (hP : StandingProfile U S P a) (ha : 0 < a) (hrate : 71 / 200 ≤ rate)
    (hclass : ∀ᶠ n in U, 420 ∣ n) :
    Q.target = 4 ∧ Q.leftLabels = {0} ∧ (Q.rightLabels.card = 2 ∨ Q.rightLabels.card = 3) ∧
      (∀ r ∈ Q.rightLabels, r ≠ 0 → (4 : ZMod 8) * r = 4) ∧
      ∀ r ∈ Q.rightLabels, 4 - r ∉ Q.rightLabels := by
  have hL := window_le_width (w := 1) hP ha zero_le_one (Or.inl rfl) Q.smaller_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hR := window_le_width (w := 1) hP ha zero_le_one (Or.inl rfl) Q.larger_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.2⟩)
  have hx : (8 : ℝ) * (71 / 200) < (Q.leftLabels.card : ℝ) + Q.rightLabels.card := by
    apply lt_of_mul_lt_mul_right (a := a) _ ha.le
    have h := mul_lt_mul_of_pos_left Q.excess (by norm_num : (0 : ℝ) < 8)
    have hweak := mul_le_mul_of_nonneg_right hrate ha.le
    norm_num at hL hR
    linarith only [hL, hR, h, hweak]
  have hslots : 3 ≤ Q.leftLabels.card + Q.rightLabels.card := by
    by_contra! hc
    have h : (Q.leftLabels.card : ℝ) + Q.rightLabels.card ≤ 2 := by
      exact_mod_cast (show Q.leftLabels.card + Q.rightLabels.card ≤ 2 by omega)
    linarith only [hx, h]
  obtain ⟨n, hn, hbu, -, hbn, hXn, hYn⟩ := (hclass.and (Q.budget.and Q.labels)).exists
  have hxy : (0 : ZMod 8) ∈ Q.leftLabels + Q.rightLabels :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  have hxy₂ : (0 : ZMod 8) ∈ (Q.leftLabels + Q.rightLabels) + (Q.leftLabels + Q.rightLabels) :=
    Finset.mem_add.mpr ⟨0, hxy, 0, hxy, zero_add _⟩
  have hb4 : Q.target = 4 := by
    rw [← hbn]
    apply Row20.shortTripled_orderEight_target hn
    intro h8
    apply Q.omits
    rw [← hbn, (ZMod.natCast_eq_zero_iff _ _).mpr h8]
    exact Finset.mem_add.mpr ⟨0, hxy₂, 0, hxy, zero_add _⟩
  have hXY : Q.leftLabels ⊆ Q.rightLabels := by
    rw [← hXn, ← hYn]
    exact Finset.image_subset_image (rowResidues_mono _ _ hbu.1)
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, Q.left_zero⟩ ⟨0, Q.right_zero⟩ Q.aperiodic Q.omits
  have hm := Q.omits
  rw [hb4] at hm
  exact ⟨hb4, Row20.shortTripled_orderEight_slots Q.left_zero hXY hm (by omega) (by omega)⟩

end Erdos361.Row26
