module

public import Erdos361.UpperBound.Anchors.A11.Statement
public import Erdos361.UpperBound.Rows.Row25.HighTarget
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Anchors.A11.Row25
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The mixed-word quotient for Row 25

The two prefix supports are nested. The same quotient bounds the full
word and the word made from the floor halves of its multiplicities.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The sumset of a family is the pointwise sum of its supports. -/
theorem high_sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {h : ℕ} (A : Fin h → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | h + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, high_sumFinset_eq_sum]

/-- The sumset of an appended pair of families is the sum of their sumsets. -/
theorem high_sumFinset_append {G : Type} [AddCommMonoid G] [DecidableEq G] {h k : ℕ}
    (A : Fin h → Finset G) (B : Fin k → Finset G) :
    sumFinset (Fin.append A B) = sumFinset A + sumFinset B := by
  simp only [high_sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The fixed points excluded by reflection about an even target. -/
def high_fixedPoints (e : ℕ) : ℕ := 2 - e % 2

/-- The half-word rank budget in the quotient of the original word. -/
theorem high_halfRank {e n h k : ℕ} [NeZero e] (hn : Even n)
    {A B : Finset (ZMod e)} (hA : (0 : ZMod e) ∈ A) (hB : (0 : ZMod e) ∈ B)
    (haper : Aperiodic (h • A + k • B)) (hmiss : (n : ZMod e) ∉ h • A + k • B) :
    0 < h / 2 + k / 2 →
      2 * (h / 2 * (A.card - 1) + k / 2 * (B.card - 1) + 1) + high_fixedPoints e ≤ e := by
  classical
  intro hpos
  let C : Fin (h / 2 + k / 2) → Finset (ZMod e) :=
    Fin.append (fun _ => A) (fun _ => B)
  let X := sumFinset C
  let Y := (h % 2) • A + (k % 2) • B
  have hX : X = (h / 2) • A + (k / 2) • B := by
    simp only [X, C, high_sumFinset_append, T2.constant_sumFinset]
  have hXY : X + X + Y = h • A + k • B := by
    have hh : h / 2 + h / 2 + h % 2 = h := by omega
    have hk : k / 2 + k / 2 + k % 2 = k := by omega
    calc
      X + X + Y = (h / 2 + h / 2 + h % 2) • A +
          (k / 2 + k / 2 + k % 2) • B := by
        simp only [hX, Y, add_nsmul]
        abel
      _ = _ := by rw [hh, hk]
  have hY : (0 : ZMod e) ∈ Y := by
    simpa only [nsmul_zero, add_zero] using Finset.add_mem_add
      (Finset.nsmul_mem_nsmul (n := h % 2) hA) (Finset.nsmul_mem_nsmul (n := k % 2) hB)
  have hXmiss : (n : ZMod e) ∉ X + X := fun hz =>
    hmiss (by simpa only [hXY, add_zero] using Finset.add_mem_add hz hY)
  have hXYaper : Aperiodic (X + X + Y) := by rwa [hXY]
  have hXaper : Aperiodic X := Aperiodic.of_add (Aperiodic.of_add hXYaper)
  have hC0 (i : Fin (h / 2 + k / 2)) : (0 : ZMod e) ∈ C i := by
    refine Fin.addCases (motive := fun j => (0 : ZMod e) ∈ C j)
      (fun _ => ?_) (fun _ => ?_) i
    · simpa [C] using hA
    · simpa [C] using hB
  have hK := sum_card_le_of_aperiodic hpos C (fun i => ⟨0, hC0 i⟩) hXaper
  have hcard : ∑ i, (C i).card = h / 2 * A.card + k / 2 * B.card := by
    simp [C, Fin.sum_univ_add]
  have hApos := Finset.card_pos.mpr ⟨0, hA⟩
  have hBpos := Finset.card_pos.mpr ⟨0, hB⟩
  have hAr : (h / 2) * (A.card - 1) + h / 2 = h / 2 * A.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hApos]
  have hBr : (k / 2) * (B.card - 1) + k / 2 = k / 2 * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hBpos]
  rw [hcard] at hK
  change _ ≤ X.card + _ at hK
  rcases Nat.mod_two_eq_zero_or_one e with he | he
  · have hhalf := (halfWordZMod e n X hXmiss).2 (Nat.even_iff.mpr he) hn
    simp only [high_fixedPoints, he, Nat.sub_zero]
    omega
  · have hhalf := (halfWordZMod e n X hXmiss).1 (Nat.odd_iff.mpr he)
    simp only [high_fixedPoints, he]
    omega

/-- A strict real budget permits untrimmed cutoffs in the integer word. -/
theorem high_floorBudget (hP : StandingProfile U S P a) {y τ : ℕ → ℕ} {Y v : ℝ}
    (hy : IsActualPeriod U S y Y) (hτ : Tendsto (fun n => (τ n : ℝ) / n) U (𝓝 v))
    {h : ℕ} {t : Fin h → ℝ} (ht : ∀ i, 0 ≤ t i) (hbudget : ∑ i, t i < v + Y) :
    ∀ᶠ n : ℕ in U, (∑ i, ⌊t i * (n : ℝ)⌋₊) + 1 ≤ τ n + y n := by
  have hT (i : Fin h) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (ht i)))
  have hsum : Tendsto (fun n : ℕ => ((∑ i, ⌊t i * (n : ℝ)⌋₊ : ℕ) : ℝ) / n) U (𝓝 (∑ i, t i)) := by
    simpa only [Nat.cast_sum, Finset.sum_div] using
      (tendsto_finsetSum Finset.univ fun i _ => hT i)
  have hlimit : Tendsto (fun n => (τ n + (y n : ℝ)) / n) U (𝓝 (v + Y)) := by
    simpa only [add_div] using hτ.add hy.tendsto
  filter_upwards [A1.eventually_lt_of_tendsto hP.le_atTop hsum hlimit hbudget] with n hn
  have hn' : (∑ i, ⌊t i * n⌋₊) < τ n + y n := by exact_mod_cast hn
  omega

/-- Data in the finite alternative of a word on two nested windows. -/
structure HighMixedRanks (e h k r b : ℕ) : Prop where
  order_pos : 0 < e
  order_omits : ¬ e ∣ 4620
  rank_pos : 1 ≤ b
  rank_nested : b ≤ r
  full : h * (r - 1) + k * (b - 1) + 2 ≤ e
  half : 0 < h / 2 + k / 2 →
    2 * (h / 2 * (r - 1) + k / 2 * (b - 1) + 1) + high_fixedPoints e ≤ e
  short : (e = 8 ∨ e = 9) → 6 ≤ h + k → b = 1

/-- The bounded orders 8 and 9 have only the zero label in the shorter support
when the whole word has at least six slots. -/
theorem high_short_rank {e h k : ℕ} {b : ZMod e} {A B : Finset (ZMod e)}
    (hb : b ≠ 0) (hdiv : Nat.gcd 4620 e ∣ b.val)
    (hB : (0 : ZMod e) ∈ B) (hBA : B ⊆ A) (hmiss : b ∉ h • A + k • B)
    (he : e = 8 ∨ e = 9) (hhk : 6 ≤ h + k) : B.card = 1 := by
  have hmiss' : b ∉ (h + k) • B := by
    rw [add_nsmul]
    exact fun h => hmiss ((Finset.add_subset_add (Finset.nsmul_subset_nsmul_left hBA)
      (Finset.Subset.refl _)) h)
  have hzero (r : ZMod e) (hr : r ∈ B) : r = 0 := by
    by_contra hne
    rcases he with rfl | rfl
    · have key : ∀ r b : ZMod 8, r ≠ 0 → b ≠ 0 → 4 ∣ b.val →
          ∃ i : Fin 7, (i.val : ZMod 8) * r = b := by decide
      obtain ⟨i, hi⟩ := key r b hne hb (by simpa [show Nat.gcd 4620 8 = 4 by decide] using hdiv)
      exact hmiss' (hi ▸ Row3.natCast_mul_mem_nsmul hB hr (by omega))
    · have key : ∀ r b : ZMod 9, r ≠ 0 → b ≠ 0 → 3 ∣ b.val →
          ∃ i : Fin 7, (i.val : ZMod 9) * r = b := by decide
      obtain ⟨i, hi⟩ := key r b hne hb (by simpa [show Nat.gcd 4620 9 = 3 by decide] using hdiv)
      exact hmiss' (hi ▸ Row3.natCast_mul_mem_nsmul hB hr (by omega))
  have hB' : B = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB, hzero⟩
  rw [hB', Finset.card_singleton]

/-- A budgeted mixed word either has the uninflated full and half bounds or a
fixed quotient, with physical packing of both windows. An available A11
width bound gives the order floor when four top slots are present. -/
theorem high_mixedWord_with_orderFloor (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) {t u : ℝ} (hu : a ≤ u) (hut : u ≤ t)
    {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hbudget : (h : ℝ) * t + (k : ℝ) * u < 1 + a) :
    ((h : ℝ) * windowMass P a t + (k : ℝ) * windowMass P a u ≤ a ∧
      ((h / 2 : ℕ) : ℝ) * windowMass P a t + ((k / 2 : ℕ) : ℝ) * windowMass P a u ≤ a / 2) ∨
    ∃ e r b : ℕ, HighMixedRanks e h k r b ∧
      windowMass P a t * e ≤ r * min a (t - a) ∧
      windowMass P a u * e ≤ b * min a (u - a) ∧
      (∀ {D : ℕ} {a₀ C : ℝ}, A11.FourFullWidthBound D t a₀ C →
        (∀ᶠ n in U, D ∣ n) → a₀ ≤ a → C < P t → 4 ≤ h → 64 ≤ e) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hmass (v : ℝ) : 0 ≤ windowMass P a v :=
    ((windowMassBounds U S P x a hP.toIsProfile hx).2.2 v).1
  rcases le_or_gt ((h : ℝ) * windowMass P a t + (k : ℝ) * windowMass P a u) a with hlow | hhigh
  · refine Or.inl ⟨hlow, ?_⟩
    have hh' : (2 : ℝ) * ((h / 2 : ℕ) : ℝ) ≤ h := by exact_mod_cast (by omega : 2 * (h / 2) ≤ h)
    have hk' : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
    nlinarith only [hlow, mul_le_mul_of_nonneg_right hh' (hmass t),
      mul_le_mul_of_nonneg_right hk' (hmass u)]
  let v : Fin (h + k) → ℝ := Fin.append (fun _ => t) (fun _ => u)
  let T (i : Fin (h + k)) (n : ℕ) := ⌊v i * n⌋₊
  have hv (i : Fin (h + k)) : 0 ≤ v i := by
    refine Fin.addCases (motive := fun j => 0 ≤ v j) (fun _ => ?_) (fun _ => ?_) i
    · simpa [v] using ha.le.trans (hu.trans hut)
    · simpa [v] using ha.le.trans hu
  have hT (i : Fin (h + k)) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (v i)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hv i)))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hb := high_floorBudget hP hx hone hv
    (by simpa [v, Fin.sum_univ_add, nsmul_eq_mul] using hbudget)
  have hn (i j : Fin (h + k)) (hij : v i ≤ v j) : ∀ᶠ n in U, T i n ≤ T j n :=
    Eventually.of_forall fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg n))
  obtain ⟨e, q, C, he, hq0, hfix, h0, hmiss, haper, hr, hnest, -⟩ :=
    surplusWord hP (h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn) hx
      (by omega) hT hb hn (by simpa [v, Fin.sum_univ_add, nsmul_eq_mul] using hhigh)
  let _ : NeZero e := ⟨by omega⟩
  let i : Fin (h + k) := Fin.castAdd k ⟨0, hh⟩
  let j : Fin (h + k) := Fin.natAdd h ⟨0, hk⟩
  let A := C i
  let B := C j
  have hvA (z : Fin h) : v (Fin.castAdd k z) = t := by simp only [v, Fin.append_left]
  have hvB (z : Fin k) : v (Fin.natAdd h z) = u := by simp only [v, Fin.append_right]
  have hi : v i = t := hvA ⟨0, hh⟩
  have hj : v j = u := hvB ⟨0, hk⟩
  have hCA (z : Fin h) : C (Fin.castAdd k z) = A := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvA, hi])) (hnest _ _ (by rw [hi, hvA]))
  have hCB (z : Fin k) : C (Fin.natAdd h z) = B := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvB, hj])) (hnest _ _ (by rw [hj, hvB]))
  have hC : C = Fin.append (fun _ => A) (fun _ => B) := by
    funext z
    refine Fin.addCases (motive := fun z => C z = Fin.append (fun _ : Fin h => A)
      (fun _ : Fin k => B) z) (fun z => ?_) (fun z => ?_) z
    · simpa using hCA z
    · simpa using hCB z
  have hsum : sumFinset C = h • A + k • B := by
    rw [hC, high_sumFinset_append, T2.constant_sumFinset, T2.constant_sumFinset]
  rw [hsum] at hmiss haper
  have hA : (0 : ZMod e) ∈ A := h0 i
  have hB : (0 : ZMod e) ∈ B := h0 j
  have hBA : B ⊆ A := hnest j i (by simpa only [hi, hj] using hut)
  have hBpos := Finset.card_pos.mpr ⟨0, hB⟩
  have hApos := Finset.card_pos.mpr ⟨0, hA⟩
  have hcard : ∑ z, (C z).card = h * A.card + k * B.card := by
    rw [hC]
    simp [Fin.sum_univ_add]
  rw [hcard] at hr
  have hAr : h * (A.card - 1) + h = h * A.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hApos]
  have hBr : k * (B.card - 1) + k = k * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hBpos]
  have hfixA := hfix.mono fun _ hn => And.intro hn.1 (hn.2.2 i)
  have hfixB := hfix.mono fun _ hn => And.intro hn.1 (hn.2.2 j)
  obtain ⟨n, hnD, -, hnq, -⟩ := (h4620.and hfix).exists
  have hnd : ¬ e ∣ 4620 := fun h => hq0 (hnq.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans hnD)))
  have hdiv : Nat.gcd 4620 e ∣ q.val := by
    rw [← hnq, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hnD)
  have hnEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hnD)
  refine Or.inr ⟨e, A.card, B.card, ⟨by omega, hnd, hBpos, Finset.card_le_card hBA,
    by omega, high_halfRank hnEven hA hB haper (by rwa [hnq]),
    high_short_rank hq0 hdiv hB hBA hmiss⟩, ?_, ?_, ?_⟩
  · exact high_window_le_of_support hP ha.le ha.le (hu.trans hut)
      (by simpa only [hi] using hT i) hfixA
  · exact high_window_le_of_support hP ha.le ha.le hu (by simpa only [hj] using hT j) hfixB
  · intro D a₀ C hFloor hClass ha' hexcess hh4
    by_contra! he'
    let F := (A + A) + (A + A)
    let G := (h - 4) • A + k • B
    have hword : h • A + k • B = F + G := by
      have hh' : 4 + (h - 4) = h := Nat.add_sub_of_le hh4
      have hfour : (4 : ℕ) • A = F := by
        rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
      calc h • A + k • B = (4 + (h - 4)) • A + k • B := by rw [hh']
        _ = F + G := by simp only [add_nsmul, hfour, G, add_assoc]
    have hG : (0 : ZMod e) ∈ G := by
      simpa only [G, nsmul_zero, add_zero] using Finset.add_mem_add
        (Finset.nsmul_mem_nsmul (n := h - 4) hA) (Finset.nsmul_mem_nsmul (n := k) hB)
    have hFourMiss : q ∉ F := fun hq =>
      hmiss (by simpa only [hword, add_zero] using Finset.add_mem_add hq hG)
    have hFourAper : Aperiodic F := Aperiodic.of_add (by rwa [← hword])
    have hlabels : ∀ᶠ n : ℕ in U, (n : ZMod e) = q ∧ rowResidues (S n) e ⌊t * n⌋₊ = A := by
      filter_upwards [hfix] with n hn
      refine ⟨hn.2.1, ?_⟩
      rw [← image_cast_rowResidues (S := S n) hn.1 ⌊t * n⌋₊]
      simpa only [T, hi] using hn.2.2 i
    exact hexcess.not_ge (A11.fourFull_order_floor hFloor hP
      hClass ha' (hu.trans hut) (by omega) hx (by linarith) (hfix.mono fun _ hn => hn.1)
      hlabels hFourAper hFourMiss)

/-- The mixed-word disjunction with the Row 25 four-slot order floor. -/
theorem high_mixedWord (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) {t u : ℝ} (hu : a ≤ u) (hut : u ≤ t)
    {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hbudget : (h : ℝ) * t + (k : ℝ) * u < 1 + a) :
    ((h : ℝ) * windowMass P a t + (k : ℝ) * windowMass P a u ≤ a ∧
      ((h / 2 : ℕ) : ℝ) * windowMass P a t + ((k / 2 : ℕ) : ℝ) * windowMass P a u ≤ a / 2) ∨
    ∃ e r b : ℕ, HighMixedRanks e h k r b ∧
      windowMass P a t * e ≤ r * min a (t - a) ∧
      windowMass P a u * e ≤ b * min a (u - a) ∧
      (41 / 180 ≤ t → t ≤ 47 / 200 → 1 / 40 ≤ a → bound t < P t → 4 ≤ h → 64 ≤ e) := by
  rcases high_mixedWord_with_orderFloor hP h4620 ha hu hut hh hk hbudget with
    hl | ⟨e, r, b, hR, h₀, h₁, hFloor⟩
  · exact Or.inl hl
  · exact Or.inr ⟨e, r, b, hR, h₀, h₁, fun ht ht' ha' he hh' =>
      hFloor (A11.fourFullWidthBound_row25 ht ht') h4620 ha' he hh'⟩

end Erdos361.Row25
