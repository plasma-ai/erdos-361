module

public import Erdos361.UpperBound.Rows.Row1.Short
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Anchors.ConductorTail
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row19.ReceiverWindows
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The Row 1 quarter-pair rate

The quarter-pair argument uses the stabilizer of the fourfold pair. At every order where its
rank can exceed two sevenths, the two projected supports have fewer than one fiber of holes in
total. The sum of any two occupied fibers fills its residue from one quarter of the target
onwards. -/

@[expose] public section

open Filter Topology OpenMathAgents
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- The projected rank at a quotient where the quarter-pair cap is exceeded. -/
def quarterPairRank (e : ℕ) : ℕ := 2 + (e - 2 - (2 - e % 2)) / 4

/-- The possible orders of a quarter-pair excess on multiples of 420. -/
def quarterPairOrders : Finset ℕ := {8, 9, 11, 13, 16, 17, 19, 23, 24, 27, 31}

private theorem quarterPair_rank {e r d : ℕ} (he : 0 < e) (hne : ¬ e ∣ 420)
    (hr : 2 * e < 7 * r) (hrd : r ≤ d + 1) (hd : 4 * d + (2 - e % 2) ≤ e + 2) :
    e ∈ quarterPairOrders ∧ r = quarterPairRank e ∧ d = r - 1 ∧ 7 * r < 2 * e + 7 := by
  have he' : e < 35 := by omega
  interval_cases e <;> simp [quarterPairOrders, quarterPairRank] at * <;> omega

private theorem quarterPair_double_card {e : ℕ} [NeZero e] {A B : Finset (ZMod e)}
    (hA : 0 ∈ A) (hB : 0 ∈ B)
    (haper : Aperiodic ((A + B) + (A + B))) : A.card + B.card ≤ (A + B).card + 1 := by
  classical
  let F : Fin 2 → Finset (ZMod e) := ![A, B]
  have hF : sumFinset F = A + B := by
    change ({0} : Finset (ZMod e)) + A + B = A + B
    simp [Finset.singleton_zero]
  have hK := sum_card_le_of_aperiodic (k := 2) (by decide) F
    (fun i => by fin_cases i <;> first | exact ⟨0, hA⟩ | exact ⟨0, hB⟩)
    (by rw [hF]; exact Shared.Aperiodic.of_add haper)
  simpa [hF, F, Fin.sum_univ_two] using hK

/-- A finite violation produces a saturated pair support with a full physical tail on
each of its labels at one quarter of the target. -/
theorem quarterPair_finite_excess {S : AddSubmonoid ℕ} {n y T₁ T₂ : ℕ}
    (h420 : 420 ∣ n) (hn : n ∉ S) (hyS : y ∈ S) (hy : 0 < y) (hT : T₁ ≤ T₂)
    (hbudget : 4 * (T₁ + T₂) + 1 ≤ n + y)
    (hex : 2 * y < 7 * ((rowResidues S y T₁).card + (rowResidues S y T₂).card)) :
    ∃ (e : ℕ) (D : Finset (ZMod e)), 0 < e ∧ e ∈ quarterPairOrders ∧ ¬ e ∣ n ∧
      0 ∈ D ∧ D.card = quarterPairRank e - 1 ∧ (n : ZMod e) ∉ (D + D) + (D + D) ∧
      ∀ z : ℕ, (z : ZMod e) ∈ D → n ≤ 4 * z → z ∈ S := by
  classical
  obtain ⟨e, he, hey, hne, hA, hAB, hmiss, hap, -, hupp, hcap₁, hcap₂⟩ :=
    Row19.halfWordWindowCap_aperiodic (m := 2) hyS hy hn (by decide) hT hbudget
  let _ : NeZero e := ⟨he.ne'⟩
  let A := (rowResidues S y T₁).image (ZMod.cast : ZMod y → ZMod e)
  let B := (rowResidues S y T₂).image (ZMod.cast : ZMod y → ZMod e)
  let D := A + B
  let r := A.card + B.card
  change (0 : ZMod e) ∈ A at hA
  have hB : (0 : ZMod e) ∈ B := hAB hA
  have hD : (0 : ZMod e) ∈ D := by simpa using Finset.add_mem_add hA hB
  have hhalf : (∑ _ : Fin 2, A) + (∑ _ : Fin 2, B) = D + D := by
    simp only [Fin.sum_univ_two, D]
    abel
  change (n : ZMod e) ∉ ((∑ _ : Fin 2, A) + ∑ _ : Fin 2, B) +
    ((∑ _ : Fin 2, A) + ∑ _ : Fin 2, B) at hmiss
  change Aperiodic (((∑ _ : Fin 2, A) + ∑ _ : Fin 2, B) +
    ((∑ _ : Fin 2, A) + ∑ _ : Fin 2, B)) at hap
  change 2 * ((∑ _ : Fin 2, A) + ∑ _ : Fin 2, B).card + halfWordFixedPointCorrection e n ≤ e at hupp
  rw [hhalf] at hmiss hap hupp
  have hEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans h420)
  have hf : halfWordFixedPointCorrection e n = 2 - e % 2 := by
    rcases Nat.even_or_odd e with h | h
    · simp [halfWordFixedPointCorrection, hEven, Nat.not_odd_iff_even.mpr h, Nat.even_iff.mp h]
    · simp [halfWordFixedPointCorrection, h, Nat.odd_iff.mp h]
  rw [hf] at hupp
  have hDA : Aperiodic (D + D) := Shared.Aperiodic.of_add hap
  have hdoub := quarterPair_double_card hD hD hap
  have hfirst := quarterPair_double_card hA hB (by simpa only [D] using hDA)
  have hsecond : 4 * D.card + (2 - e % 2) ≤ e + 2 := by omega
  let L := y / e
  have hL : e * L = y := Nat.mul_div_cancel' hey
  let N := (rowResidues S y T₁).card + (rowResidues S y T₂).card
  have hN : N ≤ r * L := by
    change (rowResidues S y T₁).card ≤ A.card * L at hcap₁
    change (rowResidues S y T₂).card ≤ B.card * L at hcap₂
    dsimp [N, r]
    rw [Nat.add_mul]
    omega
  have hr : 2 * e < 7 * r := by
    by_contra! h
    have hh := (Nat.mul_le_mul_right L h)
    rw [Nat.mul_assoc 2, hL, Nat.mul_assoc 7] at hh
    change 2 * y < 7 * N at hex
    omega
  obtain ⟨heCases, hrank, hDrank, hsmall⟩ :=
    quarterPair_rank he (fun h => hne (h.trans h420)) hr hfirst hsecond
  have hdef : r * L < N + L := by
    have h₁ := Nat.mul_le_mul_right L hsmall.le
    rw [Nat.add_mul, Nat.mul_assoc 2, hL, Nat.mul_assoc 7] at h₁
    change 2 * y < 7 * N at hex
    omega
  have hholes₁ := sum_windowHoles (T := T₁) hyS hy he hey
  have hholes₂ := sum_windowHoles (T := T₂) hyS hy he hey
  change (∑ c ∈ A, (windowHoles S y e T₁ c : ℝ)) =
    A.card * (L : ℝ) - (rowResidues S y T₁).card at hholes₁
  change (∑ c ∈ B, (windowHoles S y e T₂ c : ℝ)) =
    B.card * (L : ℝ) - (rowResidues S y T₂).card at hholes₂
  have hDcard : D.card = quarterPairRank e - 1 :=
    hDrank.trans (congrArg (fun k : ℕ => k - 1) hrank)
  refine ⟨e, D, he, heCases, hne, hD, hDcard, hmiss, ?_⟩
  intro z hz hz₄
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_add.mp hz
  have h₁ := Finset.single_le_sum (f := fun c => (windowHoles S y e T₁ c : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hp
  have h₂ := Finset.single_le_sum (f := fun c => (windowHoles S y e T₂ c : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hq
  have hdefR : (r : ℝ) * L < (N : ℝ) + L := by exact_mod_cast hdef
  have hholesR : (windowHoles S y e T₁ p : ℝ) + windowHoles S y e T₂ q < L := by
    simp only [r, N, Nat.cast_add, add_mul] at hdefR
    linarith
  have hholes : windowHoles S y e T₁ p + windowHoles S y e T₂ q < L := by
    exact_mod_cast hholesR
  have hp' := card_windowFiber_le_div (S := S) he hey T₁ p
  have hq' := card_windowFiber_le_div (S := S) he hey T₂ q
  unfold windowHoles at hholes
  apply mem_of_halfFull_windowFibers (T₁ := T₁) (T₂ := T₂) hyS hy he hey _ hpq.symm (by omega)
  change (windowFiber S y e T₁ p).card ≤ L at hp'
  change (windowFiber S y e T₂ q).card ≤ L at hq'
  omega

/-- A limiting violation retains one quotient and one support at all sufficiently large
targets, and each retained label has a physical tail from `1 / 4`. -/
theorem quarterPair_excess_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbud : 4 * (u + v) ≤ 1 + Y)
    (hex : Y * (2 / 7) < windowMass P Y u + windowMass P Y v) :
    ∃ (e : ℕ) (_ : NeZero e) (b : ZMod e) (D : Finset (ZMod e)),
      e ∈ quarterPairOrders ∧ b ≠ 0 ∧ (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      0 ∈ D ∧ D.card = quarterPairRank e - 1 ∧ b ∉ (D + D) + (D + D) ∧
      ∀ c ∈ D, LabelTail U S e c (1 / 4) := by
  classical
  obtain ⟨T₁, T₂, ht₁, ht₂, ht, hb⟩ := exists_halfWordTrim (m := 2) hP hy (by decide) hu huv
    (by norm_num; exact hbud)
  have hmass₁ := projectedPrefixLimit U S P y Y hP.toIsProfile hy T₁ u ht₁
  have hmass₂ := projectedPrefixLimit U S P y Y hP.toIsProfile hy T₂ v ht₂
  have hstrict := (hy.tendsto.const_mul 2).eventually_lt ((hmass₁.add hmass₂).const_mul 7)
    (by linarith : 2 * Y < 7 * (windowMass P Y u + windowMass P Y v))
  let Good (e n : ℕ) (D : Finset (ZMod e)) : Prop :=
    0 < e ∧ ¬ e ∣ n ∧ 0 ∈ D ∧ D.card = quarterPairRank e - 1 ∧
      (n : ZMod e) ∉ (D + D) + (D + D) ∧
      ∀ z : ℕ, (z : ZMod e) ∈ D → n ≤ 4 * z → z ∈ S n
  have hgood : ∀ᶠ n : ℕ in U, ∃ e ∈ (quarterPairOrders : Set ℕ), ∃ D, Good e n D := by
    filter_upwards [hstrict, hb, h420, hP.omits, hP.le_atTop (eventually_gt_atTop 0), hy.mem,
      hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hx hbn h420n hn hn0 hyn hyn0
    have hy0 : 0 < y n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hyn0
    have hx' : (2 : ℝ) * y n < 7 * ((rowResidues (S n) (y n) (T₁ n)).card +
        (rowResidues (S n) (y n) (T₂ n)).card) := by
      simp only [← add_div, ← mul_div_assoc] at hx
      exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn0)).mp hx
    obtain ⟨e, D, he, hE, hne, hD, hcard, hmiss, htail⟩ :=
      quarterPair_finite_excess h420n hn hyn hy0 (ht n) hbn (by exact_mod_cast hx')
    exact ⟨e, hE, D, he, hne, hD, hcard, hmiss, htail⟩
  obtain ⟨e, heE, hgood⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := U) quarterPairOrders.finite_toSet).mp hgood
  obtain ⟨_, _, he, _⟩ := hgood.exists
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨D, hD⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hgood
  obtain ⟨b, htgt⟩ := eventually_targetLabel U e
  obtain ⟨n, hbn, _, hne, hD₀, hcard, hmiss, _⟩ := (htgt.and hD).exists
  have hb₀ : b ≠ 0 := fun h => hne ((ZMod.natCast_eq_zero_iff n e).mp (hbn.trans h))
  refine ⟨e, inferInstance, b, D, heE, hb₀, htgt, hD₀, hcard, hbn ▸ hmiss, ?_⟩
  intro c hc ε hε
  filter_upwards [hD] with n hn z hz hnear
  apply hn.2.2.2.2.2 z (hz ▸ hc)
  have h₁ := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 4 ≤ 1 / 4 + ε by linarith)
    (Nat.cast_nonneg n)
  exact_mod_cast (show (n : ℝ) ≤ 4 * z by linarith [h₁.trans hnear])

/-- The four possible sets of complement labels, indexed by their number of tail summands. -/
def quarterPairGroups {e : ℕ} (D : Finset (ZMod e)) : Fin 4 → Finset (ZMod e) :=
  ![{0}, D, D + D, (D + D) + D]

/-- The zero group uses the last gap; each other group uses its filled tails. -/
noncomputable def quarterPairHeight (z : ℝ) (j : Fin 4) : ℝ :=
  if j = 0 then z else (j.val : ℝ) / 4

/-- The normalized prefix width rows at the quarter-pair cutoff. -/
structure QuarterPairWidths {e : ℕ} (b : ZMod e) (D T : Finset (ZMod e))
    (z : ℝ) (μ : ZMod e → ℝ) : Prop where
  gap : 0 ≤ z ∧ z ≤ 1 / 4
  nonneg : ∀ r, 0 ≤ μ r
  absent : ∀ r, r ∉ insert 0 T → μ r = 0
  zero : μ 0 ≤ 79 / 280 - z / 2
  site : ∀ r, μ r ≤ 79 / 280
  word : ∀ (k : ℕ) (w : Fin k → ZMod e) (j : Fin 4), (∀ i, w i ∈ T) →
    b - ∑ i, w i ∈ quarterPairGroups D j →
      ∑ i, μ (w i) ≤ k * (79 / 280) - 1 + quarterPairHeight z j

/-- The finite comparison of the normalized quarter-pair supports and prefix widths. -/
def QuarterPairComparison : Prop :=
  ∀ (e d : ℕ) [NeZero e], e ∈ quarterPairOrders → 0 < d → d < e → d ∣ e →
    Nat.gcd 420 e ∣ d → ∀ (D T : Finset (ZMod e)), 0 ∈ D → D.card = quarterPairRank e - 1 →
    (d : ZMod e) ∉ (D + D) + (D + D) → 0 ∉ T →
    (d : ZMod e) ∉ D + insert 0 T + insert 0 T →
    ∀ z μ, QuarterPairWidths (d : ZMod e) D T z μ → ∑ r, μ r ≤ (e : ℝ) / 20

/-- On multiples of 420, a nonzero quotient target is a unit multiple of a positive
proper divisor carrying the class divisibility. -/
private theorem quarterPair_normalize {U : Ultrafilter ℕ} {e : ℕ} [NeZero e] {b : ZMod e}
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hb₀ : b ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d < e ∧ d ∣ e ∧ Nat.gcd 420 e ∣ d ∧
      ∃ f : ZMod e ≃+ ZMod e, f (d : ZMod e) = b := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hbu⟩ := ZMod.eq_unit_mul_divisor b
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hd he
  have hde : d < e := (Nat.le_of_dvd he hd).lt_of_ne
    (fun h => by simp [h] at hbu; contradiction)
  let ψ := ZMod.castHom (Nat.gcd_dvd_right 420 e) (ZMod (Nat.gcd 420 e))
  obtain ⟨n, hn, hndiv⟩ := (hb.and h420).exists
  have hψb : ψ b = 0 := by
    rw [← hn, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left 420 e).trans hndiv)
  have hψd : ψ (d : ZMod e) = 0 := by
    have h := congrArg ψ hbu
    rw [hψb, map_mul] at h
    have hu : IsUnit (ψ (u : ZMod e)) := u.isUnit.map ψ
    exact hu.mul_left_cancel (by rw [← h, mul_zero])
  have hg : Nat.gcd 420 e ∣ d := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rwa [map_natCast] at hψd)
  exact ⟨d, hd₀, hde, hd, hg, { u.mulLeft with map_add' := mul_add _ }, hbu.symm⟩

private theorem quarterPair_map_add {e : ℕ} (f : ZMod e ≃+ ZMod e) (A B : Finset (ZMod e)) :
    (A + B).map f.toEmbedding = A.map f.toEmbedding + B.map f.toEmbedding := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hr
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hp
    exact Finset.mem_add.mpr ⟨f x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
      f y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, (map_add f x y).symm⟩
  · intro hr
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨p + q, Finset.add_mem_add hp hq, map_add f p q⟩

private theorem quarterPair_groupTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a z : ℝ} {e : ℕ} [NeZero e] {D : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hzero : LabelTail U S e 0 z)
    (htail : ∀ r ∈ D, LabelTail U S e r (1 / 4)) (j : Fin 4) {r : ZMod e}
    (hr : r ∈ quarterPairGroups D j) :
    LabelTail U S e r (quarterPairHeight z j) := by
  classical
  have htwo (r : ZMod e) (hr : r ∈ D + D) : LabelTail U S e r (1 / 2) := by
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
    have h := T2.labelTail_add_labelTail hP.le_atTop (by norm_num) (by norm_num)
      (htail p hp) (htail q hq)
    norm_num at h ⊢
    exact h
  fin_cases j
  · have h : r = 0 := by simpa [quarterPairGroups] using hr
    simpa [quarterPairHeight, h] using hzero
  · simpa [quarterPairHeight] using htail r hr
  · have h := htwo r hr
    norm_num [quarterPairHeight] at h ⊢
    exact h
  · obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
    have h := T2.labelTail_add_labelTail hP.le_atTop (by norm_num) (by norm_num)
      (htwo p hp) (htail q hq)
    norm_num [quarterPairHeight] at h ⊢
    exact h

/-- The quarter-pair phase estimate follows from the finite width comparison. -/
theorem quarterPairPhaseCap_of_comparison (hcompare : QuarterPairComparison) : QuarterPairPhaseCap := by
  classical
  intro U S P a Y u v y hP h420 hmass hy hu huv _ hbud
  by_contra! hex
  obtain ⟨e, he, b, D, hE, hb₀, hb, hD₀, hDcard, hmiss, htail⟩ :=
    quarterPair_excess_tail hP h420 hy hu huv hbud hex
  let _ : NeZero e := he
  have he₀ : 0 < e := Nat.pos_of_ne_zero he.ne
  let s : ℝ := 79 / 280
  have hs : 0 ≤ s := by norm_num [s]
  obtain ⟨d, hd₀, hdlt, hdiv, hg, f, hf⟩ := quarterPair_normalize h420 hb hb₀
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  obtain ⟨_, z, hz₀, hzcap, hz, hmissK, htailZ⟩ :=
    Anchors.exists_lastOmittedMultiple U he₀ hP.le_atTop (by norm_num) (htail 0 hD₀)
  have hzero := Anchors.zeroLabelMass_le_of_lastOmission he₀ hP.le_atTop hs hL hz hmissK
  have hzs : z ≤ s := hzcap.trans (by norm_num [s])
  rw [max_eq_left hzs] at hzero
  let D' := D.map f.symm.toEmbedding
  let m := fun r => μ (f r)
  let T := Finset.univ.filter fun r : ZMod e => r ≠ 0 ∧ 0 < m r
  have hDmap : D'.map f.toEmbedding = D := by
    ext r
    constructor
    · intro hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      change f (f.symm p) ∈ D
      simpa only [f.apply_symm_apply] using hp
    · intro hr
      exact Finset.mem_map.mpr ⟨f.symm r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, f.apply_symm_apply r⟩
  have hD'mem (r : ZMod e) (hr : r ∈ D') : f r ∈ D := by
    rw [← hDmap]
    exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
  have hD'₀ : (0 : ZMod e) ∈ D' := Finset.mem_map.mpr ⟨0, hD₀, map_zero f.symm⟩
  have hD'card : D'.card = quarterPairRank e - 1 := by simpa [D'] using hDcard
  have hT₀ : (0 : ZMod e) ∉ T := by simp [T]
  have hT (r : ZMod e) (hr : r ∈ T) : 0 < μ (f r) := (Finset.mem_filter.mp hr).2.2
  have ht (r : ZMod e) (hr : r ∉ insert 0 T) : m r = 0 := by
    apply le_antisymm _ (labelMass_nonneg hL (f r))
    by_contra! hp
    have hr₀ : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    exact hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hp⟩))
  have hsite (r : ZMod e) : m r ≤ s := by
    by_cases hr : 0 < m r
    · obtain ⟨_, _, hlim⟩ := hL.least (f r) hr
      have hl : 0 ≤ lam (f r) := ge_of_tendsto' hlim fun _ => by positivity
      change μ (f r) ≤ s
      linarith [(labelPacking he₀ hP hs hL hr).1]
    · linarith
  have hgroup (j : Fin 4) (r : ZMod e) (hr : r ∈ quarterPairGroups D' j) :
      f r ∈ quarterPairGroups D j := by
    have hmap : (quarterPairGroups D' j).map f.toEmbedding = quarterPairGroups D j := by
      fin_cases j
      · change ({0} : Finset (ZMod e)).map f.toEmbedding = {0}
        rw [Finset.map_singleton]
        change ({f 0} : Finset (ZMod e)) = {0}
        rw [map_zero]
      · exact hDmap
      · change (D' + D').map f.toEmbedding = D + D
        rw [quarterPair_map_add, hDmap]
      · change (D' + D' + D').map f.toEmbedding = D + D + D
        rw [quarterPair_map_add, quarterPair_map_add, hDmap]
    rw [← hmap]
    exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
  have hmiss' : (d : ZMod e) ∉ (D' + D') + (D' + D') := by
    intro h
    have h' : f (d : ZMod e) ∈ ((D' + D') + (D' + D')).map f.toEmbedding :=
      Finset.mem_map.mpr ⟨d, h, rfl⟩
    exact hmiss (by simpa only [hf, quarterPair_map_add, hDmap] using h')
  have hcost (r : ZMod e) (hr : r ∈ insert 0 T) : LabelCost U S e (f r) s := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_zero]
      obtain ⟨w, hw, hbound⟩ := labelCost_zero (l := U) (S := S) e
      exact ⟨w, hw, fun ε hε => (hbound ε hε).mono fun n hn =>
        hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩
    · obtain ⟨w, hw, hbound⟩ := labelCost_of_leastScale hP.le_atTop hL (hT r hr)
      have hle := (labelPacking he₀ hP hs hL (hT r hr)).1
      exact ⟨w, hw, fun ε hε => (hbound ε hε).mono fun n hn =>
        hn.trans (mul_le_mul_of_nonneg_right (by linarith [hT r hr]) (Nat.cast_nonneg n))⟩
  have hmissT : (d : ZMod e) ∉ D' + insert 0 T + insert 0 T := by
    intro h
    obtain ⟨r, hr, q, hq, hrq⟩ := Finset.mem_add.mp h
    obtain ⟨c, hc, p, hp, rfl⟩ := Finset.mem_add.mp hr
    have h₁ := labelTail_add_labelCost (by norm_num) (htail _ (hD'mem c hc)) (hcost p hp)
    have h₂ := labelTail_add_labelCost (by linarith) h₁ (hcost q hq)
    have hh := (congrArg f hrq).trans hf
    rw [map_add, map_add] at hh
    rw [hh] at h₂
    linarith [one_le_of_labelTail_target hP hb h₂, show s = 79 / 280 from rfl]
  have hw : QuarterPairWidths (d : ZMod e) D' T z m := by
    refine ⟨⟨hz₀, hzcap⟩, fun r => labelMass_nonneg hL (f r), ht, ?_, hsite, ?_⟩
    · simpa [m, s] using (show μ 0 ≤ s - z / 2 by linarith)
    · intro k w j hW hhit
      have hmem : f ((d : ZMod e) - ∑ i, w i) ∈ quarterPairGroups D j := hgroup j _ hhit
      rw [map_sub, map_sum, hf] at hmem
      have htail' := quarterPair_groupTail hP htailZ htail j hmem
      have hpos : 0 ≤ quarterPairHeight z j := by
        unfold quarterPairHeight
        split_ifs
        · exact hz₀
        · positivity
      exact labelTailRow hP hL hs he₀ hb (fun i => f (w i)) (fun i => hT _ (hW i)) hpos htail'
  have hle := hcompare e d hE hd₀ hdlt hdiv hg D' T hD'₀ hD'card hmiss' hT₀ hmissT z m hw
  have hsum : ∑ r, m r = (e : ℝ) * P s :=
    (f.toEquiv.sum_comp μ).trans (sum_labelMass hP.toIsProfile hL)
  rw [hsum] at hle
  have hle' : (e : ℝ) * P s ≤ e * (1 / 20) := by
    simpa only [div_eq_mul_inv, one_mul] using hle
  exact (not_le_of_gt hmass)
    ((mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr he₀ : (0 : ℝ) < e)).mp hle')

end Erdos361.Row1
