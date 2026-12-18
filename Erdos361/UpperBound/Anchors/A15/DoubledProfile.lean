module

public import Erdos361.UpperBound.Anchors.A15.Contraction
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Full tails from a violating doubled pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

open Shared
open OpenMathAgents (sumFinset)

/-- The pair sum of the two actual projected prefixes in the quotient. -/
noncomputable def doubledCore (S : AddSubmonoid ℕ) (x e T V : ℕ) : Finset (ZMod e) :=
  (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) +
    (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)

/-- Every cross pair in a saturated violating quotient supplies a full physical tail.
The lattice endpoint error is at most `2e` integer sites. -/
theorem saturated_double_finite_tails {S : AddSubmonoid ℕ} {x e T V : ℕ}
    (hx : x ∈ S) (hx₀ : 0 < x) (he₀ : 0 < e) (he : e ∣ x)
    (hrank : 2 * (((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card +
      ((rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)).card) = e + 1)
    (hstrict : (x : ℝ) / 2 < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∀ z : ℕ, (z : ZMod e) ∈ doubledCore S x e T V →
      (T : ℝ) + V - 3 * x / 2 + 2 * e ≤ z → z ∈ S := by
  classical
  let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
  let φ := x / e
  have hφ : (e : ℝ) * φ = x := by exact_mod_cast Nat.mul_div_cancel' he
  have hr : (2 : ℝ) * ((X.card : ℝ) + Y.card) = e + 1 := by exact_mod_cast hrank
  have hholes : (∑ r ∈ X, (windowHoles S x e T r : ℝ)) +
      (∑ r ∈ Y, (windowHoles S x e V r : ℝ)) < (φ : ℝ) / 2 := by
    dsimp only [X, Y]
    rw [sum_windowHoles hx hx₀ he₀ he, sum_windowHoles hx hx₀ he₀ he]
    change (X.card : ℝ) * φ - (rowResidues S x T).card +
      ((Y.card : ℝ) * φ - (rowResidues S x V).card) < (φ : ℝ) / 2
    nlinarith only [hφ, hr, hstrict, congrArg (fun a : ℝ => a * φ) hr]
  intro z hz hheight
  obtain ⟨α, hα, β, hβ, hsum⟩ := Finset.mem_add.mp hz
  let labels : Fin 2 → ZMod e := ![α, β]
  let cutoffs : Fin 2 → ℕ := ![T, V]
  choose w hw using fun i => exists_windowStart he₀ (cutoffs i) x (labels i)
  have hαhole : (windowHoles S x e T α : ℝ) ≤ ∑ r ∈ X, (windowHoles S x e T r : ℝ) :=
    Finset.single_le_sum (fun r _ => Nat.cast_nonneg _) hα
  have hβhole : (windowHoles S x e V β : ℝ) ≤ ∑ r ∈ Y, (windowHoles S x e V r : ℝ) :=
    Finset.single_le_sum (fun r _ => Nat.cast_nonneg _) hβ
  have hsumHole : (∑ i, (windowHoles S x e (cutoffs i) (labels i) : ℝ)) < (φ : ℝ) / 2 := by
    rw [Fin.sum_univ_two]
    change (windowHoles S x e T α : ℝ) + windowHoles S x e V β < (φ : ℝ) / 2
    linarith
  have hsmall : 2 * ∑ i, windowHoles S x e (cutoffs i) (labels i) + 1 ≤ x / e := by
    have h : (2 : ℝ) * ∑ i, (windowHoles S x e (cutoffs i) (labels i) : ℝ) < φ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  have hwle : (∑ i, (w i : ℝ)) ≤ (T : ℝ) + V - 2 * x + 2 * e := by
    have h₀ : (w 0 : ℝ) ≤ (T : ℝ) - x + e := by exact_mod_cast (hw 0).2.2
    have h₁ : (w 1 : ℝ) ≤ (V : ℝ) - x + e := by exact_mod_cast (hw 1).2.2
    rw [Fin.sum_univ_two]
    linarith
  have hholecost : (e : ℝ) * ∑ i, (windowHoles S x e (cutoffs i) (labels i) : ℝ) ≤ x / 2 := by
    have h := mul_le_mul_of_nonneg_left hsumHole.le (Nat.cast_nonneg (α := ℝ) e)
    linarith only [h, hφ]
  refine filledTails S x e 2 cutoffs labels w hx he₀ he (Or.inl rfl) hw
    (by simpa using hsmall) z (by simpa [Fin.sum_univ_two, labels] using hsum.symm) ?_
  exact_mod_cast (show (∑ i, (w i : ℝ)) +
    (e : ℝ) * ∑ i, (windowHoles S x e (cutoffs i) (labels i) : ℝ) ≤ z by linarith)

/-- The stabilizer quotient of the budgeted doubled word at a strict cap violation. -/
structure ActualSaturatedDoubledQuotient (S : AddSubmonoid ℕ) (n x e T V : ℕ) : Prop where
  /-- The quotient has positive order. -/
  positive : 0 < e
  /-- The quotient order divides the physical period. -/
  period_dvd : e ∣ x
  /-- The target is omitted by the doubled word in the quotient. -/
  omission : (n : ZMod e) ∉ doubledCore S x e T V + doubledCore S x e T V
  /-- The doubled image is aperiodic. -/
  aperiodic : Aperiodic (doubledCore S x e T V + doubledCore S x e T V)
  /-- The original doubled word is the full pullback of its image. -/
  pullback : ∀ z : ZMod x, z ∈ doubledCore S x x T V + doubledCore S x x T V ↔
    (z.cast : ZMod e) ∈ doubledCore S x e T V + doubledCore S x e T V
  /-- The core has exactly one of each nonfixed reflected pair. -/
  core_rank : 2 * (doubledCore S x e T V).card + 1 = e
  /-- The two input images reach the rank allowed by the core. -/
  input_rank : 2 * (((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card +
    ((rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)).card) = e + 1

private theorem sumFinset_doubled {e : ℕ} (X Y : Finset (ZMod e)) :
    sumFinset (![X, Y, X, Y] : Fin 4 → Finset (ZMod e)) = (X + Y) + (X + Y) := by
  change 0 + X + Y + X + Y = (X + Y) + (X + Y)
  simp [add_assoc]

private theorem odd_not_dvd_420_ge_nine {e : ℕ} (hodd : Odd e) (hndvd : ¬ e ∣ 420) :
    9 ≤ e := by
  by_contra! h
  interval_cases e <;> first | (exact hndvd (by decide)) | norm_num [Nat.odd_iff] at hodd

/-- A strict finite cap violation creates an actual odd saturated quotient.
The positive size of the violating margin bounds its order. -/
theorem finite_violation_has_doubled_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ} {η : ℝ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hclass : 420 ∣ n)
    (hbudget : 2 * (T + V) + 1 ≤ n + x) (hη : 0 < η)
    (hviol : (1 / 2 + η) * (x : ℝ) < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∃ e : ℕ, 9 ≤ e ∧ (2 : ℝ) * η * e < 1 ∧ ¬ e ∣ 420 ∧
      ActualSaturatedDoubledQuotient S n x e T V := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let cuts : Fin 4 → ℕ := ![T, V, T, V]
  let W : Fin 4 → Finset (ZMod x) := fun i => rowResidues S x (cuts i)
  have hW (i : Fin 4) : (W i).Nonempty := ⟨0, zero_mem_rowResidues S x (cuts i)⟩
  have hmiss : (n : ZMod x) ∉ sumFinset W := by
    apply wordOmission S n x 4 cuts hn hx hx₀
    simp [cuts, Fin.sum_univ_four]
    omega
  obtain ⟨e, he, he₀, hpre, hap, _, _, hsize⟩ := kneserZModQuotient x 4 W (by decide) hW
  have : NeZero e := ⟨he₀.ne'⟩
  let π : ZMod x → ZMod e := ZMod.cast
  let A := rowResidues S x T
  let B := rowResidues S x V
  let X := A.image π
  let Y := B.image π
  let C := X + Y
  have hW' : W = ![A, B, A, B] := by funext i; fin_cases i <;> rfl
  have hWimage : (fun i => (W i).image π) = ![X, Y, X, Y] := by funext i; fin_cases i <;> rfl
  have hsum : sumFinset W = (A + B) + (A + B) := by rw [hW', sumFinset_doubled]
  have hsum' : sumFinset (fun i => (W i).image π) = C + C := by rw [hWimage, sumFinset_doubled]
  change ∀ z : ZMod x, z ∈ sumFinset W ↔ π z ∈ sumFinset (fun i => (W i).image π) at hpre
  change Aperiodic (sumFinset (fun i => (W i).image π)) at hap
  have hmiss' := mt (hpre (n : ZMod x)).mpr hmiss
  rw [show π (n : ZMod x) = n from ZMod.cast_natCast he n, hsum'] at hmiss'
  rw [hsum, hsum'] at hpre
  rw [hsum'] at hap
  have hX : (0 : ZMod e) ∈ X := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x T, ZMod.cast_zero⟩
  have hY : (0 : ZMod e) ∈ Y := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x V, ZMod.cast_zero⟩
  have hclass' : ¬ e ∣ 420 := by
    intro he420
    have hb := (ZMod.natCast_eq_zero_iff n e).mpr (he420.trans hclass)
    have hc0 : 0 ∈ C := Finset.mem_add.mpr ⟨0, hX, 0, hY, by simp⟩
    apply hmiss'
    rw [hb]
    exact Finset.mem_add.mpr ⟨0, hc0, 0, hc0, by simp⟩
  have hrank : X.card + Y.card ≤ C.card + 1 := by
    have h := sum_card_le_of_aperiodic (k := 2) (by decide) (![X, Y] : Fin 2 → Finset (ZMod e))
      (fun i => by fin_cases i <;> first | exact ⟨0, hX⟩ | exact ⟨0, hY⟩)
      (show Aperiodic (0 + X + Y) by simpa [C] using Aperiodic.of_add hap)
    change (∑ i, ((![X, Y] : Fin 2 → Finset (ZMod e)) i).card) ≤
      (0 + X + Y).card + (2 - 1) at h
    simpa [Fin.sum_univ_two, C] using h
  have hxc := hsize (0 : Fin 4)
  have hyc := hsize (1 : Fin 4)
  change A.card * e ≤ X.card * x at hxc
  change B.card * e ≤ Y.card * x at hyc
  have hxR : (A.card : ℝ) * e ≤ (X.card : ℝ) * x := by exact_mod_cast hxc
  have hyR : (B.card : ℝ) * e ≤ (Y.card : ℝ) * x := by exact_mod_cast hyc
  have he' : (0 : ℝ) < e := by exact_mod_cast he₀
  have hlarge : (1 / 2 + η) * (e : ℝ) < (X.card : ℝ) + Y.card := by
    have hh := mul_lt_mul_of_pos_right hviol he'
    have hh' : ((1 / 2 + η) * (e : ℝ)) * x < ((X.card : ℝ) + Y.card) * x := by
      dsimp only [A, B] at hxR hyR
      nlinarith only [hh, hxR, hyR]
    exact lt_of_mul_lt_mul_right hh' (Nat.cast_nonneg x)
  have hgt : e < 2 * (X.card + Y.card) := by
    exact_mod_cast (show (e : ℝ) < 2 * ((X.card : ℝ) + Y.card) by
      nlinarith only [hlarge, mul_pos hη he'])
  have hhalf := halfWordZMod e n C hmiss'
  have hodd : Odd e := by
    rcases Nat.even_or_odd e with heven | hodd
    · have hneven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hclass)
      have hh := hhalf.2 heven hneven
      omega
    · exact hodd
  have htop := hhalf.1 hodd
  have hC : 2 * C.card + 1 = e := by omega
  have hR : 2 * (X.card + Y.card) = e + 1 := by omega
  have hR' : (2 : ℝ) * ((X.card : ℝ) + Y.card) = e + 1 := by exact_mod_cast hR
  refine ⟨e, odd_not_dvd_420_ge_nine hodd hclass', by nlinarith only [hlarge, hR'], hclass',
    ⟨he₀, he, hmiss', hap, ?_, hC, hR⟩⟩
  intro z
  simpa only [doubledCore, ZMod.cast_id', Finset.image_id] using hpre z

/-- A strict projected mass excess at a budgeted pair yields an eventually fixed
contracted tail support. Its physical tail begins at the sum of the cutoffs minus
three halves of the period scale, up to a vanishing normalized error. -/
theorem exists_contracted_doubled_tails_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t u : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y)
    (hclass : ∀ᶠ n in U, 420 ∣ n) (ht : 0 ≤ t) (hu : 0 ≤ u) (hbudget : 2 * (t + u) ≤ 1 + Y)
    (hstrict : Y / 2 < windowMass P Y t + windowMass P Y u) :
    ∃ (d : ℕ) (L : Finset (ZMod d)) (b : ZMod d) (θ : ℕ → ℝ),
      9 ≤ d ∧ ¬ d ∣ 420 ∧ 0 ∈ L ∧ 2 * L.card + 1 = d ∧ b ∉ L + L ∧ ContractedTailRanks L b ∧
      Tendsto (fun n : ℕ => θ n / n) U (𝓝 0) ∧
      ∀ᶠ n : ℕ in U, d ∣ y n ∧ (n : ZMod d) = b ∧
        ∀ z : ℕ, (z : ZMod d) ∈ L → (t + u - 3 * Y / 2) * n + θ n ≤ z → z ∈ S n := by
  classical
  let gap := windowMass P Y t + windowMass P Y u - Y / 2
  let η := gap / (2 * Y)
  have hY := hy.pos
  have hg : 0 < gap := sub_pos.mpr hstrict
  have hη : 0 < η := div_pos hg (by positivity)
  have hprod : η * (2 * Y) = gap :=
    div_mul_cancel₀ _ (by positivity : (2 * Y : ℝ) ≠ 0)
  have hgap : (1 / 2 + η) * Y < windowMass P Y t + windowMass P Y u := by
    dsimp only [gap] at hprod hg
    nlinarith only [hprod, hg]
  have hn₀ : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hy₀ : ∀ᶠ n in U, 0 < y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
    by_contra! h
    have hz : y n = 0 := by omega
    simp [hz] at hn
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let samples : Fin 4 → ℝ := ![t, u, t, u]
  have hs₀ (i : Fin 4) : 0 ≤ samples i := by fin_cases i <;> first | exact ht | exact hu
  have hs : ∑ i, samples i ≤ 1 + Y := by simp [samples, Fin.sum_univ_four]; linarith
  obtain ⟨W, _, hlim, hb, horder, hmass⟩ := inwardTrim U S P y Y (fun n => n) 1 4 samples
    hP.toIsProfile hy hone (by linarith [hy.pos]) hs₀ hs
  have hW (n : ℕ) (i j : Fin 4) (hij : samples i = samples j) : W i n = W j n :=
    le_antisymm (horder i j hij.le n) (horder j i hij.ge n)
  have hbud : ∀ᶠ n in U, 2 * (W 0 n + W 1 n) + 1 ≤ n + y n := by
    filter_upwards [hb] with n hn
    rw [Fin.sum_univ_four, hW n 2 0 rfl, hW n 3 1 rfl] at hn
    omega
  have hgap' := ((hmass 0).add (hmass 1)).sub (hy.tendsto.const_mul (1 / 2 + η))
  have hlarge : ∀ᶠ n : ℕ in U, (1 / 2 + η) * (y n : ℝ) <
      (rowResidues (S n) (y n) (W 0 n)).card + (rowResidues (S n) (y n) (W 1 n)).card := by
    filter_upwards [hgap'.eventually (lt_mem_nhds (sub_pos.mpr hgap)), hn₀] with n hn hn'
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
    have h := sub_pos.mp hn
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hnR] at h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * η))
  let good (n e : ℕ) :=
    e ≤ N ∧ ActualSaturatedDoubledQuotient (S n) n (y n) e (W 0 n) (W 1 n)
  have hex : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hy.mem, hy₀, hbud, hlarge] with n hcn hno hyn hyp hbn hl
    obtain ⟨e, _, he, _, hquot⟩ := finite_violation_has_doubled_quotient hno hyn hyp hcn hbn hη hl
    have hep : (e : ℝ) < 1 / (2 * η) := (lt_div_iff₀ (by linarith : 0 < 2 * η)).mpr
      (by simpa only [mul_comm] using he)
    exact ⟨e, by exact_mod_cast (hep.trans hN).le, hquot⟩
  let e₀ (n : ℕ) := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (e₀ n) := by
    filter_upwards [hex] with n hn
    simpa only [e₀, dite_eq_left hn] using hn.choose_spec
  obtain ⟨e, _, he⟩ := boundedEventuallyConst U e₀ N (hgood.mono fun _ h => h.1)
  have hfixed : ∀ᶠ n in U, ActualSaturatedDoubledQuotient (S n) n (y n) e (W 0 n) (W 1 n) := by
    filter_upwards [he, hgood] with n hn hg
    exact hn ▸ hg.2
  have : NeZero e := ⟨hfixed.exists.choose_spec.positive.ne'⟩
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U (fun n =>
    doubledCore (S n) (y n) e (W 0 n) (W 1 n))
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n : ℕ => (n : ZMod e))
  obtain ⟨n, hn, hCn, hbn⟩ := (hfixed.and (hC.and hb)).exists
  have hC₀ : 0 ∈ C := by
    rw [← hCn, doubledCore]
    exact Finset.mem_add.mpr
      ⟨0, Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩,
        0, Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩, by simp⟩
  have hCr := hn.core_rank
  have hCo := hn.omission
  rw [hCn] at hCr hCo
  rw [hbn] at hCo
  obtain ⟨d, L, hd, hd₀, hL₀, hLr, hLo, hLrank, hpull⟩ :=
    exists_contracted_doubled_support C b hC₀ hCr hCo
  have hb' : ∀ᶠ n : ℕ in U, (n : ZMod d) = b.cast := by
    filter_upwards [hb] with n hn
    have h := congrArg (ZMod.cast : ZMod e → ZMod d) hn
    rwa [ZMod.cast_natCast hd n] at h
  have hd420 : ¬ d ∣ 420 := by
    intro h
    obtain ⟨n, hn, hz⟩ := (hclass.and hb').exists
    have hzero := (ZMod.natCast_eq_zero_iff n d).mpr (h.trans hn)
    have hb0 : (b.cast : ZMod d) = 0 := hz.symm.trans hzero
    apply hLo
    rw [hb0]
    exact Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, by simp⟩
  let k : ℝ := t + u - (3 / 2 : ℝ) * Y
  let θ (n : ℕ) := (W 0 n : ℝ) + W 1 n - (3 / 2 : ℝ) * y n + 2 * e - k * n
  have hθ : Tendsto (fun n => θ n / n) U (𝓝 0) := by
    have herr := (tendsto_const_div_atTop_nhds_zero_nat ((2 : ℝ) * e)).mono_left hP.le_atTop
    have h := ((((hlim 0).add (hlim 1)).sub (hy.tendsto.const_mul (3 / 2 : ℝ))).add herr).sub
      (tendsto_const_nhds (x := k))
    change Tendsto _ _ (𝓝 (k + 0 - k)) at h
    rw [add_zero, sub_self] at h
    refine h.congr' ?_
    filter_upwards [hn₀] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [θ]
    simp only [sub_div, add_div, mul_div_assoc, div_self hn'.ne', mul_one]
  refine ⟨d, L, b.cast, θ, odd_not_dvd_420_ge_nine ⟨L.card, by omega⟩ hd420,
    hd420, hL₀, hLr, hLo, hLrank, hθ, ?_⟩
  filter_upwards [hfixed, hC, hb', hy.mem, hy₀, hlarge] with n hn hCn hbn hyn hypos hl
  refine ⟨hd.trans hn.period_dvd, hbn, ?_⟩
  intro z hz hzθ
  have hz' : (z : ZMod e) ∈ C := by
    apply hpull
    rwa [ZMod.cast_natCast hd z]
  have hstrict : (y n : ℝ) / 2 <
      (rowResidues (S n) (y n) (W 0 n)).card + (rowResidues (S n) (y n) (W 1 n)).card := by
    nlinarith only [hl, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (y n))]
  apply saturated_double_finite_tails hyn hypos hn.positive hn.period_dvd hn.input_rank hstrict z
    (hCn.symm ▸ hz')
  dsimp [θ, k] at hzθ
  linarith

end Erdos361.A15
