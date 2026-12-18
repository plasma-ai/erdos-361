module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.Certificates.LowBandsDense.Band5Dividing
import Erdos361.UpperBound.Outer.LowBands.Band5OnsetPhysical
import Erdos361.UpperBound.Outer.LowBands.Band5PureCap
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dense dividing cases of the Band 5 shifted comparison -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense (Support WordSum labelList)
open Certificates.Band5Onset (u)
open Certificates.Band5Dividing (Physical pureCap SpanAllowed widthNum widthDen)

/-- The pure-span caps for a dividing profile, in the scale used by the checked duals. -/
private theorem band5_dividing_spanCaps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ z : ZMod d → ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 42)
    (hL : LabelProfile U S u d μ z) (hZ : PositiveLabelOnsets U S u d A z)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (hdiv : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n)) (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0)
    {i h j : ℕ} (hi : i ∈ band5Labels A (AddEquiv.refl _))
    (hh : 4 ≤ h) (hhit : (h * i) % d = 0)
    (hspan : SpanAllowed d (band5Labels A (AddEquiv.refl _)) i j) :
    42 * μ (i : ZMod d) ≤ pureCap h j := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hu : 0 ≤ u := by norm_num [u]
  have hiA : (i : ZMod d) ∈ A := by simpa using (mem_band5Labels.mp hi).2
  let W : ℝ := u * widthNum j / widthDen j
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hbound : u - z (i : ZMod d) ≤ W := by
    rcases hspan with rfl | ⟨hj, hmiss⟩
    · have hleast := (hZ.bounds hP hu hd hL hiA).1
      have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
      norm_num [W, widthNum, widthDen]
      linarith
    have hj0 : j ≠ 0 := by omega
    have hjd : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hmod : (((j * i) % d : ℕ) : ZMod d) = j • (i : ZMod d) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, nsmul_eq_mul]
    have habs : j • (i : ZMod d) ∉ A := by
      intro h
      refine hmiss (mem_band5Labels.mpr ⟨Nat.mod_lt _ hd, ?_⟩)
      change (((j * i) % d : ℕ) : ZMod d) ∈ A
      rwa [hmod]
    have hspan := band5_span_le_of_absent_pure hP hZ hA hiA (by omega) habs
    have heq : W = u * (1 - 1 / j) := by
      unfold W widthNum widthDen
      rw [ite_eq_right hj0, max_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ j)]
      field_simp [hjd.ne']
      ring
    rwa [heq]
  have hword : h • (i : ZMod d) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← ZMod.natCast_mod]
    simp only [hhit, Nat.cast_zero]
  have hmass := band5_mass_le_of_pure_word hP hu ha hd hdiv hL hA hb hW hbound (by omega) hword
  have hscaled := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 42)
  have hWscale : 42 * (W / 2) = (4 : ℝ) * widthNum j / widthDen j := by
    dsimp [W, u]
    ring
  have hwidth : 42 * band5PureWidth h W = (5 : ℝ) / h := by
    rw [band5PureWidth, ite_eq_right (by omega)]
    ring
  have hheight : 42 * (u - 1 / h) = (8 : ℝ) - 42 / h := by unfold u; ring
  rw [mul_max_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num),
    hWscale, hwidth, hheight] at hscaled
  exact hscaled

/-- **Actual majority at dividing order twelve or sixteen.** The checked dividing duals
bound the profile when the shifted support remains aperiodic in the original dividing
order. -/
theorem band5_dividing_majority_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 5 / 42)
    {d : ℕ} (hd : d = 12 ∨ d = 16) (hn : ∀ᶠ n : ℕ in U, d ∣ n) {r : ZMod d}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ∧
      Support d 3 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊))
    (hsparse : ∀ e : ℕ, 0 < e → e < d → ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) → ¬ e ∣ n →
      ∀ q : ZMod e, 2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
        leastPositive (S n) / e) :
    P (4 / 21) ≤ 1 / 42 := by
  have hd0 : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  let : NeZero d := ⟨hd0.ne'⟩
  have hu : 0 ≤ u := by norm_num [u]
  have hfib := hrow.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have hdiv := hrow.mono fun _ h => h.2.1
  have hx := hrow.mono fun _ h => And.intro h.1 h.2.1
  have hmiss := eventually_not_wordSum_of_halfFull hP hu (k := 3) hd0 (by norm_num [u]) hfib
  have hb := hn.mono fun n h => (ZMod.natCast_eq_zero_iff n d).mpr h
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U fun n => rowResidues (S n) d ⌊u * n⌋₊
  obtain ⟨n, ⟨-, -, hcard, hS⟩, hW, hAn, hbn⟩ := (hrow.and (hmiss.and (hA.and hb))).exists
  change Support d 3 (rowResidues (S n) d ⌊u * n⌋₊) at hS
  rw [hAn] at hS
  rw [hAn, hbn, zero_sub] at hW
  change leastPositive (S n) / d <
    2 * (windowFiber (S n) (leastPositive (S n)) d ⌊u * n⌋₊ r).card at hcard
  have hrn : r ∈ rowResidues (S n) d ⌊u * n⌋₊ := by
    apply mem_rowResidues_of_windowFiber (x := leastPositive (S n))
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hcard
    exact Nat.not_lt_zero _ hcard
  have hr : r ∈ A := hAn ▸ hrn
  have hr0 : r ≠ 0 := fun h => hW ⟨[], by simp, by simp, by simp [h]⟩
  obtain ⟨μ, z, hL, hZ, hz⟩ := exists_band5_labelOnsets hP hu hA hx ⟨r, hr, hr0⟩
  let σ : ZMod d ≃+ ZMod d := AddEquiv.refl _
  have hlabels : band5Labels A σ = 0 :: labelList A := by
    simpa [σ] using band5Labels_eq_labelList σ hS.zero_mem
  have hbase := band5_onset_physical_of_profile (σ := σ) (b := 0) (c := 0) (r := r) (by simp [σ]) hP ha
    hL hZ hz hS.zero_mem hA hb hfib hsparse
  have hp : Physical d r.val (band5Labels A σ) a
      (fun j => μ (j : ZMod d)) (fun j => z (j : ZMod d)) := by
    refine ⟨by simpa [σ] using hbase, ?_⟩
    intro i hi h j hh hhit hspan
    exact band5_dividing_spanCaps hP ha hL hZ hA hdiv hb hi hh hhit hspan
  rw [hlabels] at hp
  have hsum := Certificates.Band5Dividing.sum_le_of_support hd hS hr hW hp
  rw [← hlabels] at hsum
  have hprofile := sum_band5Labels hP.toIsProfile hL hA σ
  have hresult : (d : ℝ) * P u ≤ (d : ℝ) / 42 := by
    rwa [show ((band5Labels A σ).map fun j : ℕ => μ (j : ZMod d)).sum = (d : ℝ) * P u by
      simpa [σ] using hprofile] at hsum
  rw [show (d : ℝ) / 42 = (d : ℝ) * (1 / 42) by ring] at hresult
  exact le_of_mul_le_mul_left hresult (by exact_mod_cast hd0)

end Erdos361
