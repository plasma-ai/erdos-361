module

public import Erdos361.Certificates.BandsCoupled.BranchSound
public import Erdos361.UpperBound.Outer.Bands.CoupledSamples
public import Erdos361.UpperBound.Outer.Bands.Mixed
public import Erdos361.UpperBound.Outer.Bands.PhysicalRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical rows of a coupled branch

The corrected physical rows at the band join satisfy the coupled row model of a branch.
Each projection bound of the model comes from a rank of a higher physical row: a bounded or
diverging scalar projection, or a fixed projection with its class count. The joint densities
are the CRT pair caps, and every row and pair of rows has its own missing index from the
pure and mixed Kneser words. The half conditions are supplied by the caller.
-/

@[expose] public section

namespace Erdos361

open Certificates Certificates.BandsCoupled
open Certificates.BandsScalar (real le_real real_top)

/-- The literal pair cap is the CRT pair cap. -/
theorem pairCap_eq (b₀ b j₀ j : ℕ) : pairCap b₀ b j₀ j = crtPairCap b₀ b j₀ j := by
  change cond ((j₀ / b₀).blt (j / b)) (j₀ * b) (cond ((j / b).blt (j₀ / b₀)) (b₀ * j)
    (j₀ / b₀ * b₀ * b + j₀ % b₀ * (j % b))) = crtPairCap b₀ b j₀ j
  unfold crtPairCap
  cases h₁ : (j₀ / b₀).blt (j / b)
  · have h₁' : ¬ j₀ / b₀ < j / b := fun h => by simp [Nat.blt_eq.mpr h] at h₁
    cases h₂ : (j / b).blt (j₀ / b₀)
    · have h₂' : ¬ j / b < j₀ / b₀ := fun h => by simp [Nat.blt_eq.mpr h] at h₂
      simp only [h₁', h₂', Bool.cond_false, ite_false]
    · simp only [h₁', Nat.blt_eq.mp h₂, Bool.cond_false, Bool.cond_true, ite_false, ite_true]
  · simp only [Nat.blt_eq.mp h₁, Bool.cond_true, ite_true]

/-- The CRT pair cap is at most `j₀ (b + j)`. -/
theorem crtPairCap_le (b₀ b j₀ j : ℕ) : crtPairCap b₀ b j₀ j ≤ j₀ * (b + j) := by
  unfold crtPairCap
  dsimp only
  split_ifs with h₁ h₂
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · have hb : b₀ ≤ j₀ := by
      by_contra h
      have h₀ : j₀ / b₀ = 0 := Nat.div_eq_of_lt (by omega)
      rw [h₀] at h₂
      exact Nat.not_lt_zero _ h₂
    calc b₀ * j ≤ j₀ * j := Nat.mul_le_mul_right _ hb
      _ ≤ j₀ * (b + j) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · have h₃ : j₀ / b₀ * b₀ ≤ j₀ := Nat.div_mul_le_self j₀ b₀
    have h₄ : j₀ % b₀ ≤ j₀ := Nat.mod_le j₀ b₀
    have h₅ : j % b ≤ j := Nat.mod_le j b
    calc j₀ / b₀ * b₀ * b + j₀ % b₀ * (j % b) ≤ j₀ * b + j₀ * j :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h₃) (Nat.mul_le_mul h₄ h₅)
      _ = j₀ * (b + j) := by ring

/-- The joint density of a fixed projection is its CRT pair cap over the lcm. -/
theorem fixed_dens_eq {d₀ j₀ d j : ℕ} (hd₀ : 0 < d₀) :
    (Spec.fixed d₀ j₀).dens d j =
      (crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j : ℝ) / Nat.lcm d₀ d := by
  have hg : (0 : ℝ) < Nat.gcd d₀ d := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hd₀
  have hgl : ((Nat.gcd d₀ d : ℕ) : ℝ) * (Nat.lcm d₀ d : ℕ) = (d₀ : ℝ) * d := by
    exact_mod_cast Nat.gcd_mul_lcm d₀ d
  simp only [Spec.dens, jointNum, pairCap_eq, Nat.mul_eq, Nat.cast_mul]
  rw [← hgl, mul_comm (Nat.gcd d₀ d : ℝ) (Nat.lcm d₀ d : ℝ), mul_div_mul_right _ _ hg.ne']
  rfl

/-- The strip density of a fixed projection is its joint density. -/
theorem fixed_stripDens_eq {d₀ j₀ d j : ℕ} :
    (Spec.fixed d₀ j₀).stripDens d j = (Spec.fixed d₀ j₀).dens d j := rfl

/-- The value of a literal fraction. -/
theorem real_ofFrac (j : ℕ) {d : ℕ} (hd : 0 < d) : real (NQ.ofFrac j d) = (j : ℝ) / d := by
  simp only [BandsScalar.real, NQ.val_ofFrac j hd, Rat.cast_div, Rat.cast_natCast]

/-- The value of a literal integer. -/
theorem real_ofNat (j : ℕ) : real (NQ.ofNat j) = j := by
  simp only [BandsScalar.real, NQ.val_ofNat, Rat.cast_natCast]

/-- The value of a literal reciprocal. -/
theorem real_reciprocal (h : ℕ) : real (BandsScalar.reciprocal h) = 1 / (h : ℝ) := by
  simp only [BandsScalar.reciprocal, BandsScalar.real, NQ.val_divNat, NQ.val_ofNat,
    Rat.cast_div, Rat.cast_natCast, Nat.cast_one, Rat.cast_one]

/-- The class count of a projection is at most its index. -/
theorem projectedBandRow_card_le (S : AddSubmonoid ℕ) (x Y : ℕ) {d : ℕ} (hd : 0 < d) :
    (projectedBandRow S x Y d).card ≤ d := by
  let : NeZero d := ⟨hd.ne'⟩
  exact (Finset.card_le_univ _).trans_eq (ZMod.card d)

/-- A Kneser rank bound gives at most the class bound. -/
theorem le_classBound {h d j : ℕ} (hh : 0 < h) (hjd : j ≤ d) (hr : h * (j - 1) + 2 ≤ d) :
    j ≤ classBound h d := by
  change j ≤ min ((d - 2) / h).succ d
  have : j - 1 ≤ (d - 2) / h := (Nat.le_div_iff_mul_le hh).mpr (by rw [Nat.mul_comm]; omega)
  exact le_min (by omega) hjd

/-- A physical row mass is at most its row count over `n`. -/
theorem bandRowMass_le_card (S : AddSubmonoid ℕ) (n x E i : ℕ) :
    bandRowMass S n x E i ≤ ((rowResidues S x (E - i * x)).card : ℝ) / n := by
  unfold bandRowMass
  split_ifs
  · exact le_rfl
  · positivity

/-- A physical row mass is nonnegative. -/
theorem bandRowMass_nonneg (S : AddSubmonoid ℕ) (n x E i : ℕ) : 0 ≤ bandRowMass S n x E i := by
  unfold bandRowMass
  split_ifs <;> positivity

/-- A row count bound by `J / d` of the row normalizes to a mass bound. -/
theorem bandRowMass_le_of_card {S : AddSubmonoid ℕ} {n x E i : ℕ} (hn : 0 < n) {d J : ℝ}
    (hd : 0 < d) (h : ((rowResidues S x (E - i * x)).card : ℝ) * d ≤ J * x) :
    bandRowMass S n x E i ≤ ((x : ℝ) / n) * (J / d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (bandRowMass_le_card S n x E i).trans ?_
  rw [div_le_iff₀ hn']
  have e : (x : ℝ) / n * (J / d) * n = J * x / d := by field_simp
  rw [e, le_div_iff₀ hd]
  exact h

/-- A corrected mass is nonnegative. -/
theorem correctedBandRowMass_nonneg (S : AddSubmonoid ℕ) (k n x E D i : ℕ) :
    0 ≤ correctedBandRowMass S k n x E D i := le_max_left _ _

/-- A nonterminal bound up to the density error bounds the corrected mass. -/
theorem corrected_le_of {S : AddSubmonoid ℕ} {k n x E D i : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (h : bandRowMass S n x E i ≤ v + (x : ℝ) / n / D) :
    correctedBandRowMass S k n x E D i ≤ v := by
  unfold correctedBandRowMass
  refine max_le hv ?_
  have : (0 : ℝ) ≤ if i = ⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1 then (D : ℝ) / n else 0 := by
    split_ifs <;> positivity
  linarith

/-- A terminal bound up to the rounding error bounds the corrected terminal mass. -/
theorem corrected_last_le_of {S : AddSubmonoid ℕ} {k n x E D : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (h : bandRowMass S n x E (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) ≤ v + (D : ℝ) / n) :
    correctedBandRowMass S k n x E D (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) ≤ v := by
  unfold correctedBandRowMass
  refine max_le hv ?_
  rw [ite_eq_left rfl]
  have : (0 : ℝ) ≤ (x : ℝ) / n / D := by positivity
  linarith

/-- The corrected terminal mass times the projection index is at most the actual strip
width times the projected class bound when the rounding correction covers all classes. -/
theorem correctedBandRowMass_last_mul_le_projection {S : AddSubmonoid ℕ} {k n x E d D J : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hd : 0 < d) (hdx : d ∣ x) (hE : E ≤ ⌊bandJoin k * n⌋₊) (hJD : J ≤ D)
    (hproj : let a := (x : ℝ) / n; let M := ⌊bandJoin k / a⌋₊
      (projectedBandRow S x (E - (M - 1) * x) d).card ≤ J) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    (d : ℝ) * correctedBandRowMass S k n x E D (M - 1) ≤ (bandJoin k - M * a) * J := by
  intro a M
  have ha : 0 < a := by dsimp [a]; positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : 0 ≤ bandJoin k - M * a := sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by
    unfold bandJoin bandBaseline
    positivity)))
  have hround : (J : ℝ) / n ≤ (D : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hJD) (by positivity)
  rw [mul_comm (d : ℝ)]
  apply (le_div_iff₀ hdR).mp
  rw [← mul_div_assoc']
  exact corrected_last_le_of (mul_nonneg hw (by positivity))
    ((bandRowMass_last_le_projection hn hx hxS hmin hd hdx hE hproj).trans
      (add_le_add le_rfl hround))

/-- A corrected mass is at most the physical mass. -/
theorem corrected_le_bandRowMass (S : AddSubmonoid ℕ) (k n x E D i : ℕ) :
    correctedBandRowMass S k n x E D i ≤ bandRowMass S n x E i := by
  unfold correctedBandRowMass
  refine max_le (bandRowMass_nonneg S n x E i) ?_
  have : (0 : ℝ) ≤ (x : ℝ) / n / D + if i = ⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1 then
      (D : ℝ) / n else 0 := by
    split_ifs <;> positivity
  linarith

/-- The projected classes are the image of the row. -/
theorem projectedBandRow_eq_image (S : AddSubmonoid ℕ) (x Y d : ℕ) :
    projectedBandRow S x Y d = (rowResidues S x Y).image (ZMod.cast : ZMod x → ZMod d) := by
  unfold projectedBandRow
  congr

/-- Joint densities are nonnegative. -/
theorem Spec.dens_nonneg (sp : Spec) (d j : ℕ) : 0 ≤ sp.dens d j := by
  cases sp with
  | scalar c s => exact real_nonneg c
  | fixed d₀ j₀ => unfold Spec.dens; positivity

/-- Strip densities are nonnegative. -/
theorem Spec.stripDens_nonneg (sp : Spec) (d j : ℕ) : 0 ≤ sp.stripDens d j := by
  cases sp with
  | scalar c s => exact real_nonneg s
  | fixed d₀ j₀ => unfold Spec.stripDens; positivity

/-- Own densities are nonnegative. -/
theorem ownDens_nonneg (J : ℕ) (half : List ℕ) (d j : ℕ) : 0 ≤ ownDens J half d j := by
  unfold ownDens
  positivity

/-- The physical source of a projection bound at a row height `Y₀`: a scalar projection of
index at most `D` whose density is at most the cap, a reciprocal scalar projection of index
at least `D`, or a fixed projection with at most its class count. -/
def SpecSource (S : AddSubmonoid ℕ) (x Y₀ D : ℕ) : Spec → Prop
  | .scalar c s => ∃ d, d ∣ x ∧ 0 < d ∧ 1 ≤ (projectedBandRow S x Y₀ d).card ∧
      ((d ≤ D ∧ ((projectedBandRow S x Y₀ d).card : ℝ) / d ≤ real c ∧ real c ≤ real s) ∨
        (D ≤ d ∧ ∃ h : ℕ, 0 < h ∧ real c = 1 / (h : ℝ) ∧ real s = 1 ∧
          h * ((projectedBandRow S x Y₀ d).card - 1) + 2 ≤ d))
  | .fixed d₀ j₀ => d₀ ∣ x ∧ 0 < d₀ ∧ j₀ ≤ d₀ ∧ 2 * d₀ * ownBound ≤ D ∧
      (projectedBandRow S x Y₀ d₀).card ≤ j₀

/-- A row below the source height of a projection bound obeys its cap up to `a/D`. -/
theorem specSource_cap {S : AddSubmonoid ℕ} {n x E Y₀ D i : ℕ} {sp : Spec} (hn : 0 < n)
    (hx : 0 < x) (hD : 0 < D) (hsp : SpecSource S x Y₀ D sp) (hY : E - i * x ≤ Y₀) :
    bandRowMass S n x E i ≤ (x : ℝ) / n * real sp.cap + (x : ℝ) / n / D := by
  have ha : (0 : ℝ) ≤ (x : ℝ) / n := by positivity
  have he : (0 : ℝ) ≤ (x : ℝ) / n / D := by positivity
  cases sp with
  | scalar c s =>
    obtain ⟨d, hdx, hd, hj, ⟨-, hc, -⟩ | ⟨hdD, h, hh, hc, -, hr⟩⟩ := hsp
    · have hm := bandRowMass_le_rank (i := i) (E := E) hn hx hd hdx
        (Finset.card_le_card (projectedBandRow_mono S x d hY))
      have := mul_le_mul_of_nonneg_left hc ha
      simp only [Spec.cap]
      linarith
    · have hm := bandRowMass_le_rank (i := i) (E := E) hn hx hd hdx
        (Finset.card_le_card (projectedBandRow_mono S x d hY))
      have hrat := rankRatio_le_recip_add hh hd hj hr
      have hrec : (1 : ℝ) / d ≤ 1 / D :=
        one_div_le_one_div_of_le (by exact_mod_cast hD) (by exact_mod_cast hdD)
      have hsum : 1 / (h : ℝ) + 1 / d ≤ 1 / (h : ℝ) + 1 / D := by linarith
      have := mul_le_mul_of_nonneg_left (hrat.trans hsum) ha
      simp only [Spec.cap]
      rw [hc]
      have e : (x : ℝ) / n * (1 / (h : ℝ) + 1 / D) =
          (x : ℝ) / n * (1 / (h : ℝ)) + (x : ℝ) / n / D := by
        ring
      linarith
  | fixed d₀ j₀ =>
    obtain ⟨hdx, hd, -, -, hj⟩ := hsp
    have hm := bandRowMass_le_rank (i := i) (E := E) hn hx hd hdx
      ((Finset.card_le_card (projectedBandRow_mono S x d₀ hY)).trans hj)
    simp only [Spec.cap]
    rw [real_ofFrac _ hd]
    linarith

/-- The terminal row below the source height of a projection bound obeys its strip cap up
to `D/n`. -/
theorem specSource_strip {S : AddSubmonoid ℕ} {k n x E Y₀ D : ℕ} {sp : Spec} (hn : 0 < n)
    (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hD : 0 < D)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hsp : SpecSource S x Y₀ D sp)
    (hY : E - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) * x ≤ Y₀) :
    bandRowMass S n x E (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) ≤
      (bandJoin k - ⌊bandJoin k / ((x : ℝ) / n)⌋₊ * ((x : ℝ) / n)) * real sp.strip +
        (D : ℝ) / n := by
  set a := (x : ℝ) / n
  set M := ⌊bandJoin k / a⌋₊
  set w := bandJoin k - M * a
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := by positivity
  have hw : 0 ≤ w := sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by
    unfold bandJoin bandBaseline
    positivity)))
  have hproj {d J : ℕ} (hd : 0 < d) (hdx : d ∣ x)
      (hJ : (projectedBandRow S x (E - (M - 1) * x) d).card ≤ J) :
      bandRowMass S n x E (M - 1) ≤ w * ((J : ℝ) / d) + (J : ℝ) / n :=
    bandRowMass_last_le_projection hn hx hxS hmin hd hdx hE hJ
  cases sp with
  | scalar c s =>
    obtain ⟨d, hdx, hd, hj, ⟨hdD, hc, hcs⟩ | ⟨-, h, -, -, hs, -⟩⟩ := hsp
    · have hm := hproj hd hdx (Finset.card_le_card (projectedBandRow_mono S x d hY))
      have h₁ := mul_le_mul_of_nonneg_left (hc.trans hcs) hw
      have h₂ : ((projectedBandRow S x Y₀ d).card : ℝ) / n ≤ (D : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast
          (projectedBandRow_card_le S x Y₀ hd).trans hdD) hn'.le
      simp only [Spec.strip]
      linarith
    · have hsite : bandRowMass S n x E (M - 1) ≤ w + 1 / (n : ℝ) :=
        bandRowMass_last_le_site hn hx hxS hmin hE
      have h₂ : (1 : ℝ) / n ≤ (D : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hD) hn'.le
      simp only [Spec.strip]
      rw [hs]
      linarith
  | fixed d₀ j₀ =>
    obtain ⟨hdx, hd, hjd, hD₂, hj⟩ := hsp
    have hm := hproj hd hdx ((Finset.card_le_card (projectedBandRow_mono S x d₀ hY)).trans hj)
    have hD₀ : d₀ ≤ D := le_trans (by unfold ownBound; omega) hD₂
    have h₂ : (j₀ : ℝ) / n ≤ (D : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjd.trans hD₀) hn'.le
    simp only [Spec.strip]
    rw [real_ofFrac _ hd]
    linarith

/-- A row below the source height of a projection bound obeys its joint density with an
own index up to `a/D`. -/
theorem specSource_dens {S : AddSubmonoid ℕ} {n x E Y₀ D i d j : ℕ} {sp : Spec} (hn : 0 < n)
    (hx : 0 < x) (hD : 0 < D) (hsp : SpecSource S x Y₀ D sp) (hY : E - i * x ≤ Y₀)
    (hd : 0 < d) (hdx : d ∣ x) (hj : (projectedBandRow S x (E - i * x) d).card ≤ j) :
    bandRowMass S n x E i ≤ (x : ℝ) / n * sp.dens d j + (x : ℝ) / n / D := by
  cases sp with
  | scalar c s => exact specSource_cap hn hx hD hsp hY
  | fixed d₀ j₀ =>
    obtain ⟨h₀x, hd₀, -, -, hj₀⟩ := hsp
    have hc := row_card_mul_lcm_le (S := S) hx hd₀ hd h₀x hdx hY le_rfl hj₀ hj
    have hl : (0 : ℝ) < Nat.lcm d₀ d := by exact_mod_cast Nat.lcm_pos hd₀ hd
    have hc' : ((rowResidues S x (E - i * x)).card : ℝ) * (Nat.lcm d₀ d : ℕ) ≤
        (crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j : ℕ) * (x : ℝ) := by
      exact_mod_cast hc
    have hm := bandRowMass_le_of_card hn hl hc'
    rw [fixed_dens_eq hd₀]
    have : (0 : ℝ) ≤ (x : ℝ) / n / D := by positivity
    linarith

/-- The terminal row below the source height of a projection bound obeys its joint strip
density with an own index below `ownBound` up to `D/n`. -/
theorem specSource_stripDens {S : AddSubmonoid ℕ} {k n x E Y₀ D d j : ℕ} {sp : Spec}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hD : 0 < D)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hsp : SpecSource S x Y₀ D sp)
    (hY : E - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) * x ≤ Y₀) (hd : 0 < d) (hdx : d ∣ x)
    (hdo : d < ownBound)
    (hj : (projectedBandRow S x (E - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) * x) d).card ≤ j)
    (hjd : j ≤ d) :
    bandRowMass S n x E (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) ≤
      (bandJoin k - ⌊bandJoin k / ((x : ℝ) / n)⌋₊ * ((x : ℝ) / n)) * sp.stripDens d j +
        (D : ℝ) / n := by
  cases sp with
  | scalar c s =>
    have h := specSource_strip (sp := .scalar c s) hn hx hxS hmin hD hE hsp hY
    simp only [Spec.strip] at h
    simp only [Spec.stripDens]
    exact h
  | fixed d₀ j₀ =>
    obtain ⟨h₀x, hd₀, hj₀d, hD₀, hj₀⟩ := hsp
    have hm := bandRowMass_last_le_jointProjection (k := k) (E := E) hn hx hxS hmin hd₀ hd h₀x
      hdx hE hj₀ hj hY le_rfl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcap := crtPairCap_le (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j
    have hdg : d / Nat.gcd d₀ d ≤ d := Nat.div_le_self _ _
    have hdd : d / Nat.gcd d₀ d + j ≤ 2 * ownBound := by omega
    have hmul : j₀ * (d / Nat.gcd d₀ d + j) ≤ d₀ * (2 * ownBound) := Nat.mul_le_mul hj₀d hdd
    have hcD : crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j ≤ D := by
      rw [← Nat.mul_assoc, Nat.mul_comm d₀ 2] at hmul
      exact hcap.trans (hmul.trans hD₀)
    have h₂ : (crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j : ℝ) / n ≤ (D : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcD) hn'.le
    rw [fixed_stripDens_eq, fixed_dens_eq hd₀]
    exact hm.trans (by linarith)

/-- The own density of a row, halved under a half condition, bounds its mass. -/
theorem bandRowMass_le_ownDens {S : AddSubmonoid ℕ} {n x E i d j J : ℕ} {half : List ℕ}
    (hn : 0 < n) (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x)
    (hj : (projectedBandRow S x (E - i * x) d).card ≤ j)
    (hhalf : halfAt J half d = true → 2 * (rowResidues S x (E - i * x)).card * d ≤
      (projectedBandRow S x (E - i * x) d).card * x) :
    bandRowMass S n x E i ≤ (x : ℝ) / n * ownDens J half d j := by
  have hj' : (projectedBandRow S x (E - i * x) d).card * x ≤ j * x := Nat.mul_le_mul_right _ hj
  unfold ownDens
  cases hh : halfAt J half d
  · have hc := (row_card_mul_le_projectedBandRow (S := S) (Y := E - i * x) hx hd hdx).trans hj'
    simp only [Bool.cond_false]
    exact bandRowMass_le_of_card hn (by exact_mod_cast hd) (by exact_mod_cast hc)
  · have hc := (hhalf hh).trans hj'
    simp only [Bool.cond_true, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
    refine bandRowMass_le_of_card hn (by positivity) ?_
    have : ((rowResidues S x (E - i * x)).card : ℝ) * (2 * d) =
        ((2 * (rowResidues S x (E - i * x)).card * d : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hc

/-- A row mass is at most the spacing. -/
theorem bandRowMass_le_spacing {S : AddSubmonoid ℕ} {n x E i : ℕ} (hn : 0 < n) (hx : 0 < x) :
    bandRowMass S n x E i ≤ (x : ℝ) / n := by
  have h := bandRowMass_le_rank (S := S) (E := E) (i := i) hn hx one_pos (one_dvd x)
    (projectedBandRow_card_le S x _ one_pos)
  simpa using h

/-- A weighted row count bound gives the same bound on the corrected mass. -/
theorem mul_corrected_le {S : AddSubmonoid ℕ} {k n x E D i : ℕ} (hn : 0 < n) {c J : ℝ}
    (hc : 0 < c) (h : ((rowResidues S x (E - i * x)).card : ℝ) * c ≤ J * x) :
    c * correctedBandRowMass S k n x E D i ≤ (x : ℝ) / n * J := by
  have hm := (corrected_le_bandRowMass S k n x E D i).trans (bandRowMass_le_of_card hn hc h)
  have e : c * ((x : ℝ) / n * (J / c)) = (x : ℝ) / n * J := by field_simp
  calc c * correctedBandRowMass S k n x E D i ≤ c * ((x : ℝ) / n * (J / c)) :=
        mul_le_mul_of_nonneg_left hm hc.le
    _ = _ := e

/-- A sampled row lies below the height of its numerical row. -/
theorem rowTop_le {k n x E i : ℕ} (hn : 0 < n) (hx : 0 < x) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hi : i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊) :
    ((E - i * x : ℕ) : ℝ) ≤ n * (bandJoin k - i * ((x : ℝ) / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := rowHeight_pos (k := k) (by positivity : (0 : ℝ) < (x : ℝ) / n) hi
  have hE' : (E : ℝ) ≤ bandJoin k * n :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (by unfold bandJoin bandBaseline; positivity))
  rcases le_total (i * x) E with h | h
  · rw [Nat.cast_sub h]
    have e : (n : ℝ) * (bandJoin k - i * ((x : ℝ) / n)) = bandJoin k * n - i * x := by
      field_simp
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    positivity

/-- A sampled row lies below every source height above its numerical row. -/
theorem rowTop_le_floor {k n x E i : ℕ} (hn : 0 < n) (hx : 0 < x) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hi : i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊) {t : ℝ} (ht : bandJoin k - i * ((x : ℝ) / n) ≤ t) :
    E - i * x ≤ ⌊t * n⌋₊ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Nat.le_floor
  have h := rowTop_le hn hx hE hi
  have := mul_le_mul_of_nonneg_left ht hn'.le
  linarith

/-- The projection bounds of a layer have sources above every row of the layer. -/
theorem layer_sources {S : AddSubmonoid ℕ} {k n x E E₀ D i : ℕ} {tp : Spec}
    {alt : NQ → Spec} {anchor : Option NQ} (hn : 0 < n) (hx : 0 < x)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀) (htp : SpecSource S x E₀ D tp)
    (halt : ∀ t₀ : NQ, 0 < t₀.num → t₀.le (BandsScalar.top k) = true →
      SpecSource S x ⌊real t₀ * n⌋₊ D (alt t₀))
    (hi : i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊)
    (han : ∀ t₀, anchor = some t₀ →
      t₀.le (BandsScalar.top k) = true ∧ bandJoin k - i * ((x : ℝ) / n) ≤ real t₀) :
    ∀ sp ∈ layerSpecs tp alt anchor, ∃ Y₀, E - i * x ≤ Y₀ ∧ SpecSource S x Y₀ D sp := by
  have htop : ∃ Y₀, E - i * x ≤ Y₀ ∧ SpecSource S x Y₀ D tp :=
    ⟨E₀, (Nat.sub_le _ _).trans hE₀, htp⟩
  cases anchor with
  | none =>
    intro sp hsp
    simp only [layerSpecs, List.mem_singleton] at hsp
    exact hsp ▸ htop
  | some t₀ =>
    intro sp hsp
    simp only [layerSpecs, List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · exact htop
    obtain ⟨hle, ht⟩ := han t₀ rfl
    have hpos := rowHeight_pos (k := k) (by positivity : (0 : ℝ) < (x : ℝ) / n) hi
    have hnum : 0 < t₀.num := by
      rcases Nat.eq_zero_or_pos t₀.num with h | h
      · rw [real_eq, h] at ht
        simp at ht
        linarith
      · exact h
    exact ⟨_, rowTop_le_floor hn hx hE hi ht, halt t₀ hnum hle⟩

/-- The physical facts of a corrected row in a layer whose projection bounds have sources
above the row and whose half indices have the half condition at the row. -/
theorem rowFacts_of_physical {S : AddSubmonoid ℕ} {m k n x E D J i : ℕ} {half : List ℕ}
    {specs : List Spec} (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmiss : n ∉ S) (hm : 0 < m) (hmn : m ∣ n) (hD : 0 < D) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hspec : ∀ sp ∈ specs, ∃ Y₀, E - i * x ≤ Y₀ ∧ SpecSource S x Y₀ D sp)
    (hhalf : ∀ d, d ∣ x → ¬ d ∣ n → 0 < d → halfAt J half d = true →
      2 * (rowResidues S x (E - i * x)).card * d ≤
        (projectedBandRow S x (E - i * x) d).card * x) :
    RowFacts m J half specs (scalarArity ((x : ℝ) / n) (bandJoin k - i * ((x : ℝ) / n)))
      ((x : ℝ) / n) (correctedBandRowMass S k n x E D i) := by
  set a := (x : ℝ) / n
  have ha : 0 < a := by positivity
  have hX := corrected_le_bandRowMass S k n x E D i
  refine ⟨hX.trans (bandRowMass_le_spacing hn hx), fun sp hsp => ?_, ?_⟩
  · obtain ⟨Y₀, hY, hsrc⟩ := hspec sp hsp
    exact corrected_le_of (mul_nonneg ha.le (real_nonneg _)) (specSource_cap hn hx hD hsrc hY)
  by_cases hi : i < E / x
  · have hh := bandIndex_le_sampleArity hk hn hx hE hi
    obtain ⟨d, hdx, hdn, hd, hj, hr⟩ := exists_pureRowRank hmiss hxS hx (hk.trans_le hh)
      (scalarArity_mul_physicalHeight_lt hn hx hE hi)
    refine ⟨d, (projectedBandRow S x (E - i * x) d).card, hd, fun h' => hdn (h'.trans hmn),
      projectedBandRow_card_le S x _ hd, hr, fun _ j' hj' _ => ⟨?_, fun sp hsp => ?_⟩,
      fun hdo => ?_⟩
    · exact hX.trans (bandRowMass_le_ownDens hn hx hd hdx hj' (hhalf d hdx hdn hd))
    · obtain ⟨Y₀, hY, hsrc⟩ := hspec sp hsp
      exact corrected_le_of (mul_nonneg ha.le (Spec.dens_nonneg _ _ _))
        (specSource_dens hn hx hD hsrc hY hd hdx hj')
    · have hm' := bandRowMass_le_rank (S := S) (E := E) (i := i) hn hx hd hdx le_rfl
      have hrat := rankRatio_le_recip_add (hk.trans_le hh) hd hj hr
      have hrec : (1 : ℝ) / d ≤ 1 / (ownBound : ℝ) :=
        one_div_le_one_div_of_le (by unfold ownBound; norm_num) (by exact_mod_cast hdo)
      refine hX.trans (hm'.trans (mul_le_mul_of_nonneg_left (hrat.trans ?_) ha.le))
      linarith
  · have hX' : correctedBandRowMass S k n x E D i ≤ 0 := by
      refine hX.trans (le_of_eq ?_)
      rw [bandRowMass, ite_eq_right hi]
    refine ⟨m + 1, 1, by omega, fun h' => Nat.not_dvd_of_pos_of_lt hm (by omega) h',
      by omega, by simp; omega, fun _ j' _ _ => ⟨?_, fun sp _ => ?_⟩, fun _ => ?_⟩
    · exact hX'.trans (mul_nonneg ha.le (ownDens_nonneg _ _ _ _))
    · exact hX'.trans (mul_nonneg ha.le (Spec.dens_nonneg _ _ _))
    · exact hX'.trans (by positivity)

/-- The physical facts of the corrected terminal row in a layer whose projection bounds have
sources above the row and whose half indices have the half condition at the row. -/
theorem lastFacts_of_physical {S : AddSubmonoid ℕ} {m k n x E D J : ℕ} {half : List ℕ}
    {specs : List Spec} (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hm : 0 < m) (hmn : m ∣ n)
    (hD : ownBound ≤ D) (hE : E ≤ ⌊bandJoin k * n⌋₊)
    (hspec : ∀ sp ∈ specs, ∃ Y₀, E - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) * x ≤ Y₀ ∧
      SpecSource S x Y₀ D sp)
    (hhalf : ∀ d, d ∣ x → ¬ d ∣ n → 0 < d → halfAt J half d = true →
      2 * (rowResidues S x (E - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) * x)).card * d ≤
        (projectedBandRow S x (E - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1) * x) d).card * x) :
    LastFacts m J half specs
      (scalarArity ((x : ℝ) / n)
        (bandJoin k - (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1 : ℕ) * ((x : ℝ) / n)))
      ((x : ℝ) / n) (bandJoin k - ⌊bandJoin k / ((x : ℝ) / n)⌋₊ * ((x : ℝ) / n))
      (correctedBandRowMass S k n x E D (⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1)) := by
  set a := (x : ℝ) / n
  set M := ⌊bandJoin k / a⌋₊
  set w := bandJoin k - M * a
  set i := M - 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := by positivity
  have hD0 : 0 < D := lt_of_lt_of_le (by unfold ownBound; norm_num) hD
  have hDR : (ownBound : ℝ) ≤ D := by exact_mod_cast hD
  have hw : 0 ≤ w := sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by
    unfold bandJoin bandBaseline
    positivity)))
  have hX := corrected_le_bandRowMass S k n x E D i
  have hround {J : ℕ} (hJ : J ≤ D) : (J : ℝ) / n ≤ (D : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hJ) hn'.le
  have hproj {d J : ℕ} (hd : 0 < d) (hdx : d ∣ x)
      (hJ : (projectedBandRow S x (E - i * x) d).card ≤ J) :
      bandRowMass S n x E i ≤ w * ((J : ℝ) / d) + (J : ℝ) / n :=
    bandRowMass_last_le_projection hn hx hxS hmin hd hdx hE hJ
  refine ⟨?_, fun sp hsp => ?_, ?_⟩
  · have hsite : bandRowMass S n x E i ≤ w + 1 / (n : ℝ) :=
      bandRowMass_last_le_site hn hx hxS hmin hE
    have h₁ : (1 : ℝ) / n ≤ (D : ℝ) / n := by simpa using hround hD0
    have h₂ : bandRowMass S n x E i ≤ w + (D : ℝ) / n := by linarith
    exact corrected_last_le_of hw h₂
  · obtain ⟨Y₀, hY, hsrc⟩ := hspec sp hsp
    exact corrected_last_le_of (mul_nonneg hw (real_nonneg _))
      (specSource_strip hn hx hxS hmin hD0 hE hsrc hY)
  by_cases hi : i < E / x
  · have hh := bandIndex_le_sampleArity hk hn hx hE hi
    obtain ⟨d, hdx, hdn, hd, hj, hr⟩ := exists_pureRowRank hmiss hxS hx (hk.trans_le hh)
      (scalarArity_mul_physicalHeight_lt hn hx hE hi)
    have hjd := projectedBandRow_card_le S x (E - i * x) hd
    refine ⟨d, (projectedBandRow S x (E - i * x) d).card, hd, fun h' => hdn (h'.trans hmn),
      hjd, hr, fun hdo j' hj' hj'd => ⟨⟨?_, fun sp hsp => ?_⟩, ?_, fun sp hsp => ?_⟩,
      fun hdo => ?_⟩
    · exact hX.trans (bandRowMass_le_ownDens hn hx hd hdx hj' (hhalf d hdx hdn hd))
    · obtain ⟨Y₀, hY, hsrc⟩ := hspec sp hsp
      exact corrected_le_of (mul_nonneg ha.le (Spec.dens_nonneg _ _ _))
        (specSource_dens hn hx hD0 hsrc hY hd hdx hj')
    · have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      rw [mul_div_assoc', le_div_iff₀ hdR, mul_comm _ (d : ℝ)]
      exact correctedBandRowMass_last_mul_le_projection hn hx hxS hmin hd hdx hE
        (show j' ≤ D by unfold ownBound at hdo hD; omega) hj'
    · obtain ⟨Y₀, hY, hsrc⟩ := hspec sp hsp
      exact corrected_last_le_of (mul_nonneg hw (Spec.stripDens_nonneg _ _ _))
        (specSource_stripDens hn hx hxS hmin hD0 hE hsrc hY hd hdx hdo hj' hj'd)
    · have hrat := rankRatio_le_recip_add (hk.trans_le hh) hd hj hr
      have hh0 : (0 : ℝ) < scalarArity a (bandJoin k - (i : ℕ) * a) := by
        exact_mod_cast hk.trans_le hh
      rcases lt_or_ge d D with hdD | hdD
      · left
        have h₁ := hproj hd hdx le_rfl
        have h₂ := hround (J := (projectedBandRow S x (E - i * x) d).card) (by omega)
        have hrec : (1 : ℝ) / d ≤ 1 / (ownBound : ℝ) :=
          one_div_le_one_div_of_le (by unfold ownBound; norm_num) (by exact_mod_cast hdo)
        have h₃ := mul_le_mul_of_nonneg_left (hrat.trans (by linarith :
          1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ) + 1 / d ≤
            1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ) + 1 / ownBound)) hw
        have h₄ : bandRowMass S n x E i ≤ w * (1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ) +
            1 / (ownBound : ℝ)) + (D : ℝ) / n := by linarith
        exact corrected_last_le_of (mul_nonneg hw (by positivity)) h₄
      · right
        have hm' := bandRowMass_le_rank (S := S) (E := E) (i := i) hn hx hd hdx le_rfl
        have hrec : (1 : ℝ) / d ≤ 1 / D :=
          one_div_le_one_div_of_le (by exact_mod_cast hD0) (by exact_mod_cast hdD)
        have h₃ := mul_le_mul_of_nonneg_left (hrat.trans (by linarith :
          1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ) + 1 / d ≤
            1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ) + 1 / D)) ha.le
        have e : a * (1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ) + 1 / D) =
            a * (1 / (scalarArity a (bandJoin k - (i : ℕ) * a) : ℝ)) + a / D := by ring
        exact corrected_le_of (by positivity) (by linarith)
  · have hX' : correctedBandRowMass S k n x E D i ≤ 0 := by
      refine hX.trans (le_of_eq ?_)
      rw [bandRowMass, ite_eq_right hi]
    refine ⟨m + 1, 1, by omega, fun h' => Nat.not_dvd_of_pos_of_lt hm (by omega) h',
      by omega, by simp; omega, fun _ j' _ _ => ⟨⟨?_, fun sp _ => ?_⟩, ?_, fun sp _ => ?_⟩,
      fun _ => Or.inl ?_⟩
    · exact hX'.trans (mul_nonneg ha.le (ownDens_nonneg _ _ _ _))
    · exact hX'.trans (mul_nonneg ha.le (Spec.dens_nonneg _ _ _))
    · exact hX'.trans (mul_nonneg hw (by positivity))
    · exact hX'.trans (mul_nonneg hw (Spec.stripDens_nonneg _ _ _))
    · exact hX'.trans (mul_nonneg hw (by positivity))

/-- The corrected physical rows satisfy the coupled model of a branch whose top and anchor
alternatives have physical sources, given the half conditions of every layer. -/
theorem coupledModel_of_physical {S : AddSubmonoid ℕ} {m k n x E E₀ D : ℕ} {tp : Spec}
    {alt : NQ → Spec} (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hm : 0 < m) (hmn : m ∣ n)
    (hD : ownBound ≤ D) (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀)
    (htp : SpecSource S x E₀ D tp)
    (halt : ∀ t₀ : NQ, 0 < t₀.num → t₀.le (BandsScalar.top k) = true →
      alt t₀ ∈ anchorSpecs m (anchorArity t₀) ∧ SpecSource S x ⌊real t₀ * n⌋₊ D (alt t₀))
    (hhalf : ∀ i (low : Bool), i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊ →
      (low = true → bandJoin k - i * ((x : ℝ) / n) ≤ real (lowHeight k)) →
      ∀ d, d ∣ x → ¬ d ∣ n → 0 < d → halfAt (halfBound k) (layerHalf k tp low) d = true →
        2 * (rowResidues S x (E - i * x)).card * d ≤
          (projectedBandRow S x (E - i * x) d).card * x) :
    CoupledModel m k tp alt ((x : ℝ) / n) (correctedBandRowMass S k n x E D) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by unfold ownBound; norm_num) hD
  have halt' t₀ h₁ h₂ := (halt t₀ h₁ h₂).2
  refine ⟨correctedBandRowMass_nonneg S k n x E D, fun t₀ h₁ h₂ => (halt t₀ h₁ h₂).1,
    fun i hi low anchor hlow han => ?_, fun hM low anchor hlow han => ?_, ?_⟩
  · exact rowFacts_of_physical hk hn hx hxS hmiss hm hmn hD0 hE
      (layer_sources hn hx hE hE₀ htp halt' hi han) (hhalf i low hi hlow)
  · have hi : ⌊bandJoin k / ((x : ℝ) / n)⌋₊ - 1 < ⌊bandJoin k / ((x : ℝ) / n)⌋₊ := by omega
    exact lastFacts_of_physical hk hn hx hxS hmin hmiss hm hmn hD hE
      (layer_sources hn hx hE hE₀ htp halt' hi han) (hhalf _ low hi hlow)
  intro i₁ i₂ r u h12 hi₂ hr hu hbudget
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi₁ : i₁ < ⌊bandJoin k / ((x : ℝ) / n)⌋₊ := by omega
  have hi₂' : i₂ < ⌊bandJoin k / ((x : ℝ) / n)⌋₊ := by omega
  have hY₁ := rowTop_le hn hx hE hi₁
  have hY₂ := rowTop_le hn hx hE hi₂'
  have hreal : (r : ℝ) * ((E - i₁ * x : ℕ) : ℝ) + u * ((E - i₂ * x : ℕ) : ℝ) < n + x := by
    have e : (n : ℝ) * (1 + (x : ℝ) / n) = n + x := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left hY₁ (Nat.cast_nonneg (α := ℝ) r)
    have h₂ := mul_le_mul_of_nonneg_left hY₂ (Nat.cast_nonneg (α := ℝ) u)
    have h₃ := mul_lt_mul_of_pos_left hbudget hn'
    nlinarith
  have hnat : r * (E - i₁ * x) + u * (E - i₂ * x) < n + x := by exact_mod_cast hreal
  obtain ⟨d, hdx, hdn, hd, hj, hj', hrank, hc₁, hc₂⟩ := exists_mixedRowRanks hmiss hxS hx hr hu hnat
  simp only [← projectedBandRow_eq_image] at hj hj' hrank hc₁ hc₂
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmass {i : ℕ} {J : ℕ} (hc : (rowResidues S x (E - i * x)).card * d ≤ J * x) :
      (d : ℝ) * correctedBandRowMass S k n x E D i ≤ (x : ℝ) / n * J :=
    mul_corrected_le hn hdR (by exact_mod_cast hc)
  have hhalf₂ {i : ℕ} (hi : i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊) (hdJ : d < halfBound k) :
      2 * (d : ℝ) * correctedBandRowMass S k n x E D i ≤
        (x : ℝ) / n * (projectedBandRow S x (E - i * x) d).card := by
    have h := hhalf i false hi (by simp) d hdx hdn hd (by simp [halfAt, Nat.blt_eq.mpr hdJ])
    have h' : ((rowResidues S x (E - i * x)).card : ℝ) * (2 * d) ≤
        (projectedBandRow S x (E - i * x) d).card * (x : ℝ) := by
      rw [← mul_assoc, mul_comm _ (2 : ℝ)]
      exact_mod_cast h
    exact mul_corrected_le hn (by positivity) h'
  have hdens {i j₁ : ℕ} (hj₁ : (projectedBandRow S x (E - i * x) d).card ≤ j₁) :
      correctedBandRowMass S k n x E D i ≤ (x : ℝ) / n * tp.dens d j₁ :=
    corrected_le_of (mul_nonneg (by positivity) (Spec.dens_nonneg _ _ _))
      (specSource_dens hn hx hD0 htp ((Nat.sub_le _ _).trans hE₀) hd hdx hj₁)
  exact ⟨d, _, _, hd, fun h' => hdn (h'.trans hmn), hj, projectedBandRow_card_le S x _ hd, hj',
    projectedBandRow_card_le S x _ hd, hrank, hmass hc₁, hmass hc₂,
    fun hdJ => ⟨hhalf₂ hi₁ hdJ, hhalf₂ hi₂' hdJ⟩, fun j₁ h₁ _ => hdens h₁,
    fun j₂ h₂ _ => hdens h₂⟩

end Erdos361
