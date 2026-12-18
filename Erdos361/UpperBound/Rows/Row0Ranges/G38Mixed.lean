module

public import Erdos361.UpperBound.Rows.Row0Ranges.G38Powers
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Rows.Row0.MixedWindow
import Erdos361.UpperBound.Rows.Row0.OrderFloor
import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Rows.T2.ProjectedPower

/-! # The bounded quotient of the G38 mixed word -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row0Ranges

open Shared

/-- The two equal short slots fit inside a full slot. Nine short slots therefore
omit the target in the original quotient and also in their own stabilizer quotient. -/
private theorem nine_short_rank {e n : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (h0 : (0 : ZMod e) ∈ B) (hD : 60060 ∣ n) (hmiss : (n : ZMod e) ∉ 9 • B) :
    ∃ q : ℕ, q ∣ e ∧ 0 < q ∧ ¬ q ∣ 60060 ∧ B.card ≤ (e / q) * (1 + (q - 2) / 9) := by
  classical
  have hmiss' : (n : ZMod e) ∉ sumFinset (fun _ : Fin 9 => B) := by
    simpa only [T2.constant_sumFinset] using hmiss
  obtain ⟨q, hqe, hq, hpre, -, -, hr, hcard⟩ :=
    kneserZModQuotient e 9 (fun _ => B) (by decide) (fun _ => ⟨0, h0⟩)
  let _ : NeZero q := ⟨hq.ne'⟩
  let C := B.image (ZMod.cast : ZMod e → ZMod q)
  have hc₀ : (0 : ZMod q) ∈ C := Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
  have hqmiss := mt (hpre (n : ZMod e)).mpr hmiss'
  rw [ZMod.cast_natCast hqe n, T2.constant_sumFinset] at hqmiss
  have hnd : ¬ q ∣ 60060 := by
    intro hd
    apply hqmiss
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hD)]
    simpa using Finset.nsmul_mem_nsmul (n := 9) hc₀
  have hqr : 9 * C.card + 2 ≤ q + 9 := by
    simpa only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      hr (n : ZMod e) hmiss'
  have hq₂ : 2 ≤ q := by by_contra! h; interval_cases q; simp_all
  have hc' : C.card ≤ 1 + (q - 2) / 9 := by omega
  have hqdiv := Nat.div_mul_cancel hqe
  have hbound : B.card * q ≤ C.card * e := hcard 0
  refine ⟨q, hqe, hq, hnd, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hq
  calc B.card * q ≤ C.card * e := hbound
       _ ≤ (1 + (q - 2) / 9) * e := Nat.mul_le_mul_right _ hc'
       _ = (1 + (q - 2) / 9) * ((e / q) * q) := by rw [hqdiv]
       _ = (e / q * (1 + (q - 2) / 9)) * q := by ring

/-- The top and shorter window, and every interval below the shorter cutoff,
share the same bounded quotient and its nine-slot rank. -/
structure G38MixedBounds (a : ℝ) (P : ℝ → ℝ) (e r b : ℕ) : Prop where
  floor : 64 ≤ e
  omits : ¬ e ∣ 60060
  positive : 1 ≤ b
  nested : b ≤ r
  full : 4 * r + b ≤ e + 3
  half : 4 * r + (2 - e % 2) ≤ e + 2
  short : ∃ q : ℕ, q ∣ e ∧ 0 < q ∧ ¬ q ∣ 60060 ∧ b ≤ (e / q) * (1 + (q - 2) / 9)
  top : windowMass P a (7 / 30) * e ≤ r * a
  window : windowMass P a (7 / 30 - 3 * a) * e ≤ b * min a (7 / 30 - 4 * a)
  «prefix» : P (7 / 30 - 3 * a) * e ≤ b * (7 / 30 - 4 * a)
  last : P (7 / 30 - 4 * a) * e ≤ b * max 0 (7 / 30 - 5 * a)

/-- A surplus in the four-top one-short word gives its bounded quotient. -/
theorem g38_mixed_bounds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30))
    (hlo : 2 / 45 ≤ a) (hhi : a ≤ 7 / 125) :
    4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 3 * a) ≤ a ∨
    ∃ e r b : ℕ, G38MixedBounds a P e r b := by
  classical
  rcases le_or_gt (4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 3 * a)) a with hl | hl
  · exact Or.inl hl
  right
  let s : ℝ := 7 / 30
  let t : ℝ := s - 3 * a
  have ha : 0 < a := by linarith
  have ht : a ≤ t := by dsimp [t, s]; linarith
  have hts : t ≤ s := by dsimp [t]; linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  let v : Fin (4 + 1) → ℝ := Fin.append (fun _ : Fin 4 => s) (fun _ : Fin 1 => t)
  let T (i : Fin 5) (n : ℕ) := ⌊v i * n⌋₊
  have hv (i : Fin (4 + 1)) : 0 ≤ v i := by
    refine Fin.addCases (motive := fun j => 0 ≤ v j) (fun _ => ?_) (fun _ => ?_) i
    · simpa [v, s] using (by norm_num : (0 : ℝ) ≤ 7 / 30)
    · simpa [v] using ha.le.trans ht
  have hT (i : Fin 5) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (v i)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hv i)))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hb := Row25.high_floorBudget hP hx hone hv (by
    rw [Fin.sum_univ_add (a := 4) (b := 1)]
    simp [v, s, t, nsmul_eq_mul]
    linarith)
  have hn (i j : Fin 5) (hv' : v i ≤ v j) : ∀ᶠ n in U, T i n ≤ T j n :=
    Eventually.of_forall fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg n))
  obtain ⟨e, q, C, he, hq, hfix, h0, hm, hap, hr, hnest, -⟩ :=
    surplusWord hP (hdiv.mono fun _ h => (by decide : 420 ∣ 60060).trans h) hx
      (h := 4 + 1) (t := v) (T := T) (by decide) hT hb hn (by
        rw [Fin.sum_univ_add (a := 4) (b := 1)]
        simpa [v, t, s, nsmul_eq_mul] using hl)
  let _ : NeZero e := ⟨by omega⟩
  let i : Fin 5 := Fin.castAdd 1 (0 : Fin 4)
  let j : Fin 5 := Fin.natAdd 4 (0 : Fin 1)
  let A := C i
  let B := C j
  have hvA (z : Fin 4) : v (Fin.castAdd 1 z) = s := by simp only [v, Fin.append_left]
  have hvB (z : Fin 1) : v (Fin.natAdd 4 z) = t := by simp only [v, Fin.append_right]
  have hi : v i = s := hvA 0
  have hj : v j = t := hvB 0
  have hCA (z : Fin 4) : C (Fin.castAdd 1 z) = A := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvA, hi])) (hnest _ _ (by rw [hi, hvA]))
  have hCB (z : Fin 1) : C (Fin.natAdd 4 z) = B := by
    exact Finset.Subset.antisymm (hnest _ _ (by rw [hvB, hj])) (hnest _ _ (by rw [hj, hvB]))
  have hC : C = Fin.append (fun _ : Fin 4 => A) (fun _ : Fin 1 => B) := by
    funext z
    refine Fin.addCases (motive := fun z => C z = Fin.append (fun _ : Fin 4 => A)
      (fun _ : Fin 1 => B) z) (fun z => ?_) (fun z => ?_) z
    · simpa using hCA z
    · simpa using hCB z
  have hsum : sumFinset C = 4 • A + B := by
    rw [hC, Row25.high_sumFinset_append, T2.constant_sumFinset, T2.constant_sumFinset, one_nsmul]
  rw [hsum] at hm hap
  have hA : (0 : ZMod e) ∈ A := h0 i
  have hB : (0 : ZMod e) ∈ B := h0 j
  have hBA : B ⊆ A := hnest j i (by simpa only [hi, hj] using hts)
  have hfull : 4 * A.card + B.card ≤ e + 3 := by
    rw [hC, Fin.sum_univ_add (a := 4) (b := 1)] at hr
    simp at hr
    omega
  have hfixA : ∀ᶠ n in U, e ∣ x n ∧ rowResidues (S n) e ⌊s * n⌋₊ = A := by
    filter_upwards [hfix] with n h
    refine ⟨h.1, ?_⟩
    rw [← Row0.image_cast_rowResidues (S := S n) h.1]
    simpa only [T, hi] using h.2.2 i
  have hfixB : ∀ᶠ n in U, rowResidues (S n) e ⌊t * n⌋₊ = B := by
    filter_upwards [hfix] with n h
    rw [← Row0.image_cast_rowResidues (S := S n) h.1]
    simpa only [T, hj] using h.2.2 j
  have hfour : (4 : ℕ) • A = (A + A) + (A + A) := by
    rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
  have hr₄ : Aperiodic (4 • A) := Aperiodic.of_add hap
  have hm₄ : q ∉ 4 • A := fun h => hm (by simpa only [add_zero] using Finset.add_mem_add h hB)
  have he₆₄ : 64 ≤ e := by
    by_contra! hsmall
    apply hex.not_ge
    apply Row0.orderFloor hP hdiv (by linarith) (by linarith) (by omega)
      (A := A) (b := q)
    · filter_upwards [hfixA, hfix] with n h hn
      exact ⟨h.1, hn.2.1, h.2⟩
    · rwa [← hfour]
    · rwa [← hfour]
  obtain ⟨n, hnD, hnA, hnB, hnq⟩ := (hdiv.and (hfixA.and (hfixB.and
    (hfix.mono fun _ hn => hn.2.1)))).exists
  have hnd : ¬ e ∣ 60060 := fun h => hq (hnq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (h.trans hnD)))
  have hbsub : B + B ⊆ A := by
    rw [← hnA.2, ← hnB]
    intro z hz
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp hz
    simp only [rowResidues, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff] at hb hc
    obtain ⟨b, ⟨hbN, hbS⟩, rfl⟩ := hb
    obtain ⟨c, ⟨hcN, hcS⟩, rfl⟩ := hc
    have hlen : 2 * t ≤ s := by dsimp [t, s]; linarith
    have hbc : b + c ≤ ⌊s * n⌋₊ := by
      apply Nat.le_floor
      have hf := Nat.floor_le (mul_nonneg (ha.le.trans ht) (Nat.cast_nonneg n))
      have hbR : (b : ℝ) ≤ (⌊t * n⌋₊ : ℕ) := by exact_mod_cast hbN
      have hcR : (c : ℝ) ≤ (⌊t * n⌋₊ : ℕ) := by exact_mod_cast hcN
      push_cast
      linarith only [hbR, hcR, hf,
        mul_le_mul_of_nonneg_right hlen (Nat.cast_nonneg n)]
    simpa only [Nat.cast_add] using natCast_mem_rowResidues (x := e) ((S n).add_mem hbS hcS) hbc
  have hsub : 9 • B ⊆ 4 • A + B := by
    rw [show (9 : ℕ) = 2 * 4 + 1 by decide, add_nsmul, mul_nsmul, one_nsmul, two_nsmul]
    exact Finset.add_subset_add (Finset.nsmul_subset_nsmul_left hbsub) (Finset.Subset.refl _)
  have hNine := nine_short_rank hB hnD (fun hz => hm (by simpa only [hnq] using hsub hz))
  have hhalf := Row25.high_halfRank (h := 4) (k := 1)
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 60060).trans hnD)) hA hB
    (by simpa only [one_nsmul] using hap) (by simpa only [hnq, one_nsmul] using hm) (by decide)
  have htop := Row25.high_window_le_of_support hP ha.le ha.le (ht.trans hts)
    (by simpa only [hi] using hT i) (hfix.mono fun _ h => ⟨h.1, h.2.2 i⟩)
  have hwin := Row25.high_window_le_of_support hP ha.le ha.le ht
    (by simpa only [hj] using hT j) (hfix.mono fun _ h => ⟨h.1, h.2.2 j⟩)
  have hlabel : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T j n → (z : ZMod e) ∈ B := by
    filter_upwards [hfixB] with n hn z hzS hz
    rw [← hn]
    exact natCast_mem_rowResidues hzS (by simpa only [T, hj] using hz)
  have hpf (u : ℝ) (hu : a ≤ u) (hut : u ≤ t) : P u * e ≤ B.card * (u - a) := by
    have hl := Row3.window_layer hP (hT j) hlabel ha.le hu (by simpa only [hj] using hut)
    rwa [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hl
  refine ⟨e, A.card, B.card, he₆₄, hnd, Finset.card_pos.mpr ⟨0, hB⟩, Finset.card_le_card hBA,
    hfull, ?_, hNine, ?_, ?_, ?_, ?_⟩
  · simp [Row25.high_fixedPoints] at hhalf
    have := Finset.card_pos.mpr ⟨0, hA⟩
    omega
  · exact htop.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg A.card))
  · simpa [t, s, show 7 / 30 - 3 * a - a = 7 / 30 - 4 * a by ring] using hwin
  · simpa [t, s, show 7 / 30 - 3 * a - a = 7 / 30 - 4 * a by ring] using hpf t ht le_rfl
  · rcases le_total (7 / 30 - 4 * a) a with h | h
    · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
    · have ht' : 7 / 30 - 4 * a ≤ t := by dsimp [t, s]; linarith
      have hh := hpf _ h ht'
      rw [max_eq_right (by linarith)]
      linarith

end Erdos361.Row0Ranges
