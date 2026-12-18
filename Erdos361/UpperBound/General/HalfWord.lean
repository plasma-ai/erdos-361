module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! # Half-word bounds in the stabilizer quotient -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- The saving in quotient labels from the fixed points of reflection in the target. -/
def halfWordFixedPointCorrection (e n : ℕ) : ℕ :=
  if Odd e then 1 else if Even n then 2 else 0

/-- The upper bound on the sum of the two input ranks at quotient order `e`, for an
even number `h` of copies of each input and a fixed-point correction `f`. -/
def halfWordRankCap (e h f : ℕ) : ℕ :=
  2 + (e - 2 - f) / h

/-- The word with `m` copies of each of two entries. -/
private def twoSlotWord {α : Type*} (m : ℕ) (u v : α) : Fin (m + m) → α :=
  Fin.append (fun _ : Fin m => u) (fun _ : Fin m => v)

/-- The sum of a doubled two-slot word counts each input `2 * m` times. -/
private theorem sum_double_twoSlotWord {α : Type*} [AddCommMonoid α] (m : ℕ) (u v : α) :
    (∑ i, Fin.append (twoSlotWord m u v) (twoSlotWord m u v) i) = (2 * m) • (u + v) := by
  simp only [twoSlotWord, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_mul, add_nsmul, nsmul_add]
  ac_rfl

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Kneser's sumset of an appended word is the sum of the two component sumsets. -/
private theorem sumFinset_append {G : Type} [AddCommMonoid G] [DecidableEq G]
    {j k : ℕ} (A : Fin j → Finset G) (B : Fin k → Finset G) :
    sumFinset (Fin.append A B) = sumFinset A + sumFinset B := by
  simp only [sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- For a word of `2 * m` copies of each of two windows, pass to the stabilizer quotient. The
target is missed by the doubled half-word and Kneser and reflection bound the two ranks. Each
rank label contributes at most one label period to its original window. -/
theorem halfWordWindowCap {S : AddSubmonoid ℕ} {n x U V m : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hm : 0 < m) (hUV : U ≤ V)
    (hbudget : (2 * m) * (U + V) + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧
      let U' := (rowResidues S x U).image (ZMod.cast : ZMod x → ZMod e)
      let V' := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
      let X := (∑ _ : Fin m, U') + ∑ _ : Fin m, V'
      0 ∈ U' ∧ U' ⊆ V' ∧ (n : ZMod e) ∉ X + X ∧
      1 + m * (U'.card + V'.card - 2) ≤ X.card ∧
      2 * X.card + halfWordFixedPointCorrection e n ≤ e ∧
      U'.card + V'.card ≤ halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) ∧
      (rowResidues S x U).card ≤ U'.card * (x / e) ∧
      (rowResidues S x V).card ≤ V'.card * (x / e) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let A := twoSlotWord m U V
  let T := Fin.append A A
  let R := fun i => rowResidues S x (T i)
  have ht : ∑ i, T i = (2 * m) * (U + V) := by
    exact (sum_double_twoSlotWord m U V).trans (Nat.nsmul_eq_mul _ _)
  have hmiss := Shared.wordOmission S n x _ T hn hxS hx (by rwa [ht])
  obtain ⟨e, hex, he, hpre, haper, _, _, hsize⟩ :=
    Shared.kneserZModQuotient x _ R (by omega) (fun i => ⟨0, zero_mem_rowResidues S x (T i)⟩)
  let _ : NeZero e := ⟨he.ne'⟩
  let π : ZMod x → ZMod e := ZMod.cast
  let U' := (rowResidues S x U).image π
  let V' := (rowResidues S x V).image π
  let X := (∑ _ : Fin m, U') + ∑ _ : Fin m, V'
  let B := twoSlotWord m U' V'
  have hzero (t : ℕ) : (0 : ZMod e) ∈ (rowResidues S x t).image π :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x t, ZMod.cast_zero⟩
  have hsub : U' ⊆ V' := Finset.image_subset_image (rowResidues_mono S x hUV)
  have hB (i : Fin (m + m)) : 0 ∈ B i := by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simpa only [B, twoSlotWord, Fin.append_left] using hzero U
    · simpa only [B, twoSlotWord, Fin.append_right] using hzero V
  have hX : sumFinset B = X := by
    simp only [B, twoSlotWord, X, sumFinset_eq_sum, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
  have hproject : (fun i => (R i).image π) = Fin.append B B := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      refine Fin.addCases ?_ ?_ j <;> intro k <;>
        simp only [R, T, A, B, twoSlotWord, Fin.append_left, Fin.append_right, U', V']
  have hXmiss : (n : ZMod e) ∉ X + X := by
    intro h
    apply hmiss
    apply (hpre (n : ZMod x)).mpr
    change π (n : ZMod x) ∈ sumFinset (fun i => (R i).image π)
    rwa [hproject, sumFinset_append, hX, show π (n : ZMod x) = (n : ZMod e) from
      ZMod.cast_natCast hex n]
  have hndvd : ¬ e ∣ n := by
    intro h
    have hXzero : 0 ∈ X := by
      rw [← hX]
      exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, hB, by simp⟩
    apply hXmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add hXzero hXzero
  have hXaper : Aperiodic (X + X) := by
    change Aperiodic (sumFinset (fun i => (R i).image π)) at haper
    rwa [hproject, sumFinset_append, hX] at haper
  have hBaper : Aperiodic (sumFinset B) := by
    rw [hX]
    exact Shared.Aperiodic.of_add hXaper
  have hK := Shared.sum_card_le_of_aperiodic (by omega : 1 ≤ m + m) B
    (fun i => ⟨0, hB i⟩) hBaper
  have hcard : ∑ i, (B i).card = m * (U'.card + V'.card) := by
    simp only [B, twoSlotWord, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_add]
  rw [hcard, hX] at hK
  have htwo : 2 ≤ U'.card + V'.card := by
    have hU : 0 < U'.card := Finset.card_pos.mpr ⟨0, hzero U⟩
    have hV : 0 < V'.card := Finset.card_pos.mpr ⟨0, hzero V⟩
    omega
  have hlower : 1 + m * (U'.card + V'.card - 2) ≤ X.card := by
    have hsplit : m * (U'.card + V'.card - 2) + (m + m) = m * (U'.card + V'.card) := by
      rw [← Nat.mul_two, ← Nat.mul_add, Nat.sub_add_cancel htwo]
    omega
  have hupper : 2 * X.card + halfWordFixedPointCorrection e n ≤ e := by
    have hparity := Shared.halfWordZMod e n X hXmiss
    unfold halfWordFixedPointCorrection
    split
    · exact hparity.1 ‹Odd e›
    · split
      · exact hparity.2 (Nat.not_odd_iff_even.mp ‹¬ Odd e›) ‹Even n›
      · have h := Shared.halfWord X (n : ZMod e) hXmiss
        rw [ZMod.card] at h
        omega
  have hcap : U'.card + V'.card ≤ halfWordRankCap e (2 * m)
      (halfWordFixedPointCorrection e n) := by
    have hmul : (U'.card + V'.card - 2) * (2 * m) ≤ e - 2 - halfWordFixedPointCorrection e n := by
      rw [show (U'.card + V'.card - 2) * (2 * m) =
        2 * (m * (U'.card + V'.card - 2)) by ring]
      omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m)).mpr hmul
    unfold halfWordRankCap
    omega
  have hslot {t : ℕ} (h : (rowResidues S x t).card * e ≤ ((rowResidues S x t).image π).card * x) :
      (rowResidues S x t).card ≤ ((rowResidues S x t).image π).card * (x / e) := by
    apply Nat.le_of_mul_le_mul_right _ he
    rwa [Nat.mul_assoc, Nat.div_mul_cancel hex]
  let i₀ : Fin m := ⟨0, hm⟩
  have hU := hslot (t := U) (by
    simpa only [R, T, A, twoSlotWord, Fin.append_left, π] using
      hsize (Fin.castAdd (m + m) (Fin.castAdd m i₀)))
  have hV := hslot (t := V) (by
    simpa only [R, T, A, twoSlotWord, Fin.append_left, Fin.append_right, π] using
      hsize (Fin.castAdd (m + m) (Fin.natAdd m i₀)))
  exact ⟨e, he, hex, hndvd, hzero U, hsub, hXmiss, hlower, hupper, hcap, hU, hV⟩

/-- The raw half-word cap is at most `1 / h + 2 / e` after normalization. -/
theorem halfWordRankCap_div_le {e h f : ℕ} (he : 0 < e) (hh : 0 < h) :
    (halfWordRankCap e h f : ℝ) / e ≤ 1 / (h : ℝ) + 2 / e := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hmul : (e - 2 - f) / h * h ≤ e :=
    (Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hquot : ((↑((e - 2 - f) / h) : ℝ)) ≤ (e : ℝ) / h :=
    (le_div_iff₀ hh').mpr (by exact_mod_cast hmul)
  have h := div_le_div_of_nonneg_right hquot he'.le
  rw [div_right_comm, div_self he'.ne'] at h
  rw [halfWordRankCap, Nat.cast_add, Nat.cast_ofNat, add_div, add_comm]
  exact add_le_add h le_rfl

/-- Simultaneous inward trims for the two repeated cutoffs, including the exact
finite word budget and the ordering needed for the quotient cap. -/
theorem exists_halfWordTrim {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v : ℝ} {y : ℕ → ℕ} {m : ℕ}
    (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y) (hm : 0 < m)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : (2 * (m : ℝ)) * (u + v) ≤ 1 + Y) :
    ∃ U V : ℕ → ℕ, Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u) ∧
      Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v) ∧
      (∀ n, U n ≤ V n) ∧ (∀ᶠ n in l, (2 * m) * (U n + V n) + 1 ≤ n + y n) := by
  let A := twoSlotWord m u v
  let t := Fin.append A A
  let i₀ : Fin m := ⟨0, hm⟩
  let iu := Fin.castAdd (m + m) (Fin.castAdd m i₀)
  let iv := Fin.castAdd (m + m) (Fin.natAdd m i₀)
  have hiu : t iu = u := by simp only [t, A, iu, twoSlotWord, Fin.append_left]
  have hiv : t iv = v := by simp only [t, A, iv, twoSlotWord, Fin.append_left, Fin.append_right]
  have ht (i : Fin (m + m + (m + m))) : 0 ≤ t i := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp only [t, A, twoSlotWord, Fin.append_left, Fin.append_right] <;> first | exact hu |
        exact hu.trans huv
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hlim, htrim, hmono, -⟩ := Shared.inwardTrim l S P y Y (fun n => n) 1 _ t
    hP.toIsProfile hy hone (add_pos zero_lt_one hy.pos) ht (by
      simpa only [t, A, sum_double_twoSlotWord, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        using hbudget)
  have hTeq {i j} (h : t i = t j) (n : ℕ) : T i n = T j n :=
    le_antisymm (hmono i j h.le n) (hmono j i h.ge n)
  have hTword (n : ℕ) : (fun i => T i n) =
      Fin.append (twoSlotWord m (T iu n) (T iv n)) (twoSlotWord m (T iu n) (T iv n)) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp only [twoSlotWord, Fin.append_left, Fin.append_right] <;> apply hTeq <;>
      simp only [t, A, iu, iv, twoSlotWord, Fin.append_left, Fin.append_right]
  refine ⟨T iu, T iv, ?_, ?_, hmono iu iv (by rwa [hiu, hiv]), ?_⟩
  · simpa only [hiu] using hlim iu
  · simpa only [hiv] using hlim iv
  · filter_upwards [htrim] with n hn
    simpa only [hTword n, sum_double_twoSlotWord, Nat.nsmul_eq_mul] using hn

/-- The raw quotient caps pass to a standing profile for any positive actual period.
An eventual bound on all possible quotient orders suffices, even if the orders grow. -/
theorem windowMass_pair_le_of_halfWordCaps {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y u v C : ℝ} {y : ℕ → ℕ} {m : ℕ}
    (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y) (hm : 0 < m)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : (2 * (m : ℝ)) * (u + v) ≤ 1 + Y)
    (hC : ∀ᶠ n in l, ∀ e : ℕ, 0 < e → e ∣ y n → ¬ e ∣ n →
      (halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) : ℝ) / e ≤ C) :
    windowMass P Y u + windowMass P Y v ≤ Y * C := by
  obtain ⟨U, V, hU, hV, hUV, htrim⟩ := exists_halfWordTrim hP hy hm hu huv hbudget
  have hUmass := Shared.projectedPrefixLimit l S P y Y hP.toIsProfile hy U u hU
  have hVmass := Shared.projectedPrefixLimit l S P y Y hP.toIsProfile hy V v hV
  have hle : ∀ᶠ n in l, ((rowResidues (S n) (y n) (U n)).card : ℝ) / n +
      ((rowResidues (S n) (y n) (V n)).card : ℝ) / n ≤ (y n : ℝ) / n * C := by
    filter_upwards [htrim, hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hC]
      with n htn hno hyn hYn hCn
    have hy0 : 0 < y n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hYn
      exact lt_irrefl _ hYn
    obtain ⟨e, he, hey, hen, -, -, -, -, -, hRank, hUcap, hVcap⟩ :=
      halfWordWindowCap hyn hy0 hno hm (hUV n) htn
    have hcard := Nat.add_le_add hUcap hVcap
    rw [← Nat.add_mul] at hcard
    have hcross := Nat.mul_le_mul_right e (hcard.trans (Nat.mul_le_mul_right (y n / e) hRank))
    rw [Nat.mul_assoc, Nat.div_mul_cancel hey] at hcross
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hcap : ((rowResidues (S n) (y n) (U n)).card : ℝ) +
        ((rowResidues (S n) (y n) (V n)).card : ℝ) ≤ (y n : ℝ) * C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hCn e he hey hen) (Nat.cast_nonneg _))
      rw [← mul_div_assoc, le_div_iff₀ he', mul_comm (y n : ℝ)]
      exact_mod_cast hcross
    rw [← add_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcap (Nat.cast_nonneg _)
  exact le_of_tendsto_of_tendsto (hUmass.add hVmass)
    (hy.tendsto.mul tendsto_const_nhds) hle

/-- **Repeated windows.** For `4 m` copies of one window, both inputs of the half-word cap
are the same window up to trimming, so its rank is at most half the raw cap. The window
mass is at most `Y C` once `C` bounds `⌊halfWordRankCap / 2⌋ / e` at every possible quotient
order. -/
theorem windowMass_le_of_halfWordCap {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y u C : ℝ} {y : ℕ → ℕ} {m : ℕ}
    (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y) (hm : 0 < m)
    (hu : 0 ≤ u) (hbudget : (4 * (m : ℝ)) * u ≤ 1 + Y)
    (hC : ∀ᶠ n in l, ∀ e : ℕ, 0 < e → e ∣ y n → ¬ e ∣ n →
      ((halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) / 2 : ℕ) : ℝ) / e ≤ C) :
    windowMass P Y u ≤ Y * C := by
  obtain ⟨U, V, hU, -, hUV, htrim⟩ := exists_halfWordTrim hP hy hm hu le_rfl
    (by rw [show (2 * (m : ℝ)) * (u + u) = 4 * m * u by ring]; exact hbudget)
  have hUmass := Shared.projectedPrefixLimit l S P y Y hP.toIsProfile hy U u hU
  have hle : ∀ᶠ n in l, ((rowResidues (S n) (y n) (U n)).card : ℝ) / n ≤ (y n : ℝ) / n * C := by
    filter_upwards [htrim, hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hC]
      with n htn hno hyn hYn hCn
    have hy0 : 0 < y n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hYn
      exact lt_irrefl _ hYn
    obtain ⟨e, he, hey, hen, -, hsub, -, -, -, hRank, hUcap, -⟩ :=
      halfWordWindowCap hyn hy0 hno hm (hUV n) htn
    have hsub' := Finset.card_le_card hsub
    have hhalf : ((rowResidues (S n) (y n) (U n)).image (ZMod.cast : ZMod (y n) → ZMod e)).card ≤
        halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) / 2 :=
      (Nat.le_div_iff_mul_le two_pos).mpr (by omega)
    have hcross : (rowResidues (S n) (y n) (U n)).card * e ≤
        halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) / 2 * y n := by
      calc _ ≤ _ * (y n / e) * e := Nat.mul_le_mul_right e hUcap
        _ ≤ _ * (y n / e) * e := Nat.mul_le_mul_right e (Nat.mul_le_mul_right _ hhalf)
        _ = _ := by rw [Nat.mul_assoc, Nat.div_mul_cancel hey]
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hcap : ((rowResidues (S n) (y n) (U n)).card : ℝ) ≤ (y n : ℝ) * C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hCn e he hey hen) (Nat.cast_nonneg _))
      rw [← mul_div_assoc, le_div_iff₀ he', mul_comm (y n : ℝ)]
      exact_mod_cast hcross
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcap (Nat.cast_nonneg _)
  exact le_of_tendsto_of_tendsto hUmass (hy.tendsto.mul tendsto_const_nhds) hle

end Erdos361
