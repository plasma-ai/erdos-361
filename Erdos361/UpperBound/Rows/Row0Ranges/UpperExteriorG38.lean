module

public import Erdos361.UpperBound.Rows.Row0Ranges.CellRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighTarget
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The trimmed mixed word for the G38 range -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0Ranges

open Shared

/-- A grouped pure word with a closed budget after trimming. The removed sites cost their
width even when the trimmed word is exactly at its budget endpoint. -/
theorem exterior_trimmed_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 1 / 30 < P (7 / 30)) (ha : 0 < a)
    {p h : ℕ} (hp : 0 < p) (hh : 2 ≤ h) {t δ : ℝ} (hδ : 0 ≤ δ) (ht : 0 < t - δ)
    (hfit : (h : ℝ) * (t - δ) ≤ 1 + p * a) {u l : ℚ} (hu : t - δ ≤ u)
    (hl : 0 < l) (hly : (l : ℝ) ≤ p * a) :
    (h : ℝ) * windowMass P (p * a) t ≤
      (p * a) * (Certificates.Row0SmallCells.wordCap 8 false u 0 l h 0 0 : ℝ) + h * δ := by
  let Y := (p : ℝ) * a
  let C := Y * (Certificates.Row0SmallCells.wordCap 8 false u 0 l h 0 0 : ℝ)
  have hY := Row25.high_groupPeriod hP ha hp
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  change (h : ℝ) * windowMass P Y t ≤ C + h * δ
  by_contra! hbad
  have hgap : 0 < ((h : ℝ) * windowMass P Y t - C - h * δ) / h :=
    div_pos (by linarith) hhR
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min ht hgap)
  have hεt := hεlt.trans_le (min_le_left _ _)
  have hεgap := (lt_div_iff₀ hhR).mp (hεlt.trans_le (min_le_right _ _))
  have htrim : 0 ≤ t - δ - ε := by linarith
  have hstrict : (h : ℝ) * (t - δ - ε) < 1 + p * a := by
    nlinarith only [hfit, mul_pos hhR hε]
  have hw := wordRow_le_cap hP hdiv hexcess hY (h := h) (k := 0) (I := 0)
    (by omega) (by omega) htrim (le_refl (0 : ℝ)) (by simpa using htrim)
    (by simpa using hstrict) (u := u) (v := 0) (by linarith) (by simp) hl hly (Or.inl rfl)
  have hshort : (h : ℝ) * windowMass P Y (t - δ - ε) ≤ C := by
    simpa [C, Y] using hw
  have hrest := (Shared.windowMassBounds U S P _ _ hP.toIsProfile hY).2.1
    (t - δ - ε) t (by linarith)
  change windowMass P Y t - windowMass P Y (t - δ - ε) ≤ t - (t - δ - ε) at hrest
  nlinarith only [hshort, hεgap, mul_le_mul_of_nonneg_left hrest hhR.le]

/-- Four full slots and one shorter slot at any strictly budgeted cutoff. -/
theorem g38_strict_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 1 / 30 < P (7 / 30))
    (ha₀ : 1 / 250 ≤ a) (ha₁ : a ≤ 7 / 30) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 7 / 30)
    (hbudget : 4 * (7 / 30) + t < 1 + a) :
    4 * windowMass P a (7 / 30) + windowMass P a t ≤ 67 * a / 64 := by
  have ha : 0 < a := by linarith
  let Y := fun n => leastPositive (S n)
  have hY : IsActualPeriod U S Y a := leastPositive_actualPeriod hP ha
  have hU := hP.le_atTop
  suffices hb : ((4 : ℕ) : ℝ) * windowMass P a (7 / 30) + ((1 : ℕ) : ℝ) * windowMass P a t ≤
      a * (1 + 3 / 64) by
    simp only [Nat.cast_ofNat, Nat.cast_one] at hb
    linarith
  refine wordRow_reduce (h := 4) (k := 1) (I := 1) (t₁ := 7 / 30) hP hdiv hY
    (by decide) (by decide)
    (by norm_num) ht₀ (by simpa using ht₁) (by simpa using hbudget) ?_ ?_
  · norm_num
    linarith
  intro e _ hfacts
  have he64 := fixedOrder_ge_64 hP hdiv hexcess ha₀ ha₁ hY (by linarith)
    (by decide : 4 ≤ 4) hfacts
  let E := fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊
  let T := fun n : ℕ => ⌊t * n⌋₊
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₀))
  have h₀ := projectedPrefixLimit U S P Y a hP.toIsProfile hY E (7 / 30) hE
  have h₁ := projectedPrefixLimit U S P Y a hP.toIsProfile hY T t hT
  simp only [Nat.cast_ofNat, Nat.cast_one]
  refine le_of_tendsto_of_tendsto ((h₀.const_mul 4).add (h₁.const_mul 1))
    (hY.tendsto.mul_const _) ?_
  filter_upwards [hfacts, hU (eventually_gt_atTop 0)] with n
    ⟨he0, hey, _, _, hrank, _, _, _, hcount⟩ hn
  change 4 * (rowResidues (S n) e (E n)).card + 1 * (rowResidues (S n) e (T n)).card +
    2 + _ ≤ e + 4 + 1 at hrank
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he' : (64 : ℝ) ≤ e := by exact_mod_cast he64
  have hdvd : ((Y n / e : ℕ) : ℝ) = (Y n : ℝ) / e :=
    Nat.cast_div hey (by exact_mod_cast he0.ne')
  have hcard : 4 * (rowResidues (S n) (Y n) (E n)).card +
      (rowResidues (S n) (Y n) (T n)).card ≤ (e + 3) * (Y n / e) := by
    simp only [one_mul] at hrank hcount
    have hcnt : 4 * (rowResidues (S n) (Y n) (E n)).card +
        (rowResidues (S n) (Y n) (T n)).card ≤
        (4 * (rowResidues (S n) e (E n)).card + (rowResidues (S n) e (T n)).card) *
          (Y n / e) := by
      exact le_trans (Nat.le_add_right _ _) hcount
    exact hcnt.trans (Nat.mul_le_mul_right _ (by omega))
  have hcard' : 4 * ((rowResidues (S n) (Y n) (E n)).card : ℝ) +
      (rowResidues (S n) (Y n) (T n)).card ≤ (e + 3) * ((Y n : ℝ) / e) := by
    rw [← hdvd]
    exact_mod_cast hcard
  have hrate : ((e : ℝ) + 3) / e ≤ 1 + 3 / 64 := by
    rw [div_le_iff₀ (show (0 : ℝ) < e by linarith)]
    linarith
  have hp : ((e : ℝ) + 3) * ((Y n : ℝ) / e) ≤ (Y n : ℝ) * (1 + 3 / 64) := by
    calc
      _ = (((e : ℝ) + 3) / e) * Y n := by ring
      _ ≤ (1 + 3 / 64) * Y n := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have hfin := div_le_div_of_nonneg_right (hcard'.trans hp) hn'.le
  convert hfin using 1 <;> ring

/-- The G38 word with four full slots and one slot through 7/30 - 2a. Its order floor
bounds the trimmed word by 67a/64; restoring the discarded sites costs their width. -/
theorem g38_trimmed_mixed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 1 / 30 < P (7 / 30))
    (ha₀ : 2 / 45 ≤ a) (ha₁ : a ≤ 14091 / 250000) :
    4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 2 * a) ≤
      67 * a / 64 + max 0 (5 * (7 / 30) - 1 - 3 * a) := by
  let v : ℝ := 7 / 30 - 2 * a
  let δ : ℝ := max 0 (5 * (7 / 30) - 1 - 3 * a)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : 5 * (7 / 30) - 1 - 3 * a ≤ δ := le_max_right _ _
  have hv : 0 < v - δ := by
    have h : δ < v := max_lt (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    linarith
  change 4 * windowMass P a (7 / 30) + windowMass P a v ≤ 67 * a / 64 + δ
  by_contra! h
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hv (sub_pos.mpr h))
  have hεv := hεlt.trans_le (min_le_left _ _)
  have hεh := hεlt.trans_le (min_le_right _ _)
  have ht : 0 ≤ v - δ - ε := by linarith
  have hz : v - δ - ε ≤ v := by linarith
  have hword := g38_strict_mixed hP hdiv hexcess (by linarith) (by linarith) ht
    (by dsimp [v] at hz ⊢; linarith) (by dsimp [v]; linarith)
  have hrestore := profile_sub_le hP.toIsProfile hz
  have hmon := profile_monotone hP.toIsProfile (show v - δ - ε - a ≤ v - a by linarith)
  unfold windowMass at hword hεh
  linarith only [hword, hεh, hrestore, hmon]

end Erdos361.Row0Ranges
