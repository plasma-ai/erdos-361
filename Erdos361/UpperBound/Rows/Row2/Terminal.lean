module

public import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The terminal scales of middle row 2

The fourth word bounds a window at any cutoff `t` for which `4t ≤ 1+a`.
When `a ≥ 1/7`, the window at `min s ((1+a)/4)` leaves no residual prefix.
For `a ≥ 11/56`, reflection in the missing site `n/2` gives the bound directly.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row2

open Shared
open OpenMathAgents (sumFinset)

private theorem fourthRank {e r : ℕ} (hnot : ¬ e ∣ 420) (hodd : Odd e → 4 * r ≤ e + 1)
    (heven : Even e → 4 * r ≤ e) : 11 * r ≤ 3 * e := by
  rcases Nat.even_or_odd e with he | ho
  · have := heven he
    omega
  have h := hodd ho
  by_cases hlarge : 11 ≤ e
  · omega
  have he0 : 0 < e := by obtain ⟨k, hk⟩ := ho; omega
  have he10 : e ≤ 10 := by omega
  interval_cases e <;> first | contradiction | omega

/-- The fourth-word half-rank bound on multiples of `420`. -/
theorem fourth_window_card {S : AddSubmonoid ℕ} {n y T : ℕ} (hn : n ∉ S) (hd : 420 ∣ n)
    (hy : y ∈ S) (hy0 : 0 < y) (hT : 4 * T + 1 ≤ n + y) :
    11 * (rowResidues S y T).card ≤ 3 * y := by
  classical
  have : NeZero y := ⟨hy0.ne'⟩
  let R := rowResidues S y T
  have hR : (0 : ZMod y) ∈ R := zero_mem_rowResidues S y T
  have hmiss : (n : ZMod y) ∉ sumFinset (fun _ : Fin 4 => R) := by
    apply wordOmission S n y 4 (fun _ => T) hn hy hy0
    simpa [Finset.sum_const, mul_comm] using hT
  obtain ⟨e, hey, he0, hpre, -, hpartial, -, hcard⟩ :=
    kneserZModQuotient y 4 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he0.ne'⟩
  let C := R.image (ZMod.cast : ZMod y → ZMod e)
  have hecast : ((n : ZMod y).cast : ZMod e) = n := ZMod.cast_natCast hey n
  have hzero : (0 : ZMod e) ∈ C := Finset.mem_image.mpr ⟨0, hR, by simp⟩
  have hcnot := mt (hpre (n : ZMod y)).mpr hmiss
  rw [hecast] at hcnot
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 4 => C) at hcnot
  have hsum4 : sumFinset (fun _ : Fin 4 => C) = (C + C) + (C + C) := by
    change 0 + C + C + C + C = (C + C) + (C + C)
    simp [add_assoc]
  rw [hsum4] at hcnot
  have hnot : ¬ e ∣ 420 := by
    intro he
    have he' : (n : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff n e).mpr (he.trans hd)
    exact hcnot (he' ▸ Finset.mem_add.mpr
      ⟨0, Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩,
        0, Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩, by simp⟩)
  have hsum2 : sumFinset (fun _ : Fin 2 => C) = C + C := by
    change 0 + C + C = C + C
    rw [zero_add]
  have hdouble : 2 * C.card ≤ (C + C).card + 1 := by
    have h := (hpartial 2 (by decide) (by decide)).2
    change (∑ _ : Fin 2, C.card) ≤ (sumFinset (fun _ : Fin 2 => C)).card + (2 - 1) at h
    simpa [hsum2, Fin.sum_univ_two, two_mul] using h
  have hw := halfWordZMod e n (C + C) hcnot
  have hnEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hd)
  have hr := fourthRank (r := C.card) hnot (fun ho => by have := hw.1 ho; omega)
    (fun he => by have := hw.2 he hnEven; omega)
  have hsize : R.card * e ≤ C.card * y := hcard 0
  have hcalc : (11 * R.card) * e ≤ (3 * y) * e := calc
    (11 * R.card) * e = 11 * (R.card * e) := by ring
    _ ≤ 11 * (C.card * y) := Nat.mul_le_mul_left _ hsize
    _ = (11 * C.card) * y := by ring
    _ ≤ (3 * e) * y := Nat.mul_le_mul_right _ hr
    _ = (3 * y) * e := by ring
  exact Nat.le_of_mul_le_mul_right hcalc he0

/-- The fourth-word half-rank bound passes to the normalized window mass. -/
theorem fourth_window {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile l S P a) (hd : ∀ᶠ n in l, 420 ∣ n)
    (hmin : ∀ᶠ n in l, 0 < leastPositive (S n)) (ha : 0 < a) (ht : 0 ≤ t)
    (hbudget : 4 * t ≤ 1 + a) : windowMass P a t ≤ 3 * a / 11 := by
  let y := fun n => leastPositive (S n)
  have hy : IsActualPeriod l S y a := minimumPeriod hP hmin ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, -, hbud, horder, hcard⟩ := inwardTrim l S P y a (fun n => n) 1 4
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  have hle : ∀ᶠ n in l, 11 * (((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n) ≤
      3 * ((y n : ℝ) / n) := by
    filter_upwards [hbud, hd, hP.omits, hmin, hy.mem] with n hb hdn hnm hy0 hyn
    have hs (i : Fin 4) : T i n = T 0 n :=
      le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hf := fourth_window_card hnm hdn hyn hy0 hb
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg n)
  have hlim := le_of_tendsto_of_tendsto ((hcard 0).const_mul 11) (hy.tendsto.const_mul 3) hle
  linarith

/-- From scale `1/7` onward, the fourth word and reflection at `n/2` suffice. -/
theorem terminal : ScaledPrefixBound 420 cutoff bound (1 / 7) cutoff := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha _ hbig
  have hmin := hS.mono fun _ hn => hn.2
  have h420 := hS.mono fun _ hn => hn.1
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_cases hsmall : a ≤ 11 / 56
  · let t := min cutoff ((1 + a) / 4)
    have ht : 0 ≤ t := le_min (by norm_num [cutoff]) (by linarith)
    have hts : t ≤ cutoff := min_le_left _ _
    have hbud : 4 * t ≤ 1 + a := by linarith [min_le_right cutoff ((1 + a) / 4)]
    have hbot : t - a ≤ a := by linarith
    have hmass := fourth_window hP h420 hmin (by linarith) ht hbud
    rw [windowMass, hzero _ hbot, sub_zero] at hmass
    have hshell := profile_sub_le hP.toIsProfile hts
    dsimp [t] at hmass hshell
    rcases le_total cutoff ((1 + a) / 4) with ht' | ht'
    · rw [min_eq_left ht'] at hmass hshell
      norm_num [bound] at hbig
      linarith
    · rw [min_eq_right ht'] at hmass hshell
      norm_num [bound, cutoff] at hbig hshell
      linarith
  · let m (n : ℕ) := n / 2
    let b (n : ℕ) := ⌊(17 / 28 : ℝ) * m n⌋₊
    let c (n : ℕ) := m n - b n - 1
    have hm : ∀ᶠ n in (U : Filter ℕ), (m n : ℝ) = (n : ℝ) / 2 := by
      filter_upwards [h420] with n hn
      have he : 2 ∣ n := (by decide : 2 ∣ 420).trans hn
      have hh : 2 * m n = n := Nat.mul_div_cancel' he
      have hh' : (2 : ℝ) * m n = n := by exact_mod_cast hh
      linarith
    have hbL : Tendsto (fun n => (b n : ℝ) / n) U (𝓝 (17 / 56)) := by
      refine tendsto_div_of_abs_sub_le (K := 2) hP.le_atTop ?_
      filter_upwards [hm] with n hn
      have h := abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 17 / 28) (m n)
      change |(b n : ℝ) - (17 / 28 : ℝ) * m n| ≤ 2 at h
      rwa [hn, show (17 / 28 : ℝ) * ((n : ℝ) / 2) = (17 / 56 : ℝ) * n by ring] at h
    have hcL : Tendsto (fun n => (c n : ℝ) / n) U (𝓝 (11 / 56)) := by
      refine tendsto_div_of_abs_sub_le (K := 2) hP.le_atTop ?_
      filter_upwards [hm] with n hn
      have h := abs_reflectedCutoff_sub_le (by norm_num : (0 : ℝ) ≤ 17 / 28)
        (by norm_num : (17 / 28 : ℝ) ≤ 1) (m n)
      change |(c n : ℝ) - (1 - 17 / 28 : ℝ) * m n| ≤ 2 at h
      rwa [hn, show (1 - 17 / 28 : ℝ) * ((n : ℝ) / 2) = (11 / 56 : ℝ) * n by ring] at h
    have hleft := profileAlongCutoffs U S P hP.toIsProfile b _ hbL
    have hright := profileAlongCutoffs U S P hP.toIsProfile c _ hcL
    have hlim := le_of_tendsto_of_tendsto ((hleft.sub hright).const_mul 2) (hbL.sub hcL) ?_
    swap
    · filter_upwards [hP.omits, h420, hP.le_atTop (eventually_ge_atTop 2)] with n hn hdn hn2
      have he : 2 ∣ n := (by decide : 2 ∣ 420).trans hdn
      have hmS : m n ∉ S n := (reflection (S n) n hn).2 2 he
      have hmpos : 0 < m n := by dsimp [m]; omega
      have hmpos' : (0 : ℝ) < m n := by exact_mod_cast hmpos
      have hbm' : b n < m n := Nat.floor_lt (by positivity) |>.mpr (by linarith)
      have hbm := hbm'.le
      have hmb : m n ≤ 2 * b n + 1 := by
        have h := Nat.lt_floor_add_one ((17 / 28 : ℝ) * m n)
        change (17 / 28 : ℝ) * m n < (b n : ℝ) + 1 at h
        have hh : (m n : ℝ) < 2 * (b n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (m n)]
        have hh' : m n < 2 * b n + 2 := by exact_mod_cast hh
        omega
      have hcb : c n ≤ b n := by dsimp [c]; omega
      have hreflect : m n - c n - 1 = b n := by dsimp [c]; omega
      have hf := pairCount_prefix hmS hcb hbm
      rw [hreflect] at hf
      have hreal : (semigroupPrefixCard (S n) (b n) : ℝ) +
          semigroupPrefixCard (S n) (b n) + c n ≤
          b n + semigroupPrefixCard (S n) (c n) + semigroupPrefixCard (S n) (c n) := by
        exact_mod_cast hf
      rw [← sub_div, ← sub_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    rw [hzero (11 / 56) (le_of_not_ge hsmall), sub_zero] at hlim
    have hmono := profile_monotone hP.toIsProfile (by norm_num [cutoff] : cutoff ≤ 17 / 56)
    norm_num [bound] at hbig
    linarith

end Erdos361.Row2
