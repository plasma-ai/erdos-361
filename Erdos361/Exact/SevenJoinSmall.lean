module

public import Erdos361.Exact.SevenJoinSmallSupport
import Erdos361.Exact.SevenJoinSmallZero
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Rows.Row15.Rate
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The order-seven join at small minimum scales

The ramp at the preceding cutoff forces more than three elevenths of
the residues in the last window. The fourfold projection then has
order seven and two labels, so equality fills the zero class.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem seven_join_small_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hhi : s ≤ 37 / 150) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (ha : 0 < a) (ha' : a ≤ s - 1 / 6) :
    ∀ᶠ n : ℕ in U, 3 * (leastPositive (S n) : ℝ) / 11 <
      (rowResidues (S n) (leastPositive (S n)) ⌊s * n⌋₊).card := by
  have hcap : P (s - a) ≤ (2 * (s - a) - 1 / 6) / 7 := by
    rcases le_total (s - a) (1 / 5) with h | h
    · exact (anchorA9 (by linarith) (by linarith)).profile_le hP hd ha.le (by linarith)
    · exact (Row15.scaled_all h (by linarith)).profile_le hP hd ha.le (by linarith)
  have hgap : (3 / 11) * a < windowMass P a s := by
    unfold windowMass
    linarith
  let T (n : ℕ) := ⌊s * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hperiod := Row2.minimumPeriod hP (hd.mono fun _ hn => hn.2) ha
  have hlim := Shared.projectedPrefixLimit U S P _ a hP.toIsProfile hperiod T _ hT
  filter_upwards [(hP.scale.const_mul (3 / 11)).eventually_lt hlim hgap,
    hP.le_atTop (eventually_gt_atTop 0)] with n h hn
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
  change 3 * (leastPositive (S n) : ℝ) / 11 <
    (rowResidues (S n) (leastPositive (S n)) (T n)).card
  linarith only [h]

/-- The last projected window forces the entire zero class whenever the
preceding cutoff is still on the ramp. -/
theorem seven_join_ramp_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 1 / 5 < s) (hhi : s ≤ 37 / 150)
    (hm : (2 * s - 1 / 6) / 7 ≤ P s) (ha : a ≤ s - 1 / 6) :
    P s = (2 * s - 1 / 6) / 7 ∧
      ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 = s := by
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hupper := (Row15.scaled_all hlo.le hhi).profile_le hP hd
    ha₀ (by linarith)
  refine ⟨by linarith, ?_⟩
  let T (n : ℕ) := ⌊s * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hrow : ∀ᶠ n : ℕ in U, 3 * (x n : ℝ) / 11 < (rowResidues (S n) (x n) (T n)).card := by
    rcases ha₀.eq_or_lt with h | h
    · exact seven_join_small_zero hP hd hlo hm h.symm
    · exact seven_join_small_positive hP hd hhi hm h ha
  have hrate : Row15.rho 4 = 3 / 11 := by
    have h : (Certificates.Row15Rates.rho 4).val = 3 / 11 := by decide +kernel
    rw [Row15.rho, h]
    norm_num
  have hproj : ∀ᶠ n : ℕ in U, ∃ C : Finset (ZMod 7), C.card = 2 ∧
      T2.PowerQuotient (S n) n (x n) (T n) 4 7 C := by
    filter_upwards [hd, hP.omits, hrow, hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hno hdense hn₀
    have hbudget : 4 * T n + 1 ≤ n + x n := by
      have ht : (T n : ℝ) ≤ s * n :=
        Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      have hlt : 4 * T n < n := by
        exact_mod_cast (show (4 : ℝ) * T n < n by
          linarith [mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg (α := ℝ) n),
            Nat.cast_pos (α := ℝ) |>.mpr hn₀])
      omega
    rcases Row15.projectedPower_rate_or_exception hn.1 (Row2.leastPositive_mem hn.2) hn.2 hno
        (by decide) (by decide) hbudget with h | ⟨C, _, hQ, hcard, _⟩
    · rw [hrate] at h
      unfold x at hdense
      linarith only [hdense, h]
    · exact ⟨C, hcard, hQ⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hproj
  exact seven_join_small_support hP hlo hm hC.exists.choose_spec.1 (hC.mono fun _ hn => hn.2)

/-- At scales through 2/25, only the order-seven progression can realize
the value at 37/150. -/
theorem seven_join_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 7 / 150 ≤ P (37 / 150)) (ha : a ≤ 2 / 25) :
    P (37 / 150) = 7 / 150 ∧
      ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S (37 / 150) 7 μ lam → μ 0 = 37 / 150 := by
  obtain ⟨he, hzero⟩ := seven_join_ramp_small (s := 37 / 150) hP hd (by norm_num) le_rfl
    (by linarith) (by linarith)
  exact ⟨by linarith, hzero⟩

end Erdos361.Reciprocal
