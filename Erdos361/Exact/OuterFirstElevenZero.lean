module

public import Erdos361.Exact.OuterProfileData
import Erdos361.Exact.RigidLev
import Erdos361.Exact.RigidTwo
import Erdos361.Exact.RigidZero
import Erdos361.Exact.RampShapeShift
import Erdos361.Exact.ZeroAffine
import Erdos361.Exact.ZeroLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The order-eleven ramp at zero minimum scale

The chord between the two reciprocal bounds is the order-eleven
ramp. Equality at an interior point forces equality at one tenth.
The mixed alternative there would need a target coprime to twelve.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s : ℝ}

/-- The reciprocal bound, together with the multiples case of equality
when the target shares a divisor with the mixed modulus. -/
private theorem reciprocal_bound {k : ℕ} (hk : 2 ≤ k) (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hdiv : ∀ᶠ n : ℕ in U, ∀ i : ℕ, 0 < i → i ≤ k → i ∣ n) :
    P (1 / (k : ℝ)) ≤ 1 / ((k : ℝ) * (k + 1)) ∧
    (1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ)) →
      (∀ᶠ n : ℕ in U, ¬ Nat.Coprime n (k + 2)) →
      Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
        multiplesInInterval (n / k) (k + 1)).card : ℝ) / n) U (𝓝 0)) := by
  by_cases hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ))
  case neg => exact ⟨(lt_of_not_ge hm).le, fun h => (hm h).elim⟩
  let C (n : ℕ) := (Finset.Icc 1 (n / k)).filter (· ∈ S n)
  let D (n : ℕ) := multiplesInInterval (n / k) (k + 1)
  have hU := hP.le_atTop
  have hc : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P (1 / (k : ℝ)))) := by
    change Tendsto (fun n => (semigroupPrefixCard (S n) (n / k) : ℝ) / n) U _
    simpa only [prefixDensity, div_mul_eq_mul_div, one_mul, Nat.floor_div_eq_div]
      using hP.tendsto (1 / (k : ℝ))
  by_cases hg : ∀ᶠ n in U, (C n).gcd id = k + 1
  · have hsub : ∀ᶠ n in U, C n ⊆ D n := by
      filter_upwards [hg] with n hn
      intro x hx
      have hd : k + 1 ∣ x := hn ▸ Finset.gcd_dvd (f := id) hx
      obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_image.mpr ⟨x / (k + 1), Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hx1 hd) (Nat.succ_pos k), Nat.div_le_div_right hxN⟩,
        Nat.mul_div_cancel' hd⟩
    constructor
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [le_div_iff₀ (by positivity)]
      apply le_of_tendsto (hc.mul_const _)
      filter_upwards [hsub, hU (eventually_gt_atTop 0)] with n hs hn
      have h := (Finset.card_le_card hs).trans_eq (multiplesInInterval_card _ (Nat.succ_pos k))
      rw [Nat.div_div_eq_div_mul] at h
      have h' := (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast h'
    · intro _ _
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hsub] with n hs
      change 0 = ((C n \ D n).card : ℝ) / n
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hs]
  have hne := Ultrafilter.eventually_not.mpr hg
  obtain ⟨heq, hgcd, _⟩ := rigid_lev (S := S) hU hk hm hc (by
    filter_upwards [hdiv, hP.omits, hne] with n hd hn hg
    exact ⟨hd, hn, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, hg⟩)
  refine ⟨heq.le, fun _ hn => ?_⟩
  have hS : ∀ᶠ n in U, k < leastNondivisor n ∧ 0 < leastPositive (S n) := by
    filter_upwards [hdiv, hx, hU (eventually_gt_atTop 0)] with n hd hx hn
    refine ⟨lt_of_not_ge (fun h => ?_), hx⟩
    exact leastNondivisor_not_dvd hn (hd _ (by have := two_le_leastNondivisor n; omega) h)
  rcases rigid_two hk hP hm hS (zero_rigidity hk hP hS hm) hgcd with h | ⟨_, hcop, _⟩
  · exact h
  · obtain ⟨n, h, hc⟩ := (hn.and hcop).exists
    exact (h hc).elim

/-- With nondecreasing increments, a positive excess over the chord
at any point would double each time we reflect the nearer endpoint. -/
private theorem chord_bound (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hl : P (1 / 10) ≤ 1 / 110) (hu : P (1 / 9) ≤ 1 / 90)
    (hs₀ : 1 / 10 ≤ s) (hs₁ : s ≤ 1 / 9) : P s ≤ 2 / 11 * s + -(1 / 110) := by
  let F (t : ℝ) := P t - (2 / 11 * t + -(1 / 110))
  by_contra! h
  have hF : 0 < F s := sub_pos.mpr h
  have hstep (t : ℝ) (ht₀ : 1 / 10 ≤ t) (ht₁ : t ≤ 1 / 9) :
      ∃ u : ℝ, 1 / 10 ≤ u ∧ u ≤ 1 / 9 ∧ 2 * F t ≤ F u := by
    rcases le_total (t - 1 / 10) (1 / 9 - t) with ht | ht
    · refine ⟨t + (t - 1 / 10), by linarith, by linarith, ?_⟩
      have hshift := ramp_shift hP hx (by norm_num) ht₀ (sub_nonneg.mpr ht₀)
      rw [add_sub_cancel] at hshift
      unfold F
      linarith
    · refine ⟨t - (1 / 9 - t), by linarith, by linarith, ?_⟩
      have hshift := ramp_shift (x := t - (1 / 9 - t)) (y := t) hP hx
        (by linarith) (by linarith) (sub_nonneg.mpr ht₁)
      rw [sub_add_cancel, add_sub_cancel] at hshift
      unfold F
      linarith
  have hrec (k : ℕ) : ∃ u : ℝ, 1 / 10 ≤ u ∧ u ≤ 1 / 9 ∧ (k + 1 : ℝ) * F s ≤ F u := by
    induction k with
    | zero => exact ⟨s, hs₀, hs₁, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht₀, ht₁, ht⟩ := ih
      obtain ⟨u, hu₀, hu₁, hu⟩ := hstep t ht₀ ht₁
      refine ⟨u, hu₀, hu₁, ?_⟩
      rw [Nat.cast_succ]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hF.le]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / F s)
  obtain ⟨u, hu₀, hu₁, hbound⟩ := hrec k
  have hsmall : F u ≤ 1 := by
    unfold F
    linarith [Shared.profile_le_self hP.toIsProfile (by linarith : 0 ≤ u)]
  linarith [(div_lt_iff₀ hF).mp hk]

private theorem full_label (hP : StandingProfile U S P 0)
    (hm : P (1 / 10) = 1 / 110)
    (hout : Tendsto (fun n => ((((Finset.Icc 1 (n / 10)).filter (· ∈ S n)) \
      multiplesInInterval (n / 10) 11).card : ℝ) / n) U (𝓝 0)) :
    Tendsto (fun n : ℕ => (11 : ℝ) * (labelMembers (S n) ⌊1 / 10 * (n : ℝ)⌋₊ 11 0).card / n)
      U (𝓝 (1 / 10)) := by
  let C (n : ℕ) := (Finset.Icc 1 (n / 10)).filter (· ∈ S n)
  let D (n : ℕ) := multiplesInInterval (n / 10) 11
  have hc : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (1 / 110)) := by
    have h := hP.tendsto (1 / 10)
    rw [hm] at h
    change Tendsto (fun n => (semigroupPrefixCard (S n) (n / 10) : ℝ) / n) U _
    simpa only [prefixDensity, div_mul_eq_mul_div, one_mul,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Nat.floor_div_eq_div] using h
  have hlim := (hc.sub hout).const_mul (11 : ℝ)
  rw [show (11 : ℝ) * (1 / 110 - 0) = 1 / 10 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards with n
  have heq : C n ∩ D n = labelMembers (S n) (n / 10) 11 0 := by
    ext x
    rw [Finset.mem_inter, mem_labelMembers, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨hc, hd⟩
      obtain ⟨hi, hS⟩ := Finset.mem_filter.mp hc
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, hS, dvd_mul_right _ _⟩
    · rintro ⟨hl, hu, hS, hd⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, hS⟩,
        Finset.mem_image.mpr ⟨x / 11, Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hl hd) (by decide), Nat.div_le_div_right hu⟩,
          Nat.mul_div_cancel' hd⟩⟩
  have hcard : (C n).card - (C n \ D n).card = (C n ∩ D n).card := by
    have := Finset.card_sdiff_add_card_inter (C n) (D n)
    omega
  have hf : ⌊1 / 10 * (n : ℝ)⌋₊ = n / 10 := by
    rw [div_mul_eq_mul_div, one_mul]
    simpa using Nat.floor_div_eq_div (K := ℝ) n 10
  change 11 * (((C n).card : ℝ) / n - ((C n \ D n).card : ℝ) / n) = _
  rw [← sub_div, ← Nat.cast_sub (Finset.card_le_card Finset.sdiff_subset),
    hcard, heq, hf, mul_div_assoc]

/-- The first prime ramp on the ninth band fills the zero label modulo
eleven when the least positive element has vanishing scale. -/
theorem outer_first_eleven_zero {a : ℝ} (D : OuterProfileData U S P a s 9)
    (h11 : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n) (hm : (2 * s - 1 / 10) / 11 ≤ P s)
    (ha : a = 0) : OuterProfileShape U S P s 9 := by
  subst a
  have hl := D.hl
  have hu := D.hu
  norm_num at hl hu
  obtain ⟨h₁₀, hmul⟩ := reciprocal_bound (k := 10) (by decide) D.hP D.hx D.hd
  have h₉ := (reciprocal_bound (k := 9) (by decide) D.hP D.hx
    (D.hd.mono fun _ hd i hi hi' => hd i hi (by omega))).1
  norm_num at h₉ h₁₀ hmul
  have hbound (u : ℝ) (hl : 1 / 10 ≤ u) (hu : u ≤ 1 / 9) :=
    chord_bound D.hP D.hx h₁₀ h₉ hl hu
  have hmass : 2 / 11 * s + -(1 / 110) ≤ P s := by linarith
  have hleft := zero_affine_left D.hP D.hx hu (fun u h => hbound u (hl.le.trans h))
    hmass (by norm_num) hl.le
  have heq : P (1 / 10) = 1 / 110 := by linarith
  have hout := hmul heq.ge (D.hd.mono fun _ hd =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (hd 2 (by decide) (by decide)) (by decide))
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨11, by decide, by decide, by decide, h11, ?_, ?_⟩)))
  · norm_num
    linarith [hbound s hl.le hu.le]
  · exact zero_label_full D.hP D.hx (by decide) (by norm_num) (full_label D.hP heq hout)
      (by linarith)

end Erdos361.Reciprocal
