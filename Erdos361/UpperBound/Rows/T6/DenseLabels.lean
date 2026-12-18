module

public import Erdos361.UpperBound.Rows.T6.DenseConductor
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Labels at a dense-prefix conductor -/

@[expose] public section

open Filter

namespace Erdos361.T6

open Erdos361.Certificates.Dense (Admissible conductor)

/-- The normalized labels of all semigroup members through a cutoff, including zero. -/
noncomputable def denseLabels (S : AddSubmonoid ℕ) (T d u : ℕ) : Finset (ZMod d) := by
  classical
  exact ((Finset.Icc 0 T).filter (· ∈ S)).image fun z : ℕ => (u : ZMod d) * z

private theorem small_normalization : ∀ (d : Fin 31) (r : Fin 30), 8 ≤ d.val → 0 < r.val → r.val < d.val →
    ∃ u : Fin 30, u.val.Coprime d.val ∧ (u.val * r.val) % d.val = r.val.gcd d.val := by
  decide +kernel

/-- Every remaining conductor order has height strictly below one tenth. -/
theorem conductor_lt_one_tenth {d : ℕ} (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30) :
    (conductor d : ℝ) < 1 / 10 := by
  interval_cases d <;> norm_num [conductor]

/-- The conductor supplies a fixed unit normalization, an admissible support and its
eventual realization at the counting cutoff. The target is a proper divisor of the
conductor order and is divisible by the gcd with the target class. -/
theorem denseLabels_of_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d D : ℕ} (hP : StandingProfile U S P a) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 3 / 10)
    (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30) (hD : ∀ᶠ n in U, D ∣ n) (hnot : ∀ᶠ n in U, ¬ d ∣ n)
    (htail : DenseConductor U S d) :
    ∃ (b u : ℕ) (E : Finset ℕ), 0 < b ∧ b < d ∧ b ∣ d ∧ D.gcd d ∣ b ∧ u.Coprime d ∧
      E ⊆ Finset.Ioo 0 d ∧ Admissible d b E ∧ ∀ᶠ n : ℕ in U,
        (u : ZMod d) * (n : ZMod d) = b ∧
        denseLabels (S n) ⌊s * n⌋₊ d u = (insert 0 E).image (Nat.cast : ℕ → ZMod d) := by
  classical
  have hd : 0 < d := by omega
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨r, hrd, hr⟩ := Shared.boundedEventuallyConst U (fun n => n % d) d
    (Eventually.of_forall fun n => (Nat.mod_lt n hd).le)
  obtain ⟨n, hn, hnD, hnd⟩ := (hr.and (hD.and hnot)).exists
  have hrlt : r < d := hn ▸ Nat.mod_lt n hd
  have hr₀ : 0 < r := by
    by_contra! h
    exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
  obtain ⟨u, hu, hub⟩ := small_normalization ⟨d, by omega⟩ ⟨r, by omega⟩ hd₀ hr₀ hrlt
  let b := r.gcd d
  have hb₀ : 0 < b := Nat.gcd_pos_of_pos_left d hr₀
  have hbD : b ∣ d := Nat.gcd_dvd_right r d
  have hbr : b ≤ r := Nat.le_of_dvd hr₀ (Nat.gcd_dvd_left r d)
  have hbclass : D.gcd d ∣ b := by
    rw [show b = d.gcd n by rw [Nat.gcd_rec, hn]]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right D d) ((Nat.gcd_dvd_left D d).trans hnD)
  have hu' : IsUnit (u.val : ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr hu
  have hb : ∀ᶠ n : ℕ in U, (u.val : ZMod d) * (n : ZMod d) = b := by
    filter_upwards [hr] with n hn
    change (u.val : ZMod d) * (n : ZMod d) = (r.gcd d : ℕ)
    rw [← ZMod.natCast_mod n d, hn, ← Nat.cast_mul, ← ZMod.natCast_mod (u.val * r) d, hub]
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    (fun n => denseLabels (S n) ⌊s * n⌋₊ d u.val)
  have hA₀ : 0 ∈ A := by
    obtain ⟨n, hn⟩ := hA.exists
    rw [← hn]
    exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩
  let E := (A.erase 0).image ZMod.val
  have hE : E ⊆ Finset.Ioo 0 d := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hne := (Finset.mem_erase.mp hx).1
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hne), ZMod.val_lt x⟩
  have hEA : (insert 0 E).image (Nat.cast : ℕ → ZMod d) = A := by
    rw [Finset.image_insert, Finset.image_image]
    rw [show (Nat.cast : ℕ → ZMod d) ∘ ZMod.val = id by
      funext x
      exact ZMod.natCast_zmod_val x]
    simp only [Nat.cast_zero, Finset.image_id]
    exact Finset.insert_erase hA₀
  refine ⟨b, u.val, E, hb₀, hbr.trans_lt hrlt, hbD, hbclass, hu, hE, ?_, ?_⟩
  · have hgap : (conductor d : ℝ) + 3 * s < 1 := by linarith [conductor_lt_one_tenth hd₀ hd₁]
    let ε := (1 - conductor d - 3 * s : ℝ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨n, hAn, hbn, htn, hno, hn0⟩ :=
      (hA.and (hb.and ((htail ε hε).and (hP.omits.and (hP.le_atTop (eventually_gt_atTop 0)))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hrep (r : ℕ) (h : r ∈ insert 0 E) : ∃ z ∈ S n, (z : ℝ) ≤ s * n ∧
        (u.val : ZMod d) * (z : ZMod d) = r := by
      have hrA : (r : ZMod d) ∈ denseLabels (S n) ⌊s * n⌋₊ d u.val := by
        rw [hAn, ← hEA]
        exact Finset.mem_image_of_mem _ h
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hrA
      obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨z, hzS, (Nat.cast_le.mpr (Finset.mem_Icc.mp hzT).2).trans (Nat.floor_le (by positivity)), heq⟩
    intro x hx y hy z hz hhit
    obtain ⟨x', hxS, hxT, hxL⟩ := hrep x hx
    obtain ⟨y', hyS, hyT, hyL⟩ := hrep y hy
    obtain ⟨z', hzS, hzT, hzL⟩ := hrep z hz
    let M := x' + y' + z'
    have hM : M ∈ S n := (S n).add_mem ((S n).add_mem hxS hyS) hzS
    have hM' : (M : ℝ) ≤ 3 * s * n := by dsimp [M]; push_cast; linarith
    have hMn : M ≤ n := by
      exact_mod_cast (hM'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hs₁ hn'.le, hn'.le] :
        3 * s * (n : ℝ) ≤ n))
    have hsum : ((M : ℕ) : ZMod d) = n := by
      apply hu'.mul_left_cancel
      dsimp [M]
      push_cast
      rw [mul_add, mul_add, hxL, hyL, hzL, hbn, ← Nat.cast_add, ← Nat.cast_add, ← ZMod.natCast_mod, hhit]
    have hdsub : d ∣ n - M := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hMn, hsum, sub_self]
    have hmargin : (conductor d + ε : ℝ) * n ≤ (n - M : ℕ) := by
      rw [Nat.cast_sub hMn]
      have hbnd : (conductor d + ε : ℝ) ≤ 1 - 3 * s := by dsimp [ε]; linarith
      linarith [mul_le_mul_of_nonneg_right hbnd hn'.le]
    have hrest := htn (n - M) (Nat.sub_le _ _) hdsub hmargin
    exact hno (by simpa [Nat.sub_add_cancel hMn] using (S n).add_mem hrest hM)
  · filter_upwards [hb, hA] with n hn hAn
    exact ⟨hn, hAn.trans hEA.symm⟩

end Erdos361.T6
