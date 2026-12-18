module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exact comparison for the step-two donor branch -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0Ranges

/-- The three growing-order rows and the step-two donor vacancy bound close the
parity branch of the FixedLarge middle cells. The two bounds meet at 13/180. -/
theorem fixedMiddle_parity_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 1 / 16 ≤ a)
    (h₁ : windowMass P a (7 / 30) + 5 * windowMass P a (7 / 30 - a) ≤ a)
    (h₂ : 3 * windowMass P a (7 / 30) + 2 * windowMass P a (7 / 30 - a) ≤ a)
    (h₃ : 3 * windowMass P a (7 / 30) + 4 * windowMass P a (7 / 30 - 2 * a) ≤ a)
    (hparity : windowMass P a (7 / 30 - 2 * a) ≤ (1 / 12 - a) / 2) :
    P (7 / 30) ≤ 1 / 30 := by
  have hsum := windowTelescoping hP (7 / 30) 3 (by norm_num; linarith)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num at hsum
  rcases le_or_gt a (13 / 180) with hlo | hhi
  · have h : P (7 / 30) ≤ 6 * a / 13 := by linarith only [hsum, h₁, h₂, h₃]
    linarith only [h, hlo]
  · have h : P (7 / 30) ≤ 5 * a / 13 + (1 / 12 - a) / 2 := by
      linarith only [hsum, h₁, h₂, hparity]
    linarith only [h, hhi]

/-- Reflection in the omitted even target preserves the parity of a single-class donor. -/
private theorem parity_reflected_card {S : AddSubmonoid ℕ} {N x : ℕ} {X : Finset ℕ}
    (homit : N ∉ S) (heven : N % 2 = 0) (hroom : 2 * x ≤ N)
    (hX : ∀ z ∈ X, z ∈ S ∧ x ≤ z ∧ z + x ≤ N)
    (hclass : ∀ z ∈ X, ∀ w ∈ X, z ≡ w [MOD 2]) :
    (4 : ℤ) * X.card ≤ (N : ℤ) - 2 * x + 2 := by
  classical
  let R := X.image (fun z => N - z)
  have hR (z : ℕ) (hz : z ∈ R) :
      z ∉ S ∧ x ≤ z ∧ z + x ≤ N ∧ ∃ w ∈ X, z % 2 = w % 2 := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hwS, hwlo, hwhi⟩ := hX w hw
    refine ⟨fun hs => homit ?_, by omega, by omega, w, hw, by omega⟩
    simpa only [Nat.add_sub_of_le (show w ≤ N by omega)] using S.add_mem hwS hs
  have hdisj : Disjoint X R := Finset.disjoint_left.mpr fun z hz hr => (hR z hr).1 (hX z hz).1
  have hcard : R.card = X.card := Finset.card_image_iff.mpr fun z hz w hw heq => by
    have := (hX z hz).2.2
    have := (hX w hw).2.2
    change N - z = N - w at heq
    omega
  have hsites (z : ℕ) (hz : z ∈ X ∪ R) :
      x ≤ z ∧ z + x ≤ N ∧ ∃ w ∈ X, z % 2 = w % 2 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ⟨(hX z hz).2.1, (hX z hz).2.2, z, hz, rfl⟩
    · exact (hR z hz).2
  have hpack := Shared.mul_card_le_of_modEq (F := X ∪ R) (A := x) (B := (N : ℤ) - x) (e := 2)
    (fun z hz => by obtain ⟨hlo, hhi, _⟩ := hsites z hz; exact ⟨by omega, by omega⟩)
    (fun z hz w hw => by
      obtain ⟨u, hu, hzu⟩ := (hsites z hz).2.2
      obtain ⟨v, hv, hwv⟩ := (hsites w hw).2.2
      exact hzu.trans ((hclass u hu v hv).trans hwv.symm))
  rw [Finset.card_union_of_disjoint hdisj, hcard, max_eq_right (by omega)] at hpack
  push_cast at hpack
  linarith

/-- An actual short prefix in a single parity class pays the parity vacancy. -/
theorem fixedMiddle_class_vacancy {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hlo : 13 / 180 ≤ a) (hhi : a ≤ 19 / 240)
    {r : ZMod 2} (hlabel : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z →
      z ≤ ⌊(7 / 30 - 2 * a) * n⌋₊ → z ∈ S n → (z : ZMod 2) = r) :
    windowMass P a (7 / 30 - 2 * a) ≤ (1 / 12 - a) / 2 := by
  classical
  let t : ℝ := 7 / 30 - 2 * a
  let x (n : ℕ) := leastPositive (S n)
  let X (n : ℕ) := (Finset.Icc 1 ⌊t * n⌋₊).filter (· ∈ S n)
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := hP.tendsto t
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hsafe : a < min (1 / 12) (1 / 6 - t) := lt_min (by linarith) (by dsimp [t]; linarith)
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hbound : 4 * P t ≤ 1 / 6 - 2 * a + 2 * 0 := by
    apply le_of_tendsto_of_tendsto (hmass.const_mul 4)
      (((tendsto_const_nhds (x := (1 / 6 : ℝ))).sub (hx.const_mul 2)).add (h1n.const_mul 2))
    filter_upwards [hdiv, hP.omits, hlabel, hx.eventually (gt_mem_nhds hsafe),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hnS hclass hsmall hn₀
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have h12 : 12 ∣ n := dvd_trans (by decide : 12 ∣ 60060) hn
    have h6 : 6 * (n / 6) = n := by omega
    have htarget : n / 6 ∉ S n := fun h => hnS (by
      simpa only [smul_eq_mul, h6] using (S n).nsmul_mem h 6)
    have hx₁ := (div_lt_iff₀ hnr).mp (hsmall.trans_le (min_le_left _ _))
    have hx₂ := (div_lt_iff₀ hnr).mp (hsmall.trans_le (min_le_right _ _))
    have hfloor : (⌊t * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg (by dsimp [t]; linarith) hnr.le)
    have hroom : 12 * x n ≤ n := by
      exact_mod_cast (show (12 : ℝ) * x n ≤ n by linarith only [hx₁])
    have hcut : 6 * (⌊t * n⌋₊ + x n) ≤ n := by
      exact_mod_cast (show (6 : ℝ) * (⌊t * n⌋₊ + (x n : ℝ)) ≤ n by linarith only [hx₂, hfloor])
    have hmem (z : ℕ) (hz : z ∈ X n) : (1 ≤ z ∧ z ≤ ⌊t * n⌋₊) ∧ z ∈ S n := by
      simpa only [X, Finset.mem_filter, Finset.mem_Icc] using hz
    have hpack := parity_reflected_card (N := n / 6) (x := x n) (X := X n) htarget
      (by omega) (by omega) (fun z hz => by
        obtain ⟨⟨hz₀, hzE⟩, hzS⟩ := hmem z hz
        exact ⟨hzS, Nat.sInf_le (s := {z | 0 < z ∧ z ∈ S n}) ⟨hz₀, hzS⟩, by omega⟩)
      (fun z hz w hw => by
        obtain ⟨⟨hz₀, hzE⟩, hzS⟩ := hmem z hz
        obtain ⟨⟨hw₀, hwE⟩, hwS⟩ := hmem w hw
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
          ((hclass z hz₀ hzE hzS).trans (hclass w hw₀ hwE hwS).symm))
    have hpackR : 4 * ((X n).card : ℝ) ≤ ((n / 6 : ℕ) : ℝ) - 2 * (x n : ℝ) + 2 := by
      simpa only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
        (Int.cast_le (R := ℝ)).mpr hpack
    have h6R : (6 : ℝ) * (n / 6 : ℕ) = n := by exact_mod_cast h6
    change 4 * (((X n).card : ℝ) / n) ≤ 1 / 6 - 2 * ((x n : ℝ) / n) + 2 * (1 / n)
    field_simp [hnr.ne']
    linarith only [hpackR, h6R]
  have hnonneg := Shared.profile_nonneg hP.toIsProfile (t - a)
  change P t - P (t - a) ≤ (1 / 12 - a) / 2
  linarith

end Erdos361.Row0Ranges
