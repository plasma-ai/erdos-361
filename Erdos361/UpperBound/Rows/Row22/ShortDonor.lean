module

public import Erdos361.UpperBound.Rows.Row22.Large
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The unsaturated short donor of row 22 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row22

open Shared

/-- A large-gap donor is either a step-three donor in a nonzero class or a unit donor in the
short wedge where the eightfold block can start above the target. -/
def LargeDonorGaps : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s b : ℝ)
    (d : ℕ) (ρ : ZMod d),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    4 / 3 * ((4 * s - 3 / 5) / 11) < a → a < s / 3 → 19 * a < 8 * (s - (4 * s - 3 / 5) / 11) →
    2 * windowMass P a s + windowMass P a (s - a) ≤ a →
    (4 * s - 3 / 5) / 11 - 5 * a / 8 < P (s - 2 * a) →
    (d = 3 ∧ ρ ≠ 0 ∧ 9 * a < 8 * (s - 3 * ((4 * s - 3 / 5) / 11)) ∨ d = 1 ∧ 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11) < 13 * a / 4) →
    a ≤ b → b ≤ s - 2 * a → P b = P (s - 2 * a) →
    (d : ℝ) * P (s - 2 * a) ≤ b - a → b - a ≤ (d : ℝ) * 2 * P (s - 2 * a) →
    (∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ,
      (k : ℝ) * a + 2 * (b - a) - 2 * d * P (s - 2 * a) < lo →
      hi < (k : ℝ) * a + (k - 2) * (b - a) + 2 * d * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) →
    P s ≤ (4 * s - 3 / 5) / 11

/-- The eightfold block covers scale one in every matching residue outside the unit wedge. -/
private theorem eightfold_bounds {s a p w : ℝ} {d j : ℕ}
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70)
    (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a) (_ha₂ : 19 * a ≤ 8 * (s - (4 * s - 3 / 5) / 11))
    (hp : (4 * s - 3 / 5) / 11 - 5 * a / 8 < p) (hw₁ : (d : ℝ) * j * p ≤ w)
    (hw₂ : w ≤ s - 3 * a) (hd : 1 ≤ d) (hj : 1 ≤ j) (hdj : d * j ≤ 3)
    (hgate : d = 1 → j = 1 → 13 * a / 4 ≤ 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11)) :
    8 * a + 2 * j * w - j * (j + 1) * d * p < 1 ∧
      1 < 8 * a + (8 - 2 * (j : ℝ)) * w + j * (j + 1) * d * p := by
  have hd₃ : d ≤ 3 := (Nat.le_mul_of_pos_right d (by omega : 0 < j)).trans hdj
  have hj₃ : j ≤ 3 := (Nat.le_mul_of_pos_left j (by omega : 0 < d)).trans hdj
  interval_cases d <;> interval_cases j <;> norm_num at * <;> constructor <;> linarith

/-- A short-donor block at order three excludes a receiver interval in the residue whose sum
with the block is zero. The chosen interval may be any part strictly inside the omitted-target
reflection of the donor block. -/
theorem stepThree_shadow {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a p w L R : ℝ} {ρ c : ZMod 3} {h k : ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hA₀ : 0 ≤ (h : ℝ) * a + 2 * w - 6 * p)
    (hclass : (k : ZMod 3) * c + (h : ZMod 3) * ρ = 0)
    (hL : 1 - (h : ℝ) * a - ((h : ℝ) - 2) * w - 6 * p < (k : ℝ) * L)
    (hR : (k : ℝ) * R < 1 - (h : ℝ) * a - 2 * w + 6 * p)
    (hfill : ∀ lo hi : ℝ, (h : ℝ) * a + 2 * w - 6 * p < lo →
      hi < (h : ℝ) * a + ((h : ℝ) - 2) * w + 6 * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = h * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 3) = c → L * n ≤ z → (z : ℝ) ≤ R * n → False := by
  have hfilled := hfill (1 - (k : ℝ) * R) (1 - (k : ℝ) * L) (by linarith) (by linarith)
  filter_upwards [hfilled, h420, hP.omits] with n hn hn₄₂₀ hnS z hz hzclass hzL hzR
  have hkn : k * z ≤ n := by
    have hkR : (k : ℝ) * R ≤ 1 := by linarith
    have hkz := mul_le_mul_of_nonneg_left hzR (Nat.cast_nonneg k)
    have hRn := mul_le_mul_of_nonneg_right hkR (Nat.cast_nonneg (α := ℝ) n)
    have : (k : ℝ) * z ≤ n := by nlinarith only [hkz, hRn]
    exact_mod_cast this
  have hzn : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hn₄₂₀)
  have hcomp : ((n - k * z : ℕ) : ZMod 3) = (h : ZMod 3) * ρ := by
    rw [Nat.cast_sub hkn, hzn, Nat.cast_mul, hzclass, zero_sub]
    linear_combination -hclass
  have hcompLo : (1 - (k : ℝ) * R) * n ≤ (n - k * z : ℕ) := by
    rw [Nat.cast_sub hkn, Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hzR (Nat.cast_nonneg k)]
  have hcompHi : ((n - k * z : ℕ) : ℝ) ≤ (1 - (k : ℝ) * L) * n := by
    rw [Nat.cast_sub hkn, Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hzL (Nat.cast_nonneg k)]
  have hzsum := (S n).add_mem ((S n).nsmul_mem hz k) (hn _ hcomp hcompLo hcompHi)
  change k * z + (n - k * z) ∈ S n at hzsum
  exact hnS (by rwa [Nat.add_sub_cancel' hkn] at hzsum)

/-- A closed rational piece covered by a donor shadow can be excluded after trimming its endpoints. -/
theorem stepThree_shadow_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a p w L R : ℝ} {ρ : ZMod 3} {c h k : ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 ≤ a) (hpw : 3 * p ≤ w) (hk : 0 < k)
    (hclass : 3 ∣ (k * c + h))
    (hL : 1 - (h : ℝ) * a - ((h : ℝ) - 2) * w - 6 * p ≤ (k : ℝ) * L)
    (hR : (k : ℝ) * R ≤ 1 - (h : ℝ) * a - 2 * w + 6 * p)
    (hfill : ∀ lo hi : ℝ, (h : ℝ) * a + 2 * w - 6 * p < lo →
      hi < (h : ℝ) * a + ((h : ℝ) - 2) * w + 6 * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = h * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 3) = (c : ZMod 3) * ρ →
      (L + δ) * n ≤ z → (z : ℝ) ≤ (R - δ) * n → False := by
  have hA : 0 ≤ (h : ℝ) * a + 2 * w - 6 * p :=
    by linarith only [hpw, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) ha]
  have hclass' : (k : ZMod 3) * ((c : ZMod 3) * ρ) + (h : ZMod 3) * ρ = 0 := by
    have hzero : ((k * c + h : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hclass
    rw [Nat.cast_add, Nat.cast_mul] at hzero
    rw [← mul_assoc, ← add_mul, hzero, zero_mul]
  have hkδ := mul_pos (Nat.cast_pos.mpr hk : (0 : ℝ) < k) hδ
  exact stepThree_shadow hP h420 hA hclass'
    (by nlinarith only [hL, hkδ]) (by nlinarith only [hR, hkδ]) hfill

/-- The eightfold donor check reduces the whole unsaturated gap to two explicit donor types. -/
theorem large_gaps_of_donors (hgap : LargeDonorGaps) : LargeGaps := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂ hapack hunsat hp
  have hp₀ : 0 < P (s - 2 * a) := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, hab, hbc, hPb, hw₁, hw₂, _, _, _, hfill⟩ :=
    T3.prefixLevBlock_mem hP (c := s - 2 * a) (by linarith) hp₀
  have hw₃ : b - a ≤ s - 3 * a := by linarith
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 4 ≤ d * j by omega)
    have hmul := mul_le_mul_of_nonneg_right h₄ hp₀.le
    linarith
  have hd₃ : d ≤ 3 := (Nat.le_mul_of_pos_right d (by omega : 0 < j)).trans hdj
  have hj₃ : j ≤ 3 := (Nat.le_mul_of_pos_left j (by omega : 0 < d)).trans hdj
  have hmiss (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = 8 * ρ)
      (hgate : d = 1 → j = 1 → 13 * a / 4 ≤ 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11)) : False := by
    obtain ⟨hl, hr⟩ := eightfold_bounds hs₁ hs₂ ha₁.le hapack.le hp hw₁ hw₃ hd hj hdj hgate
    have hfill₈ := hfill 8 (by omega) 1 1 (by norm_num; linarith only [hl])
      (by norm_num; linarith only [hr])
    obtain ⟨n, hn, hnres, hnS⟩ := (hfill₈.and (hres.and hP.omits)).exists
    exact hnS (hn n hnres (by simp) (by simp))
  have htype : j = 1 ∧
      (d = 3 ∧ ρ ≠ 0 ∧ 9 * a < 8 * (s - 3 * ((4 * s - 3 / 5) / 11)) ∨ d = 1 ∧ 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11) < 13 * a / 4) := by
    interval_cases d
    · by_cases hj₁ : j = 1
      · by_cases hgate : 13 * a / 4 ≤ 1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11)
        · exact (hmiss (Eventually.of_forall fun _ => Subsingleton.elim _ _) (fun _ _ => hgate)).elim
        · exact ⟨hj₁, Or.inr ⟨rfl, lt_of_not_ge hgate⟩⟩
      · exact (hmiss (Eventually.of_forall fun _ => Subsingleton.elim _ _) (fun _ h => (hj₁ h).elim)).elim
    · have hρ (r : ZMod 2) : (8 : ZMod 2) * r = 0 := by revert r; decide +kernel
      have hres : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 8 * ρ := hclass.mono fun n hn => by
        rw [hρ]
        exact (ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn.1)
      exact (hmiss hres (by omega)).elim
    · have hj₁ : j = 1 := by omega
      by_cases hρ : ρ = 0
      · have hres : ∀ᶠ n : ℕ in U, (n : ZMod 3) = 8 * ρ := hclass.mono fun n hn => by
          rw [hρ, mul_zero]
          exact (ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hn.1)
        exact (hmiss hres (by omega)).elim
      · have hs₃ : 9 * a < 8 * (s - 3 * ((4 * s - 3 / 5) / 11)) := by
          have hw : (3 : ℝ) * P (s - 2 * a) ≤ b - a := by simpa [hj₁] using hw₁
          linarith
        exact ⟨hj₁, Or.inl ⟨rfl, hρ, hs₃⟩⟩
  obtain ⟨rfl, htype⟩ := htype
  have hw₁' : (d : ℝ) * P (s - 2 * a) ≤ b - a := by simpa using hw₁
  have hw₂' : b - a ≤ (d : ℝ) * 2 * P (s - 2 * a) := by simpa [one_add_one_eq_two] using hw₂
  refine hgap U S P a s b d ρ hP hclass hs₁ hs₂ ha₁ ha₂ hapack hunsat hp htype hab hbc hPb hw₁' hw₂' ?_
  intro k hk lo hi hlo hhi
  exact hfill k (by simpa using hk) lo hi (by simpa [one_add_one_eq_two] using hlo) (by simpa [one_add_one_eq_two] using hhi)

end Erdos361.Row22
