module

public import Erdos361.UpperBound.Rows.Row26.Gate
import Erdos361.Certificates.Row26Left.GrowthThirteen
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Erdos361.UpperBound.Rows.Row26.G27Growth
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row 26: doubled growth left of `7/23`

A bounded doubled quotient gives the affine width bound. It closes
from order 23 and at every remaining rank except `(8, 2)`, `(9, 2)` and `(13, 2)`. The first
two cannot omit the target from the seventh power. The last uses the same exact support
comparison as the G27 shell, with two cutoff slabs on the left of `7/23`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared Certificates Certificates.Row26Left

private def growthCoeff (e j : ℕ) : ℚ :=
  1 / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℚ) / e) - 1 / e)) - 4 * ((j : ℚ) / e)

private theorem left_growth_corners :
    ∀ e j : Fin 23, ¬ e.val ∣ 4620 → 1 ≤ j.val → j.val ≤ e.val →
      ¬ ((e.val = 8 ∨ e.val = 9 ∨ e.val = 13) ∧ j.val = 2) →
      let x := (j.val : ℚ) / e.val - 4 / 13
      let y := growthCoeff e.val j.val
      x * (133 / 440) + y * (91 / 1650) ≤ -1 / 26 ∧
      x * (133 / 440) + y * (623 / 10000) ≤ -1 / 26 ∧
      x * (7 / 23) + y * (91 / 1650) ≤ -1 / 26 ∧
      x * (7 / 23) + y * (623 / 10000) ≤ -1 / 26 := by
  decide +kernel

private theorem fixed_growth_le {s a : ℝ} {e j : ℕ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 91 / 1650 ≤ a) (ha₁ : a ≤ 623 / 10000) (hD : ¬ e ∣ 4620)
    (hj₀ : 1 ≤ j) (hj₁ : j ≤ e) (hex : ¬ ((e = 8 ∨ e = 9 ∨ e = 13) ∧ j = 2)) :
    a / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℝ) / e) - 1 / e)) * a +
      ((j : ℝ) / e) * (s - 4 * a) ≤ bound s := by
  set ρ : ℝ := j / (e : ℝ)
  set η : ℝ := 1 / (e : ℝ)
  have hW : 0 ≤ s - 4 * a := by linarith
  rcases le_or_gt 23 e with he₂₃ | he₂₃
  · have hη : η ≤ 1 / 23 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he₂₃)
    set θ : ℝ := 1 / 8 + η / 2 with hθ
    have hlarge : 3 * a / 4 + θ * (s - 4 * a) ≤ bound s := by
      have hmul := mul_le_mul_of_nonneg_right (show θ ≤ 27 / 184 by rw [hθ]; linarith) hW
      unfold bound
      linarith
    rcases le_total ρ θ with h | h
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_left (1 / 4 : ℝ) (1 / 2 - (2 * ρ - η))) (by linarith : 0 ≤ a)
      have hmul := mul_le_mul_of_nonneg_right h hW
      linarith
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 4 : ℝ) (1 / 2 - (2 * ρ - η))) (by linarith : 0 ≤ a)
      have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * a - (s - 4 * a) by linarith)
      have hθ' : 2 * θ * a = a / 4 + η * a := by rw [hθ]; ring
      linarith
  · obtain ⟨h00, h01, h10, h11⟩ := left_growth_corners ⟨e, he₂₃⟩ ⟨j, hj₁.trans_lt he₂₃⟩
      hD hj₀ hj₁ hex
    let α := ρ - 4 / 13
    let β := 1 / 2 + min (1 / 4) (1 / 2 - (2 * ρ - η)) - 4 * ρ
    have cast_corner {v b : ℚ}
        (h : ((j : ℚ) / e - 4 / 13) * v + growthCoeff e j * b ≤ -1 / 26) :
        α * (v : ℝ) + β * (b : ℝ) ≤ -1 / 26 := by
      have hR : ((((j : ℚ) / e - 4 / 13) * v + growthCoeff e j * b : ℚ) : ℝ) ≤
          ((-1 / 26 : ℚ) : ℝ) := by exact_mod_cast h
      simpa [α, β, ρ, η, growthCoeff, Rat.cast_min] using hR
    have h := Row19.le_of_corners (α := α) (β := β) (γ := -1 / 26) hs₀ hs₁ ha₀ ha₁
      (by simpa using cast_corner h00) (by simpa using cast_corner h01)
      (by simpa using cast_corner h10) (by simpa using cast_corner h11)
    dsimp [α, β] at h
    unfold bound
    linarith

private theorem growth_pair_small_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} {e : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (he : e = 8 ∨ e = 9) (hB₀ : 0 ∈ B) (hcard : B.card = 2) (ha : 0 ≤ a) (hq : a ≤ s - 3 * a)
    (hq₇ : 7 * (s - 3 * a) < 1)
    (htail : ∀ H, 2 * (s - 3 * a) - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hrep : ∀ᶠ n in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ (s - 3 * a) * n ∧ (z : ZMod e) = r) :
    False := by
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  have ht := Row3.nsmul_tail ha (by linarith) htail hrep 5 1 (by norm_num; linarith)
  have hmiss : b ∉ 7 • B := by
    intro hm
    obtain ⟨n, hn, hbn, hnS⟩ := (ht.and (hb.and hP.omits)).exists
    exact hnS (hn n (by rw [hbn]; exact hm) (by simp))
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (by simpa only [nsmul_zero] using (Finset.nsmul_mem_nsmul (n := 7) hB₀))
  have hd : Nat.gcd 60060 e ∣ b.val := by
    obtain ⟨n, hbn, hn⟩ := (hb.and hclass).exists
    rw [← hbn, ZMod.val_natCast]
    have hclass' : Nat.gcd 60060 e ∣ 4620 := by rcases he with rfl | rfl <;> decide
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr (hclass'.trans hn)
  exact hmiss (Row3.pair_hits hB₀ hcard hb₀ hd (by rcases he with rfl | rfl <;> simp))

private theorem growth_thirteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    {B : Finset (ZMod 13)} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (ha₀ : 597 / 10000 ≤ a) (ha₁ : a ≤ 623 / 10000)
    (hcard : B.card = 2) (hB₀ : 0 ∈ B)
    (htail : ∀ H, 2 * (s - 3 * a) - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 13) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hrep : ∀ᶠ n in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ (s - 3 * a) * n ∧ (z : ZMod 13) = r) :
    P s ≤ bound s := by
  rcases le_total s (6139 / 20240) with hs | hs
  · refine G27.growth13_of_slab (G := growthFirst) hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ growthFirst_ok rfl htail hrep
    all_goals norm_num [growthFirst, NQ.val_ofFrac, bound]
    all_goals linarith
  · refine G27.growth13_of_slab (G := growthSecond) hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ growthSecond_ok rfl htail hrep
    all_goals norm_num [growthSecond, NQ.val_ofFrac, bound]
    all_goals linarith

/-- The remaining growth input is the short physical donor in the diverging-order branch. -/
def LeftGrowthDonor (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → 91 / 1650 ≤ a → a ≤ 623 / 10000 →
    5 * a < s → bound s < P s → WindowPairCapUpTo P a s →
    2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)) →
    bound s < 7 * a / 8 + P (s - 4 * a) → P s ≤ bound s

/-- The left growth strip reduces to the short donor in the diverging-order case. -/
theorem growth_of_donor {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hdonor : LeftGrowthDonor s) : ScaledPrefixBound 4620 s (bound s) (91 / 1650) (623 / 10000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ h => h.1
  have ha : 0 < a := by linarith
  have hpair := movingDoubled hP hD (by linarith) hs₀ hs₁ hex
  have h02 := hpair s (s - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hpair (s - a) (s - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h1w := hpair (s - a) (2 * (s - 3 * a)) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hsum : P s ≤ a / 2 + windowMass P a (s - a) + P (s - 3 * a) := by
    simp only [windowMass] at h02 ⊢
    rw [show s - 2 * a - a = s - 3 * a by ring] at h02
    rw [show s - a - a = s - 2 * a by ring]
    linarith
  refine hex.not_ge ?_
  rcases Row3.doubled_dichotomy (q := s - 3 * a) hP ha hD (by linarith) (by linarith) with
    hgrow | ⟨e, B, he, heD, hB₀, hw, hprefix, -, htail, -, hrep⟩
  · have hscore : P s ≤ 7 * a / 8 + P (s - 4 * a) := by
      rw [windowMass, show s - 3 * a - a = s - 4 * a by ring] at hgrow
      linarith
    rcases le_or_gt s (5 * a) with hsmall | hlarge
    · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 4 * a) (by linarith)]
        at hscore
      unfold bound
      linarith
    · exact hdonor U S P a hP hD ha₀ ha₁ hlarge hex hpair hgrow (hex.trans_le hscore)
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have : NeZero e := ⟨he.ne'⟩
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hj' : B.card ≤ e := by simpa using Finset.card_le_univ B
  have hp := hprefix (s - 3 * a) (by linarith) le_rfl
  set ρ : ℝ := (B.card : ℝ) / e with hρ
  set η : ℝ := (1 : ℝ) / e with hη
  have hp' : P (s - 3 * a) ≤ ρ * (s - 4 * a) := by
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hepos]
    linarith
  have hw' : (2 * ρ - η) * a ≤ windowMass P a (2 * (s - 3 * a)) := by
    have hjcast : ((2 * B.card - 1 : ℕ) : ℝ) = 2 * B.card - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have heq : (2 * ρ - η) * a = (2 * B.card - 1) * a / e := by
      rw [hρ, hη]
      field_simp
    rw [hjcast, mul_comm (e : ℝ)] at hw
    rw [heq, div_le_iff₀ hepos]
    exact hw
  by_cases hexc : (e = 8 ∨ e = 9 ∨ e = 13) ∧ B.card = 2
  · obtain ⟨hexc, hB⟩ := hexc
    rcases hexc with h8 | h9 | h13
    · exact (growth_pair_small_false hP hD (Or.inl h8) hB₀ hB ha.le (by linarith)
        (by linarith) htail hrep).elim
    · exact (growth_pair_small_false hP hD (Or.inr h9) hB₀ hB ha.le (by linarith)
        (by linarith) htail hrep).elim
    · subst e
      rcases le_total a (597 / 10000) with ha' | ha'
      · rw [hρ, hB] at hp'
        norm_num at hp'
        unfold bound
        linarith
      · exact growth_thirteen hP hD hs₀ hs₁ ha' ha₁ hB hB₀ htail hrep
  have hz : windowMass P a (s - a) ≤ min (1 / 4) (1 / 2 - (2 * ρ - η)) * a := by
    rw [min_mul_of_nonneg _ _ ha.le]
    exact le_min (by linarith) (by linarith)
  exact (show P s ≤ _ by linarith).trans (fixed_growth_le hs₀ hs₁ ha₀ ha₁ heD hj hj' hexc)

end Erdos361.Row26
