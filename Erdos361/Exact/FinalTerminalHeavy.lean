module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.Types
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-!
# Heavy donors at the terminal cutoff

Even at equality the step-two double contains the period at coordinate
six fifths. At step three a full upper shell conflicts with the lower
part of the triple block.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A heavy donor or a full lower quarter has a prefix of the same mass
with step and parameter one. -/
theorem final_terminal_heavy (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {s : ℝ} (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 1 / 7)
    (hr₂ : s - (1 - a) / 2 ≤ (1 - 7 * a) / 6)
    (hr₈ : (1 - 7 * a) / 3 ≤ 8 * (s - (1 - a) / 2))
    (hm : s - 1 / 3 ≤ P s)
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3) ∨
      P (a + (1 - 7 * a) / 12) = (1 - 7 * a) / 12 ∧
      P (a + (1 - 7 * a) / 3) = (1 - 7 * a) / 12) :
    ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ a + (1 - 7 * a) / 3 ∧ P b = P (a + (1 - 7 * a) / 3) ∧
      P (a + (1 - 7 * a) / 3) ≤ b - a ∧ b - a ≤ 2 * P (a + (1 - 7 * a) / 3) ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ (∀ᶠ n in U, y n ∈ S n) ∧
      (∀ᶠ n in U, ∀ e : ℕ, (∀ z ∈ S n, 0 < z → z ≤ ⌊(a + (1 - 7 * a) / 3) * n⌋₊ →
        (z : ZMod e) = leastPositive (S n)) → e = 1) ∧
      ∀ h : ℕ, 2 ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * (b - a) - 2 * P (a + (1 - 7 * a) / 3))) ∧
        Tendsto (fun n => Z n / n) U
          (𝓝 (h * a + (h - 2) * (b - a) + 2 * P (a + (1 - 7 * a) / 3))) ∧
        ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  classical
  have hl := hP.le_atTop
  have hn2 : ∀ᶠ n in U, 2 ∣ n := h420.mono fun n h => (by norm_num : 2 ∣ 420).trans h
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  rcases hp with hp | ⟨hfull, heq⟩
  case inr =>
    obtain ⟨y, b, d, j, ρ, -, hbt, hPb, hd, hj, hlo, hhi, hbLim, hyS, -, hgcd, hblock⟩ :=
      prefixLevBlock hP (t := a + (1 - 7 * a) / 12) (by linarith) (by linarith)
    have hdj : d * j < 2 := by
      by_contra! h
      have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h'
        (show 0 ≤ P (a + (1 - 7 * a) / 12) by linarith)]
    obtain rfl : d = 1 := by have := Nat.le_mul_of_pos_right d hj; omega
    obtain rfl : j = 1 := by have := Nat.le_mul_of_pos_left j hd; omega
    push_cast at hlo hhi
    refine ⟨y, b, by linarith, by linarith, by linarith, by linarith, hbLim, hyS,
      ?_, fun h hh => ?_⟩
    · filter_upwards [hgcd] with n hn e he
      exact Nat.dvd_one.mp (hn e fun z hz hz0 hzc => he z hz hz0
        (hzc.trans (Nat.floor_le_floor
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))))
    · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h (by omega)
      rw [hfull] at hA hZ
      refine ⟨A, Z, ?_, ?_, ?_⟩
      · convert hA using 2
        push_cast
        linarith
      · convert hZ using 2
        push_cast
        linarith
      · filter_upwards [hfill] with n hn z hAz hzZ
        exact hn z (Subsingleton.elim _ _) hAz hzZ
  obtain ⟨y, b, d, j, ρ, -, hbt, hPb, hd, hj, hlo, hhi, hbLim, hyS, hcls, hgcd, hblock⟩ :=
    prefixLevBlock hP (t := a + W) (by linarith) (by linarith)
  have hdj : d * j < 4 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ p by linarith)]
  have hd3 : d ≤ 3 := by have := Nat.le_mul_of_pos_right d hj; omega
  obtain rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · -- Unit step: the sevenfold blocks of parameters two and three straddle the target.
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = (7 : ℕ) * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · push_cast at hlo hhi
      refine ⟨y, b, hbt, hPb, by linarith, by linarith, hbLim, hyS, ?_, fun h hh => ?_⟩
      · filter_upwards [hgcd] with n hn e he
        exact Nat.dvd_one.mp (hn e he)
      · obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h (by omega)
        refine ⟨A, Z, ?_, ?_, ?_⟩
        · convert hA using 2
          push_cast
          ring
        · convert hZ using 2
          push_cast
          ring
        · filter_upwards [hfill] with n hn z hAz hzZ
          exact hn z (Subsingleton.elim _ _) hAz hzZ
    all_goals
      exfalso
      obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
      push_cast at hlo hhi
      rcases one_le_or_le_one_of_block hP hres hA hZ hfill with h | h <;> push_cast at h <;>
        linarith
  · -- Step two.
    exfalso
    obtain rfl : j = 1 := by omega
    push_cast at hlo hhi
    have heven (k : ℕ) (hk : 2 ∣ k) : ((k : ℕ) : ZMod 2) * ρ = 0 := by
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hk, zero_mul]
    -- The even fourfold block vacates the even sites of the shell.
    obtain ⟨A₄, Z₄, hA₄, hZ₄, hfill₄⟩ := hblock 4 (by norm_num)
    have hfill₄' : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = 0 → A₄ n ≤ z → (z : ℝ) ≤ Z₄ n →
        z ∈ S n := by
      filter_upwards [hfill₄] with n hn z hz
      exact hn z (hz.trans (heven 4 (by norm_num)).symm)
    have hvac (u : ℝ) (htu : (1 + 2 * a) / 3 ≤ u) (hus : u ≤ s) :
        2 * (P s - P u) ≤ s - u :=
      halfVacant hP hn2 hA₄ hZ₄ hfill₄' (by linarith) hus (by linarith) (by push_cast; linarith)
        (by push_cast; linarith)
    have hhalf := hvac _ le_rfl (by linarith)
    have hentry := entry hP h420 ha₁ (by linarith)
    rw [show (1 - 4 * a) / 3 = a + W by rw [hW]; ring] at hentry
    -- The even double holds an actual period of scale `Y = 2a + 6W/5`.
    obtain ⟨A₂, Z₂, hA₂, hZ₂, hfill₂⟩ := hblock 2 (by norm_num)
    set Y := 2 * a + 6 * W / 5 with hY
    have hyY : Tendsto (fun n : ℕ => ((2 * ⌊(a + 3 * W / 5) * n⌋₊ : ℕ) : ℝ) / n) U (𝓝 Y) := by
      have h := (tendsto_div_of_abs_sub_le hl (Eventually.of_forall
        (abs_floor_sub_le (show (0 : ℝ) ≤ a + 3 * W / 5 by linarith)))).const_mul (2 : ℝ)
      rw [show 2 * (a + 3 * W / 5) = Y by rw [hY]; ring] at h
      exact h.congr fun n => by push_cast; ring
    have hyS' := mem_of_block hl hA₂ hZ₂ hyY (by push_cast; linarith) (by push_cast; linarith)
      hfill₂ (Eventually.of_forall fun n => by
        rw [heven 2 (by norm_num)]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right 2 _))
    have htri := pureTriple U S P a _ Y ((1 + Y) / 3) hP h420 ⟨hyS', hyY, by linarith⟩
      (by linarith) (by linarith) (by linarith)
    rw [windowMass] at htri
    have hvac' := hvac ((1 + Y) / 3) (by linarith) (by linarith)
    -- The donor prefix occupies one parity.
    have hodd := mul_profile_le_of_class hP (e := 2) (κ := ρ) (c := (1 + Y) / 3 - Y)
      (by linarith) (by
        filter_upwards [hcls] with n hn z hz hz0 hzc
        exact hn.2 z hz hz0 (hzc.trans (Nat.floor_le_floor
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))))
    have hmax : max 0 ((1 + Y) / 3 - Y - a) ≤ W / 5 := max_le (by linarith) (by linarith)
    push_cast at hodd
    linarith
  · -- Step three.
    exfalso
    obtain rfl : j = 1 := by omega
    push_cast at hlo hhi
    obtain ⟨A₂, Z₂, hA₂, hZ₂, hfill₂⟩ := hblock 2 (by norm_num)
    set Y := 2 * a + 3 * (W / 2) with hY
    have hyY : Tendsto (fun n => ((2 * leastPositive (S n) + 3 * ⌊W / 2 * n⌋₊ : ℕ) : ℝ) / n) U
        (𝓝 Y) := by
      have h := (hP.scale.const_mul (2 : ℝ)).add ((tendsto_div_of_abs_sub_le hl
        (Eventually.of_forall (abs_floor_sub_le (show (0 : ℝ) ≤ W / 2 by linarith)))).const_mul
          (3 : ℝ))
      exact h.congr fun n => by push_cast; ring
    have hyS' := mem_of_block hl hA₂ hZ₂ hyY (by push_cast; linarith) (by push_cast; linarith)
      hfill₂ (by
        filter_upwards [hcls] with n hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hn.1,
          show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul, add_zero])
    have htri := pureTriple U S P a _ Y ((1 - a) / 2) hP h420 ⟨hyS', hyY, by linarith⟩
      (by linarith) (by linarith) (by linarith)
    rw [windowMass, show (1 - a) / 2 - Y = a by rw [hY, hW]; ring, hzero] at htri
    -- The upper half is full, forcing the reflected lower part to be empty.
    have hr := reflectedShell_minimum hP (by linarith) 1
      (t := (1 - a) / 2 - W / 8) (s := (1 - a) / 2 + W / 8) (by linarith) (by linarith)
    push_cast at hr
    rw [max_eq_left (by linarith)] at hr
    have hs := profile_sub_le hP.toIsProfile (show (1 - a) / 2 + W / 8 ≤ s by linarith)
    obtain ⟨A₃, Z₃, hA₃, hZ₃, hfill₃⟩ := hblock 3 (by norm_num)
    have hf := profile_add_le_of_fill hP.toIsProfile (by norm_num)
      (s := (1 - a) / 2 - W / 8) (t := (1 - a) / 2) (by linarith) (by linarith)
      hA₃ hZ₃ (by push_cast; linarith) (by push_cast; linarith) hfill₃
    push_cast at hf
    linarith

end Erdos361.Reciprocal
