module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # Anchor A5 at the terminal scales: the heavy donor types

On `17/133 ≤ a ≤ 19/140`, with `W = (1 - 7a)/3`, a donor mass `p = P(a + W)` above `W/4` has Lev
type `(d, j)` with `d j ≤ 3`. The sevenfold blocks exclude `(1,2)` and `(1,3)`. For `(3,1)` the
double holds an actual period of scale `(1 - 3a)/2`, and the pure triple at `(1 - a)/2` bounds
`P(37/84)`. For `(2,1)` the least member is odd, the even fourfold block vacates half the shell,
and the even double holds an actual period of scale `2a + 2ℓ` whose pure triple meets the odd
donor. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **A prefix in one class.** If the members of `S_n ∩ [1, c n]` share one class modulo `e`,
then `e P(c) ≤ (c - a)₊`. -/
theorem mul_profile_le_of_class (hP : StandingProfile U S P a) {e : ℕ} {κ : ZMod e} {c : ℝ}
    (hc : 0 ≤ c) (hcls : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊c * n⌋₊ → (z : ZMod e) = κ) :
    e * P c ≤ max 0 (c - a) := by
  classical
  have hl := hP.le_atTop
  have hfloor : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hc))
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hrhs := (tendsto_const_nhds (x := (0 : ℝ))).max ((hfloor.sub hP.scale).add he0)
  rw [add_zero] at hrhs
  refine le_of_tendsto_of_tendsto ((hP.tendsto c).const_mul (e : ℝ)) hrhs ?_
  filter_upwards [hcls, hl (eventually_gt_atTop 0)] with n hn hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have hcard := mul_card_le_of_modEq (F := prefixMembers (S n) ⌊c * n⌋₊)
    (A := (leastPositive (S n) : ℤ)) (B := ⌊c * n⌋₊) (e := e) (fun z hz => by
      obtain ⟨⟨hz1, hzc⟩, hzS⟩ := mem_prefixMembers.mp hz
      exact ⟨by exact_mod_cast Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from ⟨hz1, hzS⟩),
        by exact_mod_cast hzc⟩)
    (fun z hz z' hz' => by
      obtain ⟨⟨hz1, hzc⟩, hzS⟩ := mem_prefixMembers.mp hz
      obtain ⟨⟨hz1', hzc'⟩, hzS'⟩ := mem_prefixMembers.mp hz'
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((hn z hzS hz1 hzc).trans (hn z' hzS' hz1' hzc').symm))
  have hcardR := (Int.cast_le (R := ℝ)).mpr hcard
  push_cast at hcardR
  rw [card_prefixMembers] at hcardR
  change (e : ℝ) * ((semigroupPrefixCard (S n) ⌊c * n⌋₊ : ℝ) / n) ≤
    max 0 ((⌊c * n⌋₊ : ℝ) / n - (leastPositive (S n) : ℝ) / n + e / n)
  calc (e : ℝ) * ((semigroupPrefixCard (S n) ⌊c * n⌋₊ : ℝ) / n)
      = e * semigroupPrefixCard (S n) ⌊c * n⌋₊ / n := by ring
    _ ≤ max 0 ((⌊c * n⌋₊ : ℝ) - leastPositive (S n) + e) / n :=
      div_le_div_of_nonneg_right hcardR hn'.le
    _ = max 0 ((⌊c * n⌋₊ : ℝ) / n - (leastPositive (S n) : ℝ) / n + e / n) := by
      rw [← max_div_div_right hn'.le, zero_div]
      congr 1
      ring

/-- **The heavy donor.** If `W/8 ≤ r ≤ W/2` and `P s > s - 1/3`, a donor mass `p = P(a + W)`
above both the shell vacancy and `W/4` has Lev type `(1,1)`: its prefix has a top `y_n` of scale
`b` with `p ≤ b - a ≤ 2p` and `P(b) = p`, no modulus above `1` puts the prefix in one class, and
for `h ≥ 2` the `h`-fold sum fills every site between the scales `h a + 2(b - a) - 2p` and
`h a + (h - 2)(b - a) + 2p`. -/
theorem heavyDonor_of_shell (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {s : ℝ} (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 19 / 140)
    (hr₂ : s - (1 - a) / 2 ≤ (1 - 7 * a) / 6)
    (hr₈ : (1 - 7 * a) / 3 ≤ 8 * (s - (1 - a) / 2))
    (hL : s - (1 + 2 * a) / 3 - P s + P ((1 + 2 * a) / 3) < P (a + (1 - 7 * a) / 3))
    (hm : s - 1 / 3 < P s)
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3)) :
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
  have hsite := profile_sub_le hP.toIsProfile (show (1 - a) / 2 ≤ s by linarith)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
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
    -- The target is even, so an even least member puts the sevenfold block on it.
    have hρ : ρ = 1 := by
      refine ((show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) ρ).resolve_left fun h0 => ?_
      subst h0
      obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
      have hres : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (7 : ℕ) * (0 : ZMod 2) := by
        filter_upwards [hn2] with n hn
        rw [mul_zero]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hn
      rcases one_le_or_le_one_of_block hP hres hA hZ hfill with h | h <;> push_cast at h <;>
        linarith
    subst hρ
    have heven (k : ℕ) (hk : 2 ∣ k) : ((k : ℕ) : ZMod 2) * 1 = 0 := by
      rw [mul_one]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hk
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
    set ℓ := s - (1 + 2 * a) / 3 with hℓ
    -- The even double holds an actual period of scale `Y = 2a + 2ℓ`.
    obtain ⟨A₂, Z₂, hA₂, hZ₂, hfill₂⟩ := hblock 2 (by norm_num)
    set Y := 2 * a + 2 * ℓ with hY
    have hyY : Tendsto (fun n : ℕ => ((2 * ⌊(a + ℓ) * n⌋₊ : ℕ) : ℝ) / n) U (𝓝 Y) := by
      have h := (tendsto_div_of_abs_sub_le hl (Eventually.of_forall
        (abs_floor_sub_le (show (0 : ℝ) ≤ a + ℓ by linarith)))).const_mul (2 : ℝ)
      rw [show 2 * (a + ℓ) = Y by rw [hY]; ring] at h
      exact h.congr fun n => by push_cast; ring
    have hyS' := mem_of_block hl hA₂ hZ₂ hyY (by push_cast; linarith) (by push_cast; linarith)
      hfill₂ (Eventually.of_forall fun n => by
        rw [heven 2 (by norm_num)]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right 2 _))
    have htri := pureTriple U S P a _ Y ((1 + Y) / 3) hP h420 ⟨hyS', hyY, by linarith⟩
      (by linarith) (by linarith) (by linarith)
    rw [windowMass] at htri
    have hvac' := hvac ((1 + Y) / 3) (by linarith) (by linarith)
    -- The prefix below `(1 + Y)/3 - Y` is odd.
    have hodd := mul_profile_le_of_class hP (e := 2) (κ := 1) (c := (1 + Y) / 3 - Y)
      (by linarith) (by
        filter_upwards [hcls] with n hn z hz hz0 hzc
        exact hn.2 z hz hz0 (hzc.trans (Nat.floor_le_floor
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))))
    have hmax : max 0 ((1 + Y) / 3 - Y - a) ≤ ℓ / 3 := max_le (by linarith) (by linarith)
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
    linarith

/-- The heavy-donor reduction at the cutoff of anchor A5. -/
theorem heavyDonor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a ≤ 19 / 140) (hm : 3 / 28 < P (37 / 84))
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3)) :
    ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ a + (1 - 7 * a) / 3 ∧ P b = P (a + (1 - 7 * a) / 3) ∧
      P (a + (1 - 7 * a) / 3) ≤ b - a ∧ b - a ≤ 2 * P (a + (1 - 7 * a) / 3) ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ (∀ᶠ n in U, y n ∈ S n) ∧
      (∀ᶠ n in U, ∀ e : ℕ, (∀ z ∈ S n, 0 < z → z ≤ ⌊(a + (1 - 7 * a) / 3) * n⌋₊ →
        (z : ZMod e) = leastPositive (S n)) → e = 1) ∧
      ∀ h : ℕ, 2 ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * (b - a) - 2 * P (a + (1 - 7 * a) / 3))) ∧
        Tendsto (fun n => Z n / n) U
          (𝓝 (h * a + (h - 2) * (b - a) + 2 * P (a + (1 - 7 * a) / 3))) ∧
        ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n :=
  heavyDonor_of_shell hP h420 (s := 37 / 84) (by linarith) ha₂ (by linarith) (by linarith)
    (shell_lt hP h420 (by linarith) (by linarith) hm) (by linarith) hp

end Erdos361.A5
