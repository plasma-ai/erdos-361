module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A5: the short donor on `17/100 ≤ a ≤ 19/105`

The short donor `D_n = S_n ∩ [1, (s - a) n]` has mass `p > p₀ = 2B - a - ξ(s, a)` by the two
windows, and span `w ≤ s - 2a ≤ 3 p₀`, so its Lev type `(d, j)` is `(1,1)`, `(2,1)` or `(1,2)`.
The fivefold block of `(1,1)` straddles the target. The double of `(2,1)` fills the even sites
of `(s, t]`, against the two windows at `t = (1 + 2a)/3`. For `(1,2)` the fivefold block forces
`L₅ ≥ 1`, which fails up to `11/63` and beyond gives the donor top `b > 4/7 - 7a/4`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The prefix and its Lev blocks.** At a cutoff `t ≥ 0` with positive mass, the prefix
`S_n ∩ [1, t n]` has a top `y_n ∈ S_n` of limiting scale `b ∈ [a, t]` with `P(b) = P(t)`, a
difference step `d` and a Lev parameter `j` with `d j P(t) ≤ b - a ≤ d (j + 1) P(t)`. Every
member of the prefix is in the class `ρ` of `x_n` modulo `d`, and every modulus that puts the
prefix in the class of `x_n` divides `d`. For each arity `h ≥ 2j` the `h`-fold sum fills the
class `h ρ` modulo `d` between `A_h n + o(n)` and `Z_h n - o(n)`. -/
theorem prefixLevBlock (hP : StandingProfile U S P a) {t : ℝ} (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ (y : ℕ → ℕ) (b : ℝ) (d j : ℕ) (ρ : ZMod d), a ≤ b ∧ b ≤ t ∧ P b = P t ∧ 1 ≤ d ∧ 1 ≤ j ∧
      d * j * P t ≤ b - a ∧ b - a ≤ d * (j + 1) * P t ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ (∀ᶠ n in U, y n ∈ S n) ∧
      (∀ᶠ n in U, (leastPositive (S n) : ZMod d) = ρ ∧
        ∀ z ∈ S n, 0 < z → z ≤ ⌊t * n⌋₊ → (z : ZMod d) = ρ) ∧
      (∀ᶠ n in U, ∀ e : ℕ,
        (∀ z ∈ S n, 0 < z → z ≤ ⌊t * n⌋₊ → (z : ZMod e) = leastPositive (S n)) → e ∣ d) ∧
      ∀ h : ℕ, 2 * j ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * j * (b - a) - j * (j + 1) * d * P t)) ∧
        Tendsto (fun n => Z n / n) U
          (𝓝 (h * a + (h - 2 * j) * (b - a) + j * (j + 1) * d * P t)) ∧
        ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  classical
  obtain ⟨y, b, hab, hbt, hPb, hbLim, hwLim, hext⟩ := exists_prefixTop hP ht hp
  set X : ℕ → Finset ℕ := fun n => prefixMembers (S n) ⌊t * n⌋₊ with hXdef
  set lo : ℕ → ℕ := fun n => leastPositive (S n)
  obtain ⟨d, j, ρ, hd, hj, -, -, hType, hlo, hhi, hfill, hlim⟩ :=
    levLimitingBlock U X lo y (P t) a (b - a) hP.le_atTop hext (hP.tendsto t) hp hP.scale hwLim
  refine ⟨y, b, d, j, ρ, hab, hbt, hPb, hd, hj, hlo, hhi, hbLim,
    hext.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2, ?_, ?_, fun h hh => ?_⟩
  · -- The differences from `x_n` are multiples of the difference step.
    filter_upwards [hext, hType] with n hn hT
    refine ⟨hT.2.2, fun z hz hz0 hzT => ?_⟩
    have hzX : z ∈ X n := mem_prefixMembers.mpr ⟨⟨hz0, hzT⟩, hz⟩
    have hdvd : d ∣ z - lo n :=
      hT.1 ▸ (Finset.gcd_dvd (f := fun w => w - lo n) hzX : differenceStep (X n) (lo n) ∣ z - lo n)
    have hle : lo n ≤ z := (Finset.mem_Icc.mp (hn.2.2 hzX)).1
    rw [← hT.2.2, ← Nat.sub_add_cancel hle, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_add]
  · -- A modulus dividing every difference divides their greatest common divisor.
    filter_upwards [hext, hType] with n hn hT e he
    rw [← hT.1]
    refine Finset.dvd_gcd fun z hz => ?_
    obtain ⟨⟨hz1, hzT⟩, hzS⟩ := mem_prefixMembers.mp hz
    have hle : lo n ≤ z := (Finset.mem_Icc.mp (hn.2.2 hz)).1
    exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (he z hzS hz1 hzT)).symm
  set γ : ℕ → ℕ := fun n => levEndpoint ((y n - lo n) / d) (X n).card
  refine ⟨fun n => ((h * lo n + d * γ n : ℕ) : ℝ),
    fun n => ((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ), (hlim h).1, ?_, ?_⟩
  · exact (hlim h).2.congr fun n => (sub_div _ _ _).symm
  · filter_upwards [hfill h hh] with n hn z hz hA hZ
    have hA' : h * lo n + d * γ n ≤ z := by exact_mod_cast hA
    have hZ' : z + d * γ n ≤ h * y n := by
      have : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by push_cast at hZ ⊢; linarith
      exact_mod_cast this
    exact mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2) (hn z hz hA' hZ')

/-- An interval `(u, v]` holds at least `(v - u)/d - 1` integers of each class modulo `d`. -/
theorem le_card_class {d : ℕ} (hd : 0 < d) (c : ZMod d) (u v : ℕ) :
    ((v : ℝ) - u) / d - 1 ≤ ((Finset.Ioc u v).filter (fun z : ℕ => (z : ZMod d) = c)).card := by
  have : NeZero d := ⟨hd.ne'⟩
  have hfilter : (Finset.Ioc u v).filter (fun z : ℕ => (z : ZMod d) = c) =
      (Finset.Ioc u v).filter (fun z => z ≡ c.val [MOD d]) := by
    refine Finset.filter_congr fun z _ => ?_
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [hfilter]
  have hcount := Nat.Ioc_filter_modEq_card u v hd c.val
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hq : ((v : ℚ) - u) / d - 1 ≤
      (((Finset.Ioc u v).filter (fun z => z ≡ c.val [MOD d])).card : ℤ) := by
    rw [hcount]
    have h₁ := Int.lt_floor_add_one (((v : ℚ) - c.val) / d)
    have h₂ := Int.floor_le (((u : ℚ) - c.val) / d)
    have heq : ((v : ℚ) - u) / d = ((v : ℚ) - c.val) / d - ((u : ℚ) - c.val) / d := by ring
    push_cast
    exact (show ((v : ℚ) - u) / d - 1 ≤ ⌊((v : ℚ) - c.val) / d⌋ - ⌊((u : ℚ) - c.val) / d⌋ by
      linarith).trans (le_max_left _ _)
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hr
  exact hr

/-- **A filled class.** If eventually every integer of one class modulo `d` between `A n` and
`Z n` is a member, with `A n / n → α < s ≤ t < ζ ← Z n / n`, then `P(s) + (t - s)/d ≤ P(t)`. -/
theorem profile_add_le_of_fill (hP : IsProfile U S P) {d : ℕ} (hd : 0 < d) {c : ZMod d}
    {A Z : ℕ → ℝ} {α ζ s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hαs : α < s) (htζ : t < ζ)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    P s + (t - s) / d ≤ P t := by
  classical
  have hl := hP.le_atTop
  have hfloor (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) U (𝓝 r) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hr))
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl
  have hgap : Tendsto (fun n : ℕ => (((⌊t * n⌋₊ : ℝ) - ⌊s * n⌋₊) / d - 1) / n) U
      (𝓝 ((t - s) / d - 0)) :=
    ((((hfloor t (hs.trans hst)).sub (hfloor s hs)).div_const d).sub hzero).congr fun n => by
      ring
  have hlow : Tendsto (fun n : ℕ => ((semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) +
      (((⌊t * n⌋₊ : ℝ) - ⌊s * n⌋₊) / d - 1)) / n) U (𝓝 (P s + ((t - s) / d - 0))) :=
    ((hP.tendsto s).add hgap).congr fun n => by rw [prefixDensity, add_div]
  rw [sub_zero] at hlow
  refine le_of_tendsto_of_tendsto hlow (hP.tendsto t) ?_
  filter_upwards [hfill, hA.eventually (gt_mem_nhds hαs), hZ.eventually (lt_mem_nhds htζ),
    hl (eventually_gt_atTop 0)] with n hf hAn hZn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hAn
  rw [lt_div_iff₀ hn'] at hZn
  have hst' : ⌊s * n⌋₊ ≤ ⌊t * n⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hsplit := semigroupPrefixCard_eq_add (S n) hst'
  have hsub : (Finset.Ioc ⌊s * n⌋₊ ⌊t * n⌋₊).filter (fun z : ℕ => (z : ZMod d) = c) ⊆
      (Finset.Ioc ⌊s * n⌋₊ ⌊t * n⌋₊).filter (· ∈ S n) := by
    intro z hz
    obtain ⟨hzI, hzc⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hzI
    refine Finset.mem_filter.mpr ⟨hzI, hf z hzc ?_ ?_⟩
    · have h₁ := Nat.lt_floor_add_one (s * n)
      have h₂ : (⌊s * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hz₁
      linarith
    · have h₁ := Nat.floor_le (mul_nonneg (hs.trans hst) hn'.le)
      have h₂ : (z : ℝ) ≤ ⌊t * n⌋₊ := by exact_mod_cast hz₂
      linarith
  have hcount := le_card_class hd c ⌊s * n⌋₊ ⌊t * n⌋₊
  have hcard : (((Finset.Ioc ⌊s * n⌋₊ ⌊t * n⌋₊).filter (fun z : ℕ => (z : ZMod d) = c)).card :
      ℝ) ≤ ((Finset.Ioc ⌊s * n⌋₊ ⌊t * n⌋₊).filter (· ∈ S n)).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hsplit' : (semigroupPrefixCard (S n) ⌊t * n⌋₊ : ℝ) = semigroupPrefixCard (S n) ⌊s * n⌋₊ +
      ((Finset.Ioc ⌊s * n⌋₊ ⌊t * n⌋₊).filter (· ∈ S n)).card := by exact_mod_cast hsplit
  rw [prefixDensity]
  exact div_le_div_of_nonneg_right (by linarith) hn'.le

/-- **The short donor.** On multiples of 420 with `17/100 ≤ a ≤ 19/105` and `P(37/84) > 3/28`,
the scale exceeds `11/63`, and the top of the short donor is a member sequence of scale `b` with
`4/7 - 7a/4 < b ≤ 37/84 - a`. -/
theorem shortDonor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 100 ≤ a) (ha₂ : a ≤ 19 / 105) (hm : 3 / 28 < P (37 / 84)) :
    11 / 63 < a ∧ ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ 37 / 84 - a ∧ 4 / 7 - 7 * a / 4 < b ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ ∀ᶠ n in U, y n ∈ S n := by
  classical
  have hwin := (twoWindows hP h420 (by linarith) (σ := 37 / 84) (by linarith) (by linarith)
    (by linarith) (by linarith)).2
  -- `ξ(s, a)` on the two sides of its kink at `a = (5s - 1)/7`.
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = max 0 (5 * (37 / 84 : ℝ) - 1 - 7 * a) / 16 := ⟨_, rfl⟩
  rw [← hξdef] at hwin
  have hξ : ξ = 0 ∨ ξ = (5 * (37 / 84 : ℝ) - 1 - 7 * a) / 16 := by
    rcases le_total 0 (5 * (37 / 84 : ℝ) - 1 - 7 * a) with h | h
    · exact Or.inr (by rw [hξdef, max_eq_right h])
    · exact Or.inl (by rw [hξdef, max_eq_left h, zero_div])
  have hξ0 : 0 ≤ ξ := by
    rw [hξdef]
    positivity
  set p := P (37 / 84 - a) with hpdef
  have hp0 : 0 < p := by rcases hξ with h | h <;> linarith
  obtain ⟨y, b, d, j, ρ, -, hbt, -, hd, hj, hlo, hhi, hbLim, hyS, -, -, hblock⟩ :=
    prefixLevBlock hP (t := 37 / 84 - a) (by linarith) hp0
  have hres (d : ℕ) [Subsingleton (ZMod d)] (c : ZMod d) : ∀ᶠ n : ℕ in U, (n : ZMod d) = c :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  -- The span is at most `s - 2a ≤ 3 p₀ < 3 p`.
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hp0.le
    rcases hξ with h | h <;> linarith
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j
  · -- Type `(1,1)`: the fivefold block straddles the target.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 5 (by norm_num)
    push_cast at hlo
    rcases one_le_or_le_one_of_block hP (hres 1 _) hA hZ hfill with h | h <;> push_cast at h <;>
      rcases hξ with hξ' | hξ' <;> linarith
  · -- Type `(1,2)`: the fivefold block forces `L₅ ≥ 1`.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 5 (by norm_num)
    push_cast at hlo
    have hL : 1 ≤ 5 * a + 4 * (b - a) - 6 * p := by
      rcases one_le_or_le_one_of_block hP (hres 1 _) hA hZ hfill with h | h <;> push_cast at h
      · linarith
      · rcases hξ with hξ' | hξ' <;> linarith
    have ha : 11 / 63 < a := by
      by_contra! h
      rcases hξ with hξ' | hξ' <;> linarith
    have hξ' : ξ = 0 := hξ.resolve_right fun h => by linarith
    exact ⟨ha, y, b, by linarith, by linarith, hbLim, hyS⟩
  · -- Type `(2,1)`: the double fills the even sites of `(s, t]`.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 2 (by norm_num)
    push_cast at hlo hA hZ
    have hfillP := profile_add_le_of_fill hP.toIsProfile (by norm_num) (s := 37 / 84)
      (t := (1 + 2 * a) / 3) (by norm_num) (by linarith) hA hZ
      (by rcases hξ with hξ' | hξ' <;> linarith) (by rcases hξ with hξ' | hξ' <;> linarith) hfill
    have hwin' := (twoWindows hP h420 (by linarith) (σ := (1 + 2 * a) / 3) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rw [max_eq_right (by linarith)] at hwin'
    push_cast at hfillP
    linarith
  · omega

end Erdos361.A5
