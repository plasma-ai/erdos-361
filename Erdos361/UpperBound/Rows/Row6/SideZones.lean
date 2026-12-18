module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith

/-! # Row 6 below `1/8`: parity zones and the doubled donor

Helpers for `[17/140, 1/8)`. On even targets a block of class `c` modulo 2 between `α n` and
`ζ n` forbids every member `z` with `n - j z` inside it and `j z` of class `c`, since then `n`
would be a member. Such zones bound the growth of the profile: a zone without members adds
nothing, and a zone whose members share one parity adds at most half its length. The donor
block is `A5.prefixLevBlock` for the prefix through `t`, together with Freiman's bound on its
double, which lies in `S_n ∩ [2 x_n, 2 y_n]`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Parity zones.** On even targets, let a block fill the class `c` modulo 2 from `A n` to
`Z n`, with `A n / n → α ≥ 0` and `Z n / n → ζ`. If `α < 1 - j t₂` and `1 - j t₁ < ζ`, then
eventually every member `z` of `S n` with `t₁ n < z ≤ t₂ n` has `j z` outside the class `c`:
otherwise `n - j z` is a member of the block and `n` a member. -/
theorem mul_ne_of_block (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n) {c : ZMod 2}
    {A Z : ℕ → ℝ} {α ζ : ℝ} (hA : Tendsto (fun n => A n / n) U (𝓝 α))
    (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (j : ℕ) {t₁ t₂ : ℝ} (hα : 0 ≤ α) (hα₂ : α < 1 - j * t₂) (hζ₁ : 1 - j * t₁ < ζ) :
    ∀ᶠ n in U, ∀ z ∈ S n, t₁ * n < z → (z : ℝ) ≤ t₂ * n → (j : ZMod 2) * z ≠ c := by
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hev, hfill, hP.omits,
    hA.eventually (gt_mem_nhds hα₂), hZ.eventually (lt_mem_nhds hζ₁)]
    with n hn he hf ho hAn hZn z hz h₁ h₂ hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hnr] at hAn
  rw [lt_div_iff₀ hnr] at hZn
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hjz₂ : (j : ℝ) * z ≤ j * (t₂ * n) := mul_le_mul_of_nonneg_left h₂ hj
  have hjz₁ : (j : ℝ) * (t₁ * n) ≤ j * z := mul_le_mul_of_nonneg_left h₁.le hj
  have hjn : (j : ℝ) * t₂ * n < 1 * n :=
    mul_lt_mul_of_pos_right (show (j : ℝ) * t₂ < 1 by linarith) hnr
  have hjzn : j * z ≤ n := by
    have : ((j * z : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hmod : ((n - j * z : ℕ) : ZMod 2) = c := by
    rw [Nat.cast_sub hjzn, (ZMod.natCast_eq_zero_iff n 2).mpr he, zero_sub,
      ZMod.neg_eq_self_mod_two, Nat.cast_mul, hc]
  have hlo : A n ≤ ((n - j * z : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjzn]
    push_cast
    linarith
  have hhi : ((n - j * z : ℕ) : ℝ) ≤ Z n := by
    rw [Nat.cast_sub hjzn]
    push_cast
    linarith
  have hjS : j * z ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hz j
  exact ho (by simpa only [Nat.sub_add_cancel hjzn] using (S n).add_mem (hf _ hmod hlo hhi) hjS)

/-- A zone without members adds nothing: if eventually no member of `S n` lies in
`(t₁ n, t₂ n]`, then `P(t₂) ≤ P(t₁)`. -/
theorem profile_le_of_vacant (hP : StandingProfile U S P a) {t₁ t₂ : ℝ} (ht : 0 ≤ t₁)
    (hts : t₁ ≤ t₂) (hvac : ∀ᶠ n in U, ∀ z ∈ S n, t₁ * n < z → (z : ℝ) ≤ t₂ * n → False) :
    P t₂ ≤ P t₁ := by
  classical
  refine le_of_tendsto_of_tendsto (hP.tendsto t₂) (hP.tendsto t₁) ?_
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hvac] with n hn hv
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : (⌊t₂ * n⌋₊ : ℝ) ≤ t₂ * n := Nat.floor_le (mul_nonneg (ht.trans hts) hnr.le)
  have hT : t₁ * n < ⌊t₁ * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hTE : ⌊t₁ * n⌋₊ ≤ ⌊t₂ * n⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hempty : (Finset.Ioc ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊).filter (· ∈ S n) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun z hz hzS => hv z hzS ?_ ?_
    · have : (⌊t₁ * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast (Finset.mem_Ioc.mp hz).1
      linarith
    · have : (z : ℝ) ≤ ⌊t₂ * n⌋₊ := by exact_mod_cast (Finset.mem_Ioc.mp hz).2
      linarith
  have hprefix := semigroupPrefixCard_eq_add (S n) hTE
  rw [hempty, Finset.card_empty, add_zero] at hprefix
  change (semigroupPrefixCard (S n) ⌊t₂ * n⌋₊ : ℝ) / n ≤
    (semigroupPrefixCard (S n) ⌊t₁ * n⌋₊ : ℝ) / n
  rw [hprefix]

/-- A zone whose members share one parity adds at most half its length: if eventually every
member of `S n` in `(t₁ n, t₂ n]` has class `κ` modulo 2, then `2 (P(t₂) - P(t₁)) ≤ t₂ - t₁`. -/
theorem twice_sub_le_of_class (hP : StandingProfile U S P a) {κ : ZMod 2} {t₁ t₂ : ℝ}
    (ht : 0 ≤ t₁) (hts : t₁ ≤ t₂)
    (hcls : ∀ᶠ n in U, ∀ z ∈ S n, t₁ * n < z → (z : ℝ) ≤ t₂ * n → (z : ZMod 2) = κ) :
    2 * (P t₂ - P t₁) ≤ t₂ - t₁ := by
  classical
  have hl := hP.le_atTop
  have hfloor (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) U (𝓝 r) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hr))
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hmass := (tendsto_const_nhds (x := (2 : ℝ))).mul ((hP.tendsto t₂).sub (hP.tendsto t₁))
  have hsites := ((hfloor t₂ (ht.trans hts)).sub (hfloor t₁ ht)).add h1n
  have hle : 2 * (P t₂ - P t₁) ≤ t₂ - t₁ + 0 := by
    refine le_of_tendsto_of_tendsto hmass hsites ?_
    filter_upwards [hl (eventually_gt_atTop 0), hcls] with n hn hc
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hE : (⌊t₂ * n⌋₊ : ℝ) ≤ t₂ * n := Nat.floor_le (mul_nonneg (ht.trans hts) hnr.le)
    have hT : t₁ * n < ⌊t₁ * n⌋₊ + 1 := Nat.lt_floor_add_one _
    have hTE : ⌊t₁ * n⌋₊ ≤ ⌊t₂ * n⌋₊ := Nat.floor_le_floor (by nlinarith)
    let F := (Finset.Ioc ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊).filter (· ∈ S n)
    have hF {z : ℕ} (hz : z ∈ F) : ⌊t₁ * n⌋₊ < z ∧ z ≤ ⌊t₂ * n⌋₊ ∧ z ∈ S n := by
      simpa only [F, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hz
    have hκ {z : ℕ} (hz : z ∈ F) : (z : ZMod 2) = κ := by
      obtain ⟨hzT, hzE, hzS⟩ := hF hz
      refine hc z hzS ?_ ?_
      · have : (⌊t₁ * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hzT
        linarith
      · have : (z : ℝ) ≤ ⌊t₂ * n⌋₊ := by exact_mod_cast hzE
        linarith
    have hcard := mul_card_le_of_modEq (F := F) (A := (⌊t₁ * n⌋₊ : ℤ) + 1) (B := ⌊t₂ * n⌋₊)
      (e := 2) (fun z hz => ⟨by have := (hF hz).1; omega, by exact_mod_cast (hF hz).2.1⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' 2).mp ((hκ hz).trans (hκ hz').symm))
    rw [max_eq_right (by omega : (0 : ℤ) ≤ ⌊t₂ * n⌋₊ - ((⌊t₁ * n⌋₊ : ℤ) + 1) + (2 : ℕ))] at hcard
    have hcardR := (Int.cast_le (R := ℝ)).mpr hcard
    push_cast at hcardR
    have hprefix := congrArg (fun k : ℕ => (k : ℝ)) (semigroupPrefixCard_eq_add (S n) hTE)
    push_cast at hprefix
    change (semigroupPrefixCard (S n) ⌊t₂ * n⌋₊ : ℝ) =
      semigroupPrefixCard (S n) ⌊t₁ * n⌋₊ + F.card at hprefix
    change 2 * ((semigroupPrefixCard (S n) ⌊t₂ * n⌋₊ : ℝ) / n -
      (semigroupPrefixCard (S n) ⌊t₁ * n⌋₊ : ℝ) / n) ≤
        (⌊t₂ * n⌋₊ : ℝ) / n - (⌊t₁ * n⌋₊ : ℝ) / n + 1 / n
    rw [← sub_div, ← mul_div_assoc, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hnr]
    linarith
  linarith

/-- **The doubled donor.** For `t ≥ 0` with `P(t) > 0`, the prefix of `S_n` through `t n` has
a top of scale `b ∈ [a, t]` with `P(b) = P(t)`, a difference step `d`, a Lev parameter `j` with
`d j P(t) ≤ b - a ≤ d (j + 1) P(t)` and a class `ρ` of `x_n` modulo `d`. Its double lies in
`S_n ∩ [2 x_n, 2 y_n]`, so Freiman's theorem gives `min(3 P(t), P(t) + (b - a)/d) ≤
P(2 b) - P(2 a)`. For each arity `h ≥ 2j` the `h`-fold sum fills the class `h ρ` modulo `d`
between `A_h n + o(n)` and `Z_h n - o(n)`, as in `A5.prefixLevBlock`. -/
theorem donorBlock (hP : StandingProfile U S P a) {t : ℝ} (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ (b : ℝ) (d j : ℕ) (ρ : ZMod d), a ≤ b ∧ b ≤ t ∧ P b = P t ∧ 1 ≤ d ∧ 1 ≤ j ∧
      d * j * P t ≤ b - a ∧ b - a ≤ d * (j + 1) * P t ∧
      min (3 * P t) (P t + (b - a) / d) ≤ P (2 * b) - P (2 * a) ∧
      ∀ h : ℕ, 2 * j ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * j * (b - a) - j * (j + 1) * d * P t)) ∧
        Tendsto (fun n => Z n / n) U
          (𝓝 (h * a + (h - 2 * j) * (b - a) + j * (j + 1) * d * P t)) ∧
        ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  classical
  have hl := hP.le_atTop
  obtain ⟨y, b, hab, hbt, hPb, hbLim, hwLim, hext⟩ := exists_prefixTop hP ht hp
  -- The lower end `2 x_n - 1` of the double has scale `2 a`.
  have hlo2 : Tendsto (fun n => ((2 * leastPositive (S n) - 1 : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
    have h := (hP.scale.const_mul 2).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hext] with n hn
    have hx : 0 < leastPositive (S n) := (mem_prefixMembers.mp hn.1).1.1
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    push_cast
    ring
  have hy2 : Tendsto (fun n => ((2 * y n : ℕ) : ℝ) / n) U (𝓝 (2 * b)) :=
    (hbLim.const_mul 2).congr fun n => by push_cast; ring
  set X : ℕ → Finset ℕ := fun n => prefixMembers (S n) ⌊t * n⌋₊ with hXdef
  set lo : ℕ → ℕ := fun n => leastPositive (S n)
  obtain ⟨d, j, ρ, hd, hj, -, -, hType, hlo, hhi, hfill, hlim⟩ :=
    levLimitingBlock U X lo y (P t) a (b - a) hl hext (hP.tendsto t) hp hP.scale hwLim
  -- The double has a limiting scale `c ≤ P(2 b) - P(2 a)`.
  obtain ⟨c, -, -, hc⟩ := boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0 (2 * t + 1)
    (by
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hsub : X n + X n ⊆ Finset.range (2 * ⌊t * n⌋₊ + 1) := fun z hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        have := (mem_prefixMembers.mp hu).1.2
        have := (mem_prefixMembers.mp hv).1.2
        exact Finset.mem_range.mpr (by omega)
      have hcard : ((X n + X n).card : ℝ) ≤ 2 * ⌊t * n⌋₊ + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hfl : (⌊t * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le (by positivity)
      refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
      nlinarith)
  have hcP : c ≤ P (2 * b) - P (2 * a) := by
    refine le_of_tendsto_of_tendsto hc ((profileAlongCutoffs U S P hP.toIsProfile _ _ hy2).sub
      (profileAlongCutoffs U S P hP.toIsProfile _ _ hlo2)) ?_
    filter_upwards [hext, hl (eventually_gt_atTop 0)] with n hn hn0
    have hlx : lo n = leastPositive (S n) := rfl
    have hx : 0 < lo n := (mem_prefixMembers.mp hn.1).1.1
    have hxy : lo n ≤ y n := (Finset.mem_Icc.mp (hn.2.2 hn.2.1)).1
    have hsub : X n + X n ⊆ (Finset.Ioc (2 * lo n - 1) (2 * y n)).filter (· ∈ S n) :=
      fun z hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        have hu' := Finset.mem_Icc.mp (hn.2.2 hu)
        have hv' := Finset.mem_Icc.mp (hn.2.2 hv)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
          (S n).add_mem (mem_prefixMembers.mp hu).2 (mem_prefixMembers.mp hv).2⟩
    have hle : (X n + X n).card + semigroupPrefixCard (S n) (2 * lo n - 1) ≤
        semigroupPrefixCard (S n) (2 * y n) := by
      have := Finset.card_le_card hsub
      rw [semigroupPrefixCard_eq_add (S n) (show 2 * lo n - 1 ≤ 2 * y n by omega)]
      omega
    have hleR : ((X n + X n).card : ℝ) + semigroupPrefixCard (S n) (2 * lo n - 1) ≤
        semigroupPrefixCard (S n) (2 * y n) := by exact_mod_cast hle
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hfr := limitingFreiman U X d (P t) (b - a) c lo y (by
      filter_upwards [hext, hType] with n hn hn'
      exact ⟨hn.1, hn.2.1, hn.2.2, hn'.1⟩) hd hl (hP.tendsto t) hp hwLim hc
  refine ⟨b, d, j, ρ, hab, hbt, hPb, hd, hj, hlo, hhi, hfr.trans hcP, fun h hh => ?_⟩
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

end Erdos361.Row6
