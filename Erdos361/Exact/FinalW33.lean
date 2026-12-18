module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality in the three-window bound at the second switch

The shortened sixfold donor has step at most four. Reflection of its
blocks excludes all but step one and determines the first band.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A block in the target class leaves no multiples of `e` in its reflection
after rescaling by `k`. Trim both ends before applying the avoided-class bound. -/
private theorem w33_reflect (hP : StandingProfile U S P a)
    {d e k : ℕ} (he : 0 < e) (hk : 0 < k) (hd : d ∣ k * e) {c : ZMod d}
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = c) {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hf : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (ha : ∀ n, 0 ≤ A n)
    (hlo : 1 - ζ ≤ k * u) (hhi : k * v ≤ 1 - α) :
    e * (P v - P u) ≤ (e - 1) * (v - u) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hone := tendsto_natCast_div_self hP.le_atTop
  have hL : Tendsto (fun n : ℕ => (((n : ℝ) - Z n) / k) / n) U (𝓝 ((1 - ζ) / k)) :=
    ((hone.sub hZ).div_const _).congr fun n => by ring
  have hH : Tendsto (fun n : ℕ => (((n : ℝ) - A n) / k) / n) U (𝓝 ((1 - α) / k)) :=
    ((hone.sub hA).div_const _).congr fun n => by ring
  have hav : ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod e) = 0 →
      ((n : ℝ) - Z n) / k ≤ z → (z : ℝ) ≤ ((n : ℝ) - A n) / k → False := by
    filter_upwards [hf, hres, hP.omits]
      with n hn hc hnS z hz hez h₁ h₂
    rw [div_le_iff₀ hk'] at h₁
    rw [le_div_iff₀ hk'] at h₂
    have hev : d ∣ k * z := hd.trans (Nat.mul_dvd_mul_left k
      ((ZMod.natCast_eq_zero_iff z e).mp hez))
    have hzn : k * z ≤ n := by
      have h : ((k * z : ℕ) : ℝ) ≤ n := by
        rw [Nat.cast_mul, mul_comm]
        linarith [ha n]
      exact_mod_cast h
    have hmem := hn (n - k * z) (by
        rw [Nat.cast_sub hzn, (ZMod.natCast_eq_zero_iff _ _).mpr hev, sub_zero, hc])
      (by rw [Nat.cast_sub hzn, Nat.cast_mul, mul_comm]; linarith)
      (by rw [Nat.cast_sub hzn, Nat.cast_mul, mul_comm]; linarith)
    have hsum := (S n).add_mem hmem (by simpa only [smul_eq_mul] using (S n).nsmul_mem hz k)
    rw [Nat.sub_add_cancel hzn] at hsum
    exact hnS hsum
  by_contra! h
  have huv' : u < v := huv.lt_of_ne fun heq => by rw [heq] at h; linarith
  let ε := min ((v - u) / 3) ((e * (P v - P u) - (e - 1) * (v - u)) / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (v - u) / 3 := min_le_left _ _
  have hε₂ : ε ≤ (e * (P v - P u) - (e - 1) * (v - u)) / 3 := min_le_right _ _
  have hu' : (1 - ζ) / k ≤ u := (div_le_iff₀ hk').mpr (by rwa [mul_comm])
  have hv' : v ≤ (1 - α) / k := (le_div_iff₀ hk').mpr (by rwa [mul_comm])
  have hb := mul_sub_le_of_avoid hP.toIsProfile he (c := 0) (u := u + ε) (v := v - ε)
    (by linarith) (by linarith) hL hH (by linarith) (by linarith) hav
  have h₁ := profile_sub_le hP.toIsProfile (show u ≤ u + ε by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show v - ε ≤ v by linarith)
  linarith only [hε, hε₂, hb, mul_le_mul_of_nonneg_left h₁ he'.le,
    mul_le_mul_of_nonneg_left h₂ he'.le]

/-- The first two reflected gaps overlap, so the whole last window's mass
lies in the strip from `1/2 - a` to `3/7`. Reflect its double in turn. -/
private theorem w33_unit (hP : StandingProfile U S P a)
    (ha : 1 / 8 ≤ a) (ha' : a ≤ 17 / 133) (heq : P (37 / 84) = 3 / 28)
    (hp : P (37 / 84 - 2 * a) = 1 / 7 - a)
    (hV : 2 * windowMass P a (37 / 84) + P (37 / 84 - 2 * a) ≤ a)
    (hU : windowMass P a (37 / 84) + 2 * windowMass P a (37 / 84 - a) ≤ a)
    (hgap : ∀ (h k : ℕ), 2 ≤ h → 0 < k → ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      1 - h * (1 / 7 : ℝ) ≤ k * u → k * v ≤ 1 - h * a → P v ≤ P u) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  simp only [windowMass, show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring] at hV hU
  have h₅ := hgap 5 1 (by norm_num) one_pos (2 / 7) (1 - 5 * a)
    (by norm_num) (by linarith) (by norm_num) (by norm_num)
  have h₂ := hgap 2 2 le_rfl (by norm_num) (5 / 14) (1 / 2 - a)
    (by norm_num) (by linarith) (by norm_num) (by norm_num; linarith)
  have h₄ := hgap 4 1 (by norm_num) one_pos (3 / 7) (37 / 84)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith)
  have hm := profile_monotone hP.toIsProfile
  have hlast : P (3 / 7) - P (1 / 2 - a) ≥ a - 1 / 14 := by
    linarith [hm (show 5 / 14 ≤ 1 - 5 * a by linarith),
      hm (show 2 / 7 ≤ 37 / 84 - a by linarith)]
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hr := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 2 - a) (top := 3 / 7) (b := 37 / 84 - 2 * a) (t := 2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  norm_num at hr
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hr
  have he : a = 1 / 8 := by
    linarith [profile_sub_le hP.toIsProfile (show 2 * a ≤ 2 / 7 by linarith),
      hm (show 37 / 84 - a ≤ 1 - 5 * a by linarith)]
  have h₆ := hgap 6 1 (by norm_num) one_pos (1 / 7) (37 / 84 - 2 * a)
    (by norm_num) (by linarith) (by norm_num) (by norm_num; linarith)
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    (1 / 8) ha
  exact ⟨he, by linarith [hm (show 1 / 7 ≤ 37 / 84 - 2 * a by linarith)]⟩

set_option maxHeartbeats 500000 in
/-- At step two the reflected twofold block leaves a symmetric hole
in the last window. Count both copies of the represented residues. -/
private theorem w33_hole (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 8 ≤ a) (ha' : a ≤ 17 / 133) {q b : ℝ} {ρ : ZMod 2} {y γ : ℕ → ℕ}
    (hdp : 2 * P q ≤ b - a)
    (hdw : 3 * (b - a) + 3 * 2 * P q ≤ 2 * a) (hp : a < 9 * P q)
    (hbLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hγ : Tendsto (fun n => ((2 * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * 2 * P q)))
    (hmem : ∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod 2) = ρ)
    (hf2 : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = ((2 : ℕ) : ZMod 2) * ρ →
      2 * leastPositive (S n) + 2 * γ n ≤ z → z + 2 * γ n ≤ 2 * y n → z ∈ S n) :
    2 * windowMass P a (37 / 84) ≤ a + (b - a) - 4 * P q := by
  classical
  have hl := hP.le_atTop
  have ha0 : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha0
  have hone := tendsto_natCast_div_self hl
  have h2ρ (k : ℕ) (hk : 2 ∣ k) : (k : ZMod 2) * ρ = 0 := by
    rw [(ZMod.natCast_eq_zero_iff k 2).mpr hk, zero_mul]
  push_cast at hγ
  have hzero' : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl
  have hF : Tendsto (fun n : ℕ => (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (37 / 84)) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hR := projectedPrefixLimit U S P _ a hP.toIsProfile hx
    (fun n => ⌊(37 / 84 : ℝ) * n⌋₊) (37 / 84) hF
  have e₁ := eventually_lt_of_scaled hl hP.scale hF (by linarith)
  have e₂ := eventually_lt_of_scaled hl
    (f := fun n => 2 * (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) + 2 * y n)
    (g := fun n => (n : ℝ) + 2 * γ n + 2 * leastPositive (S n))
    (((hF.const_mul 2).add (hbLim.const_mul 2)).congr fun n => by ring)
    (((hone.add hγ).add (hP.scale.const_mul 2)).congr fun n => by ring) (by linarith)
  have e₃ := eventually_lt_of_scaled hl
    (f := fun n => 2 * (leastPositive (S n) : ℝ) + 2 * γ n) (g := fun n => (n : ℝ))
    (((hP.scale.const_mul 2).add hγ).congr fun n => by ring) hone (by linarith)
  have e₄ := eventually_lt_of_scaled hl (f := fun n => (n : ℝ))
    (g := fun n => 2 * (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) + 2 * leastPositive (S n) + 2 * γ n) hone
    ((((hF.const_mul 2).add (hP.scale.const_mul 2)).add hγ).congr fun n => by ring)
    (by linarith)
  have e₅ := eventually_lt_of_scaled hl
    (f := fun n => 2 * (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) + y n + 1)
    (g := fun n => (n : ℝ) + leastPositive (S n))
    ((((hF.const_mul 2).add hbLim).add hzero').congr fun n => by ring)
    ((hone.add hP.scale).congr fun n => by ring) (by linarith)
  have hhole : ∀ᶠ n in U, 2 * ((rowResidues (S n) (leastPositive (S n))
      ⌊(37 / 84 : ℝ) * n⌋₊).card : ℝ) + y n ≤ 2 * leastPositive (S n) + 2 * γ n := by
    filter_upwards [e₁, e₂, e₃, e₄, e₅, hf2, hmem, hx.mem, hP.omits, h420,
      hP.scale.eventually (lt_mem_nhds ha0)] with n h₁ h₂ h₃ h₄ h₅ hfn hmn hxS hnS h4 hxn
    have h₁' : leastPositive (S n) < ⌊(37 / 84 : ℝ) * n⌋₊ := by exact_mod_cast h₁
    have h₂' : 2 * ⌊(37 / 84 : ℝ) * n⌋₊ + 2 * y n < n + 2 * γ n + 2 * leastPositive (S n) := by
      exact_mod_cast h₂
    have h₃' : 2 * leastPositive (S n) + 2 * γ n < n := by exact_mod_cast h₃
    have h₄' : n < 2 * ⌊(37 / 84 : ℝ) * n⌋₊ + 2 * leastPositive (S n) + 2 * γ n := by
      exact_mod_cast h₄
    have h₅' : 2 * ⌊(37 / 84 : ℝ) * n⌋₊ + y n + 1 < n + leastPositive (S n) := by
      exact_mod_cast h₅
    have hev : 2 ∣ n := (by norm_num : 2 ∣ 420).trans h4
    have hx0 : 0 < leastPositive (S n) := by
      rcases Nat.eq_zero_or_pos (leastPositive (S n)) with h | h
      · rw [h, Nat.cast_zero, zero_div] at hxn
        exact absurd hxn (lt_irrefl 0)
      · exact h
    have hgap : ∀ z, n / 2 + γ n - y n ≤ z → z ≤ n / 2 - leastPositive (S n) - γ n →
        z ∉ S n := by
      intro z hLz hzH hzS
      have h2z : 2 * z ≤ n := by omega
      have hmem2 := hfn (n - 2 * z) (by
          rw [Nat.cast_sub h2z, (ZMod.natCast_eq_zero_iff n 2).mpr hev, h2ρ 2 (by norm_num),
            (ZMod.natCast_eq_zero_iff (2 * z) 2).mpr (dvd_mul_right 2 z), sub_zero])
        (by omega) (by omega)
      have hsum := (S n).add_mem ((S n).add_mem hzS hzS) hmem2
      rw [show z + z + (n - 2 * z) = n by omega] at hsum
      exact hnS hsum
    have key := two_mul_card_add_le_of_hole (T := ⌊(37 / 84 : ℝ) * n⌋₊)
      (L := n / 2 + γ n - y n) (H := n / 2 - leastPositive (S n) - γ n) hnS hxS hx0 hmn.1
      (by omega) (by omega) (by omega) (by omega) hgap
    have : 2 * (rowResidues (S n) (leastPositive (S n)) ⌊(37 / 84 : ℝ) * n⌋₊).card + y n ≤
        2 * leastPositive (S n) + 2 * γ n := by omega
    exact_mod_cast this
  have hf : Tendsto (fun n => (2 * ((rowResidues (S n) (leastPositive (S n))
      ⌊(37 / 84 : ℝ) * n⌋₊).card : ℝ) + y n) / n) U
      (𝓝 (2 * windowMass P a (37 / 84) + b)) :=
    ((hR.const_mul 2).add hbLim).congr fun n => by ring
  have hg : Tendsto (fun n => (2 * (leastPositive (S n) : ℝ) + 2 * γ n) / n) U
      (𝓝 (2 * a + (2 * (b - a) - 2 * 2 * P q))) :=
    ((hP.scale.const_mul 2).add hγ).congr fun n => by ring
  have hz₀ := le_of_tendsto_of_tendsto hf hg
    (hhole.mono fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))
  linarith

set_option maxHeartbeats 1800000 in
/-- At the second switch, minima from one eighth through seventeen
over 133 force the full first band of order seven. -/
theorem final_w33 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 8 ≤ a) (ha' : a ≤ 17 / 133) (heq : P (37 / 84) = 3 / 28) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  classical
  have ha0 : 0 < a := by linarith
  -- Lower the comparison value so the middle-window estimate includes equality.
  have hV := twoTop_le hP h420 ha ha'
  have hU := topMid_le_of_gates hP h420 (r := 3 / 28 - 1 / 1000) ha0
    (by norm_num) (by linarith) (by linarith) (by linarith) hV (by linarith)
    (by linarith) (by intro; constructor <;> linarith)
  have hp0 : 1 / 7 - a ≤ P (37 / 84 - 2 * a) := by
    simp only [windowMass, show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring] at hU hV
    linarith
  -- Shorten the prefix to fit the sixfold word.
  set q := min (37 / 84 - 2 * a) ((1 + a) / 6) with hq
  have hqt : q ≤ 37 / 84 - 2 * a := min_le_left _ _
  have hq6 : q ≤ (1 + a) / 6 := min_le_right _ _
  have hqa : a < q := lt_min (by linarith) (by linarith)
  have hcases : q = (1 + a) / 6 ∨ q = 37 / 84 - 2 * a := by
    rw [hq]
    exact (min_choice _ _).symm
  have hLip := profile_sub_le hP.toIsProfile hqt
  have hp : a < 9 * P q := by rcases hcases with h | h <;> linarith
  have h2q : 2 * q ≤ 3 * a := by linarith
  obtain ⟨y, γ, b, d, ρ, hd1, hd4, hab, hbq, hdp, hdw, hbLim, hγ, hmem, hfill⟩ :=
    sixfoldDonor hP h420 ha0 hqa (by linarith) h2q (by linarith) hp (by linarith)
  have hblock (h : ℕ) (hh : 2 ≤ h) :
      Tendsto (fun n => ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + (2 * (b - a) - 2 * d * P q))) ∧
      Tendsto (fun n => (((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ)) / n) U
        (𝓝 (h * b - (2 * (b - a) - 2 * d * P q))) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) ≤ z →
        (z : ℝ) ≤ ((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ) → z ∈ S n := by
    refine ⟨((hP.scale.const_mul (h : ℝ)).add hγ).congr fun n => ?_,
      ((hbLim.const_mul (h : ℝ)).sub hγ).congr fun n => ?_, ?_⟩
    · push_cast
      ring
    · push_cast
      ring
    · filter_upwards [hfill h hh] with n hn z hz hA hZ
      refine hn z hz (by exact_mod_cast hA) ?_
      have : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
        push_cast at hZ ⊢
        linarith
      exact_mod_cast this
  have hres (h : ℕ) (hh : d ∣ h) (hd : d ∣ 420) :
      ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ := by
    filter_upwards [h420] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd.trans hn),
      (ZMod.natCast_eq_zero_iff h d).mpr hh, zero_mul]
  interval_cases d
  · -- The sixfold reflection empties the tail. The seventh block ends at one.
    push_cast at hdp hdw
    obtain ⟨hA, hZ, hf⟩ := hblock 6 (by norm_num)
    have ht := w33_reflect hP (e := 1) (k := 1) one_pos one_pos (by decide)
      (hres 6 (by decide) (by decide)) hA hZ hf (by linarith) hqt (fun _ => Nat.cast_nonneg _)
      (by push_cast; rcases hcases with h | h <;> linarith) (by push_cast; linarith)
    push_cast at ht
    obtain ⟨hA₇, hZ₇, hf₇⟩ := hblock 7 (by norm_num)
    have h₇ := one_le_or_le_one_of_block hP (hres 7 (by decide) (by decide)) hA₇ hZ₇ hf₇
    rcases h₇ with h₇ | h₇
    · push_cast at h₇
      linarith
    push_cast at h₇
    have hb : b = 1 / 7 := by linarith
    have hw : 2 * (b - a) - 2 * 1 * P q = 0 := by linarith
    refine w33_unit hP ha ha' heq (by linarith) hV hU ?_
    intro h k hh hk u v hu huv hlo hhi
    obtain ⟨hA, hZ, hf⟩ := hblock h hh
    rw [Nat.cast_one, hw, add_zero] at hA
    rw [Nat.cast_one, hw, sub_zero, hb] at hZ
    have hno := w33_reflect hP one_pos hk (one_dvd _) (hres h (one_dvd _) (by decide))
      hA hZ hf hu huv (fun _ => Nat.cast_nonneg _) hlo hhi
    simpa using hno
  · -- At step two, compare the missing even class with the symmetric hole.
    push_cast at hdp hdw
    obtain ⟨hA, hZ, hf⟩ := hblock 6 (by norm_num)
    have hn := hres 6 (by decide) (by decide)
    have h₆ := one_le_or_le_one_of_block hP hn hA hZ hf
    have htail : 2 * (P (37 / 84 - 2 * a) - P q) ≤ 37 / 84 - 2 * a - q := by
      rcases hcases with h | h
      · have ht := w33_reflect hP (e := 2) (k := 1) (by decide) one_pos (by decide)
          hn hA hZ hf (by linarith) hqt (fun _ => Nat.cast_nonneg _)
          (by push_cast; linarith) (by push_cast; linarith)
        push_cast at ht
        linarith
      · rw [h]
        linarith
    have hhole := w33_hole hP h420 ha ha' hdp hdw hp hbLim hγ hmem (hfill 2 le_rfl)
    have hsum : P (37 / 84) = windowMass P a (37 / 84) + windowMass P a (37 / 84 - a) +
        P (37 / 84 - 2 * a) := by
      simp only [windowMass, show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring]
      ring
    rcases h₆ with h | h
    · push_cast at h
      linarith
    push_cast at h
    rcases hcases with hq' | hq' <;> linarith
  · -- At step three, the sixfold block contains the target.
    push_cast at hdp hdw
    obtain ⟨hA, hZ, hf⟩ := hblock 6 (by norm_num)
    have h₆ := one_le_or_le_one_of_block hP (hres 6 (by decide) (by decide)) hA hZ hf
    rcases h₆ with h | h <;> push_cast at h <;> linarith
  · -- At step four the fourfold block rules out every even tail member.
    push_cast at hdp hdw
    obtain ⟨hA, hZ, hf⟩ := hblock 4 (by norm_num)
    have ht := w33_reflect hP (e := 2) (k := 2) (by decide) (by decide) (by decide)
      (hres 4 (by decide) (by decide)) hA hZ hf (by linarith) hqt (fun _ => Nat.cast_nonneg _)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at ht
    rcases hcases with h | h <;> linarith

end Erdos361.Reciprocal
