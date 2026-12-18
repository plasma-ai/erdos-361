module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row6.SideZones
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A prefix filling a single parity

Use the complements of the fourth, fifth and sixth sums of a
prefix to restrict the mass above it at five twelfths.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

def QuarterBridgeFill (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (L R : ℝ) (c : ZMod 2) : Prop :=
  ∀ lo hi : ℝ, L < lo → hi < R → ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 2) = c →
    lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n

theorem quarter_bridge_exclude (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    {l r t u : ℝ} {c : ZMod 2} (hf : QuarterBridgeFill U S l r c)
    (hl : 0 ≤ l) (ht : l < 1 - u) (hu : 1 - t < r) :
    ∀ᶠ n in U, ∀ z ∈ S n, t * n < z → (z : ℝ) ≤ u * n → (z : ZMod 2) ≠ c := by
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hev, hP.omits,
    hf (1 - u) (1 - t) ht hu] with n hn he ho h z hz ht' hu' hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hzn : z ≤ n := by
    have : (z : ℝ) ≤ n := by linarith [mul_lt_mul_of_pos_right (show u < 1 by linarith) hn']
    exact_mod_cast this
  have hm : ((n - z : ℕ) : ZMod 2) = c := by
    rw [Nat.cast_sub hzn, (ZMod.natCast_eq_zero_iff n 2).mpr he, zero_sub,
      ZMod.neg_eq_self_mod_two, hc]
  have hh := h (n - z) hm (by rw [Nat.cast_sub hzn]; linarith)
    (by rw [Nat.cast_sub hzn]; linarith)
  exact ho (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hh hz)

theorem quarter_bridge_half (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    {l r t u : ℝ} {c : ZMod 2} (hf : QuarterBridgeFill U S l r c)
    (ht₀ : 0 ≤ t) (htu : t ≤ u) (hl : 0 ≤ l) (ht : l < 1 - u) (hu : 1 - t < r) :
    2 * (P u - P t) ≤ u - t := by
  apply twice_sub_le_of_class hP (κ := c + 1) ht₀ htu
  filter_upwards [quarter_bridge_exclude hP hev hf hl ht hu] with n hn z hz h₁ h₂
  have h := hn z hz h₁ h₂
  generalize (z : ZMod 2) = x at h ⊢
  exact (by decide : ∀ x c : ZMod 2, x ≠ c → x = c + 1) x c h

theorem quarter_bridge_parity (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    (hp : P (1 / 6) = 1 / 48) {ρ : ZMod 2}
    (hf : ∀ k : ℕ, 2 ≤ k → QuarterBridgeFill U S (k * (1 / 8)) (k * (1 / 6)) (k * ρ)) :
    P (5 / 12) < (5 / 12) / 4 := by
  have ho : ρ ≠ 0 := by
    intro h
    obtain ⟨n, hn, he, hm⟩ := ((hf 7 (by decide) 1 1 (by norm_num) (by norm_num)).and
      (hev.and hP.omits)).exists
    exact hm (hn n (by rw [h, mul_zero]; exact (ZMod.natCast_eq_zero_iff n 2).mpr he)
      (by simp) (by simp))
  have hv (t u : ℝ) (ht : 1 / 6 < t) (hu : u < 3 / 8) :=
    quarter_bridge_exclude (t := t) (u := u) hP hev (hf 5 (by decide))
      (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have h₁ := profile_le_of_vacant hP (t₁ := 17 / 100) (t₂ := 49 / 200)
    (by norm_num) (by norm_num) (by
      filter_upwards [hv _ _ (by norm_num : (1 : ℝ) / 6 < 17 / 100)
        (by norm_num : (49 : ℝ) / 200 < 3 / 8), quarter_bridge_exclude (t := 17 / 100)
          (u := 49 / 200) hP hev (hf 6 (by decide)) (by norm_num) (by norm_num) (by norm_num)]
        with n h h' z hz hl hr
      have he := h z hz hl hr
      have he' := h' z hz hl hr
      generalize (z : ZMod 2) = x at he he'
      exact (by decide : ∀ x r : ZMod 2, r ≠ 0 → x ≠ (5 : ℕ) * r → x ≠ (6 : ℕ) * r →
        False) x ρ ho he he')
  have h₂ := quarter_bridge_half (t := 49 / 200) (u := 67 / 200) hP hev (hf 5 (by decide))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := profile_le_of_vacant hP (t₁ := 67 / 200) (t₂ := 37 / 100)
    (by norm_num) (by norm_num) (by
      filter_upwards [hv _ _ (by norm_num : (1 : ℝ) / 6 < 67 / 200)
        (by norm_num : (37 : ℝ) / 100 < 3 / 8), quarter_bridge_exclude (t := 67 / 200)
          (u := 37 / 100) hP hev (hf 4 (by decide)) (by norm_num) (by norm_num) (by norm_num)]
        with n h h' z hz hl hr
      have he := h z hz hl hr
      have he' := h' z hz hl hr
      generalize (z : ZMod 2) = x at he he'
      exact (by decide : ∀ x r : ZMod 2, r ≠ 0 → x ≠ (5 : ℕ) * r → x ≠ (4 : ℕ) * r →
        False) x ρ ho he he')
  have h₄ := quarter_bridge_half (t := 37 / 100) (u := 5 / 12) hP hev (hf 4 (by decide))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [profile_sub_le hP.toIsProfile (by norm_num : (1 : ℝ) / 6 ≤ 17 / 100)]

end Erdos361.Reciprocal
