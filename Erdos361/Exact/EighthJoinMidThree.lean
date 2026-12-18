module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The step-three donor at the order-five switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- Choose the lower window at the reflected threefold block and
the upper window to use the full pair budget. Beyond the block only
one class contributes to the middle interval. At the top at most
two classes contribute. -/
theorem eighth_join_mid_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a w p : ℝ} (D : EighthJoinData U S P a) (ha : 1 / 9 ≤ a)
    (hu : a ≤ 18 / 145) (hc : WindowPairCap P a) (hp : 1 / 12 - 5 / 8 * a ≤ p)
    (hw : 3 * p ≤ w) (hw' : w ≤ 6 * p) (hw'' : w ≤ 23 / 60 - 3 * a)
    {ρ : ZMod 3} (hρ : ρ ≠ 0)
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ L R : ℝ, h * a + 2 * w - 6 * p < L →
      R < h * a + (h - 2) * w + 6 * p →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = h * ρ → L * n ≤ z →
      (z : ℝ) ≤ R * n → z ∈ S n) : False := by
  classical
  obtain ⟨Q, hQ, hsum⟩ := Row4.exists_classMass D.hP.toIsProfile (d := 3)
  have hclasses : ∀ r : ZMod 3, r ≠ 0 → 2 * r ≠ 0 ∧ 2 * r ≠ r ∧
      (∀ q : ZMod 3, q = 0 ∨ q = r ∨ q = 2 * r) := by decide
  obtain ⟨h₂₀, h₂₁, hall⟩ := hclasses ρ hρ
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, ρ, 2 * ρ} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall q
  have hmass (t : ℝ) : P t = Q 0 t + Q ρ t + Q (2 * ρ) t := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hρ.symm, h₂₀.symm]),
      Finset.sum_insert (by simp [h₂₁.symm]), Finset.sum_singleton, add_assoc]
  have hblock (r k h : ℕ) (l u : ℝ) (hk : 0 < k) (hh : 2 ≤ h)
      (hmod : (k * r + h) % 3 = 0) (hlo : 1 - (h * a + (h - 2) * w + 6 * p) ≤ k * l)
      (hhi : k * u ≤ 1 - (h * a + 2 * w - 6 * p)) (hu' : k * u ≤ 1) :
      Q (r * ρ) u ≤ Q (r * ρ) l := by
    have hz := (ZMod.natCast_eq_zero_iff (k * r + h) 3).mpr (Nat.dvd_of_mod_eq_zero hmod)
    push_cast at hz
    have hlabel : ∀ᶠ n : ℕ in U, (n : ZMod 3) = k * ((r : ZMod 3) * ρ) + h * ρ := by
      filter_upwards [D.hS] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 4620).trans hn.1)]
      linear_combination -ρ * hz
    exact Row4.classMass_le_of_block D.hP (by decide) (hQ _) (hfill h hh) hlabel hk hlo hhi hu'
  set v := (1 - 3 * a - w - 6 * p) / 3 with hv
  set t := (1 - 3 * a - 2 * w + 6 * p) / 3 with ht
  set u := (1 + a) / 2 - v with hu'
  have hpair := hc u v (by linarith) (by linarith) (by linarith)
  rw [windowMass, windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (v - a) (by linarith)] at hpair
  -- Three copies of any label give residue zero.
  have hthree (r : ℕ) := hblock r 3 3 v t (by decide) (by decide) (by omega)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have h₀ := hthree 0
  have h₁ := hthree 1
  have h₂ := hthree 2
  -- Only the class 2ρ can contribute between t and u - a.
  have h₃ := hblock 0 1 6 t (u - a) (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have h₄ := hblock 1 2 4 t (u - a) (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have h₅ := A2.classMass_len (by decide : 0 < 3) (hQ (2 * ρ)) D.hP.le_atTop t (u - a)
    (by linarith)
  -- At the top, a fivefold block excludes ρ.
  have h₆ := hblock 1 1 5 u (23 / 60) (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num)
  have htop (r : ZMod 3) := A2.classMass_len (by decide : 0 < 3) (hQ r) D.hP.le_atTop
    u (23 / 60) (by linarith)
  have h₇ := htop 0
  have h₈ := htop (2 * ρ)
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hpL : 1 / 108 ≤ p := by linarith only [hp, hw, hw'']
  have hcost : 1 / 60 < 4 * p - w / 3 := by linarith only [hw', hpL]
  rw [hmass u, hmass (u - a), hmass v] at hpair
  linarith only [D.hm, hmass (23 / 60), hpair, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈,
    hcost, hv, ht, hu']

end Erdos361.Reciprocal
