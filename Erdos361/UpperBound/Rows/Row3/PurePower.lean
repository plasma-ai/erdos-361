module

public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 3: the pure projected power

For a projected step `p x` the occupied residues through `t x` are the points of the final
window of length `p`. With `h t ≤ 1 + Y` the `h`-fold word of the projection misses the
target, and a violation of `Y/h` fixes the index of `exists_powerIndex`: an order `e ∤ 60060`
and a projection `B ∋ 0`. The members of the window above the least element lie in the `|B|`
classes of `B` modulo `e`, so the window mass is at most `|B| min(Y, t - a)/e`. A density `C`
that bounds `|B|/e` at every admissible index gives the row
`Z_Y(t) ≤ max(Y/h, C min(Y, t - a))` (`pure_power`).

At `h ≥ 11` the density is `C_h = 1/8` (order `8`, `B = {0}`), and the Kneser bound
`h(|B| - 1) + 2 ≤ e` alone gives it: `8|B| > e` forces `|B| ≤ 2` and `e ≤ 15`, and the orders
left divide `60060` (`card_le_of_eleven`, `pure_power_large`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared

/-- **The pure projected power**. Let `C` bound `|B|/e` at every
index of an `h`-fold omission: an order `e ∤ 60060`, a projection `B ∋ 0` with the Kneser bounds
of `exists_powerIndex`, and a target `b ∉ h B` that is a multiple of `gcd(60060, e)`. Then at an
actual step of scale `Y` on multiples of `60060`, the window mass at `t ≥ a` with `h t ≤ 1 + Y`
is at most `max(Y/h, C min(Y, t - a))`. -/
theorem pure_power {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {y : ℕ → ℕ}
    {a Y t C : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hh : 1 ≤ h) (ht : a ≤ t) (hbudget : h * t ≤ 1 + Y)
    (hcap : ∀ (e : ℕ) (b : ZMod e) (B : Finset (ZMod e)), 0 < e → ¬e ∣ 60060 →
      (0 : ZMod e) ∈ B → b ∉ h • B → Nat.gcd 60060 e ∣ b.val → h * B.card + 2 ≤ e + h →
      (Even h → e % 2 = 1 → h * B.card + 3 ≤ e + h) →
      (Even h → e % 2 = 0 → h * B.card + 4 ≤ e + h) →
      (∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) → (B.card : ℝ) ≤ C * e) :
    windowMass P Y t ≤ max (Y / h) (C * min Y (t - a)) := by
  by_contra hviol
  push Not at hviol
  obtain ⟨hviol₁, hviol₂⟩ := max_lt_iff.mp hviol
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hY := hy.pos
  obtain ⟨e, T, b, w, B, he, hD, -, hrank, hodd, heven, h0B, -, hbB, hgrow, hT, -, hfix⟩ :=
    exists_powerIndex hP hy h60060 hh (β := 1 / h) (by rw [mul_one_div_cancel hh'.ne']) (ha0.trans ht) hbudget
      (by rw [one_div_mul_eq_div]; exact hviol₁)
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  -- The target is a multiple of `gcd(60060, e)`.
  have hdiv : Nat.gcd 60060 e ∣ b.val := by
    obtain ⟨n, hn6, hbn⟩ := (h60060.and (hfix.mono fun _ h => h.1)).exists
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hn6)
  have hB := hcap e b B he hD h0B hbB hdiv hrank hodd heven hgrow
  -- The members through `T n` have labels in `B`.
  have hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hfix] with n hn z hz hzT
    obtain ⟨-, -, -, hdvd, hBn, -⟩ := hn
    rw [← hBn]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hdvd z⟩
  -- The window above the least element has length `min(Y, t - a)`.
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hmass : windowMass P Y t * e ≤ B.card * min Y (t - a) := by
    rcases le_total (t - Y) a with hle | hle
    · have hl := window_layer hP hT hlab ha0 ht le_rfl
      rw [windowMass, hzero _ hle, min_eq_right (by linarith)]
      rw [hzero a le_rfl] at hl
      exact hl
    · have hl := window_layer hP hT hlab (ha0.trans hle) (by linarith) le_rfl
      rw [windowMass, min_eq_left (by linarith)]
      rwa [sub_sub_cancel] at hl
  have hmin : 0 ≤ min Y (t - a) := le_min hY.le (by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hB hmin
  have h₂ := mul_lt_mul_of_pos_right hviol₂ he'
  nlinarith

/-- At arity `h ≥ 11` an order `e ∤ 60060` with `h(|B| - 1) + 2 ≤ e` has `8|B| ≤ e`. -/
theorem card_le_of_eleven {h e j : ℕ} (hh : 11 ≤ h) (hD : ¬e ∣ 60060) (hj : 1 ≤ j)
    (hrank : h * j + 2 ≤ e + h) : 8 * j ≤ e := by
  have h₁ : 11 * j + 2 ≤ e + 11 := by nlinarith
  by_contra hcon
  have he : e ≤ 15 := by omega
  interval_cases e <;> omega

/-- The density `C_h` of the pure projected power. -/
def pureCap : ℕ → ℚ
  | 2 => 1 / 2
  | 3 => 3 / 8
  | 4 => 5 / 19
  | 5 => 4 / 17
  | 6 => 3 / 16
  | 7 => 3 / 16
  | 8 => 3 / 19
  | 9 => 4 / 29
  | 10 => 3 / 23
  | _ => 1 / 8

/-- `i ≤ h` copies of a label of `B ∋ 0` lie in `h B`. -/
theorem natCast_mul_mem_nsmul {e h i : ℕ} {B : Finset (ZMod e)} {r : ZMod e}
    (h0B : (0 : ZMod e) ∈ B) (hr : r ∈ B) (hi : i ≤ h) : (i : ZMod e) * r ∈ h • B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have := Finset.add_mem_add (Finset.nsmul_mem_nsmul (n := i) hr)
    (Finset.nsmul_mem_nsmul (n := d) h0B)
  rwa [← add_nsmul, nsmul_zero, add_zero, nsmul_eq_mul] at this

/-- Two labels reach every target at order `8` from arity `5` and at order `9` from arity `6`
(the cases of `support_cap` that the Kneser bounds leave). -/
theorem pair_hits {e h : ℕ} {B : Finset (ZMod e)} {b : ZMod e} (h0B : (0 : ZMod e) ∈ B)
    (hcard : B.card = 2) (hb0 : b ≠ 0) (hdiv : Nat.gcd 60060 e ∣ b.val)
    (he : e = 8 ∧ 5 ≤ h ∨ e = 9 ∧ 6 ≤ h) : b ∈ h • B := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨r, hrB, hr0⟩ : ∃ r ∈ ({x, y} : Finset (ZMod e)), r ≠ 0 := by
    by_cases hx : x = 0
    · exact ⟨y, by simp, fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x, by simp, hx⟩
  rcases he with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  · have key : ∀ r b : ZMod 8, r ≠ 0 → b ≠ 0 → 4 ∣ b.val →
        ∃ i : Fin 6, (i.val : ZMod 8) * r = b := by decide
    obtain ⟨i, hi⟩ := key r b hr0 hb0 (by rwa [show Nat.gcd 60060 8 = 4 by norm_num] at hdiv)
    exact hi ▸ natCast_mul_mem_nsmul h0B hrB (by omega)
  · have key : ∀ r b : ZMod 9, r ≠ 0 → b ≠ 0 → 3 ∣ b.val →
        ∃ i : Fin 7, (i.val : ZMod 9) * r = b := by decide
    obtain ⟨i, hi⟩ := key r b hr0 hb0 (by rwa [show Nat.gcd 60060 9 = 3 by norm_num] at hdiv)
    exact hi ▸ natCast_mul_mem_nsmul h0B hrB (by omega)

/-- **The densities of the pure power.** Every index of an `h`-fold omission, `h ≥ 2`, has
`|B| ≤ C_h e`: the Kneser bounds give it at every order but `(e, |B|) = (8, 2)` at `h = 5` and
`(9, 2)` at `h = 6, 7`, where two labels reach the target (`pair_hits`). -/
theorem card_le_pureCap {h e : ℕ} {b : ZMod e} {B : Finset (ZMod e)} (hh : 2 ≤ h)
    (hD : ¬e ∣ 60060) (h0B : (0 : ZMod e) ∈ B) (hbB : b ∉ h • B)
    (hdiv : Nat.gcd 60060 e ∣ b.val) (hrank : h * B.card + 2 ≤ e + h)
    (hodd : Even h → e % 2 = 1 → h * B.card + 3 ≤ e + h)
    (heven : Even h → e % 2 = 0 → h * B.card + 4 ≤ e + h) : (B.card : ℝ) ≤ pureCap h * e := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : h • (0 : ZMod e) ∈ h • B := Finset.nsmul_mem_nsmul h0B
    rw [nsmul_zero] at this
    exact hbB this
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  have hpair (hc : e = 8 ∧ 5 ≤ h ∨ e = 9 ∧ 6 ≤ h) : B.card ≠ 2 := fun h2 =>
    hbB (pair_hits h0B h2 hb0 hdiv hc)
  have hcast {p q : ℕ} (hq : 0 < q) (hpq : q * B.card ≤ p * e) (hC : (pureCap h : ℝ) = p / q) :
      (B.card : ℝ) ≤ pureCap h * e := by
    have h' : ((q * B.card : ℕ) : ℝ) ≤ (p * e : ℕ) := by exact_mod_cast hpq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    push_cast at h'
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hq']
    linarith
  have h8 (hh : 5 ≤ h) : e ≠ 8 ∨ B.card ≠ 2 := by
    by_cases he8 : e = 8
    · exact Or.inr (hpair (Or.inl ⟨he8, hh⟩))
    · exact Or.inl he8
  have h9 (hh : 6 ≤ h) : e ≠ 9 ∨ B.card ≠ 2 := by
    by_cases he9 : e = 9
    · exact Or.inr (hpair (Or.inr ⟨he9, hh⟩))
    · exact Or.inl he9
  rcases le_or_gt h 10 with hh10 | hh10
  · interval_cases h
    · exact hcast (p := 1) (q := 2) (by norm_num) (by omega) (by norm_num [pureCap])
    · refine hcast (p := 3) (q := 8) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 9 with he | he
      · interval_cases e <;> omega
      · omega
    · have := hodd ⟨2, rfl⟩
      have := heven ⟨2, rfl⟩
      refine hcast (p := 5) (q := 19) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 38 with he | he
      · interval_cases e <;> omega
      · omega
    · have := h8 le_rfl
      refine hcast (p := 4) (q := 17) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 18 with he | he
      · interval_cases e <;> omega
      · omega
    · have := hodd ⟨3, rfl⟩
      have := heven ⟨3, rfl⟩
      have := h9 le_rfl
      refine hcast (p := 3) (q := 16) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 32 with he | he
      · interval_cases e <;> omega
      · omega
    · have := h9 (by norm_num)
      refine hcast (p := 3) (q := 16) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 17 with he | he
      · interval_cases e <;> omega
      · omega
    · have := hodd ⟨4, rfl⟩
      have := heven ⟨4, rfl⟩
      refine hcast (p := 3) (q := 19) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 23 with he | he
      · interval_cases e <;> omega
      · omega
    · refine hcast (p := 4) (q := 29) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 30 with he | he
      · interval_cases e <;> omega
      · omega
    · have := hodd ⟨5, rfl⟩
      have := heven ⟨5, rfl⟩
      refine hcast (p := 3) (q := 23) (by norm_num) ?_ (by norm_num [pureCap])
      rcases lt_or_ge e 27 with he | he
      · interval_cases e <;> omega
      · omega
  · have hC : pureCap h = 1 / 8 := by
      unfold pureCap
      split <;> first | omega | rfl
    exact hcast (p := 1) (q := 8) (by norm_num) (by have := card_le_of_eleven hh10 hD hj hrank; omega)
      (by rw [hC]; norm_num)

/-- **The pure projected power** at its densities: the window mass at
`t ≥ a` with `h t ≤ 1 + Y`, `h ≥ 2`, is at most `max(Y/h, C_h min(Y, t - a))`. -/
theorem pure_power_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {y : ℕ → ℕ}
    {a Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hh : 2 ≤ h) (ht : a ≤ t) (hbudget : h * t ≤ 1 + Y) :
    windowMass P Y t ≤ max (Y / h) (pureCap h * min Y (t - a)) :=
  pure_power hP hy h60060 (by omega) ht hbudget
    fun _ _ _ _ hD h0B hbB hdiv hrank hodd heven _ =>
      card_le_pureCap hh hD h0B hbB hdiv hrank hodd heven

/-- If a projected power exceeds the diverging-order rate, one fixed quotient bounds
the mass of every subinterval below its cutoff. This is the width branch of the lower mesh. -/
theorem pure_power_width_dichotomy {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hh : 2 ≤ h) (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) :
    windowMass P Y t ≤ Y / h ∨
      ∀ l m : ℝ, 0 ≤ l → l ≤ m → m ≤ t → P m - P l ≤ (pureCap h : ℝ) * (m - l) := by
  rcases le_or_gt (windowMass P Y t) (Y / h) with hlow | hhigh
  · exact Or.inl hlow
  have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  obtain ⟨e, T, b, w, B, he, hD, -, hrank, hodd, heven, h0B, -, hbB, -, hT, -, hfix⟩ :=
    exists_powerIndex hP hy h60060 (by omega : 1 ≤ h) (β := 1 / h)
      (by rw [mul_one_div_cancel hh'.ne']) ht hbudget (by rwa [one_div_mul_eq_div])
  have : NeZero e := ⟨he.ne'⟩
  have hdiv : Nat.gcd 60060 e ∣ b.val := by
    obtain ⟨n, hn6, hbn⟩ := (h60060.and (hfix.mono fun _ h => h.1)).exists
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hn6)
  have hB := card_le_pureCap hh hD h0B hbB hdiv hrank hodd heven
  have hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hfix] with n hn z hz hzT
    obtain ⟨-, -, -, hdvd, hBn, -⟩ := hn
    rw [← hBn]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hdvd z⟩
  refine Or.inr fun l m hl hlm hmt => ?_
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  apply (mul_le_mul_iff_of_pos_right he').mp
  calc
    (P m - P l) * e ≤ B.card * (m - l) := window_layer hP hT hlab hl hlm hmt
    _ ≤ ((pureCap h : ℝ) * e) * (m - l) := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hlm)
    _ = (pureCap h : ℝ) * (m - l) * e := by ring

end Erdos361.Row3
