module

public import Erdos361.Certificates.Row3Grid.Sound
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A1.ThreeLev
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the translated Lev prefix rows of the mesh

The prefix through `t x` of a standing profile on multiples of `60060`, in units of the least
member `x`. Its mass `m = P(t a)/a` is `0`, or its limiting Lev block (`T3.prefixLev`) has a
top `b ∈ [1, t]`, a step `d` and a parameter `j` with `d j m ≤ b - 1`. For `d j ≤ 7` the step
divides `60060`, hence the target, so no `h`-fold Lev interval with `d ∣ h` straddles
`N = 1/a`. The lower ends `L_h = h - 2j + 2j b - j (j + 1) d m` rise by `d` per step of `h`,
so either `L_{h₀} ≥ N` at the first arity `h₀ = d ⌈2j/d⌉`, or a bracket `H = h₀ + d i` has
`U_H ≤ N ≤ L_{H + d}`, with `U_h = (h - 2j) b + 2j + j (j + 1) d m`. These are `LevFacts`,
which bound the prefix by `levCap` (`Certificates.Row3Grid.levCap_sound`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Certificates.Row3Grid

/-- **The translated Lev prefix rows.** At `a > 0` with `nlo ≤ 1/a ≤ nhi`, the mass `P(t a)/a`
of the prefix through `t ≥ 1` in units of the least member has the facts of its Lev block. -/
theorem mesh_levFacts {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 0 < a) {t nlo nhi : ℝ}
    (ht : 1 ≤ t) (hlo : nlo * a ≤ 1) (hhi : 1 ≤ nhi * a) : LevFacts t nlo nhi (P (t * a) / a) := by
  rcases le_or_gt (P (t * a)) 0 with hm | hm
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg hm ha.le)
  right
  obtain ⟨d, j, ρ, b, hd, hj, hab, hbt, hwLo, hlev⟩ :=
    T3.prefixLev hP (mul_nonneg (by linarith) ha.le) hm
  set m := P (t * a) / a with hmdef
  have hPm : P (t * a) = m * a := by rw [hmdef]; field_simp
  refine ⟨b / a, d, j, hd, hj, (one_le_div ha).mpr hab, (div_le_iff₀ ha).mpr hbt, ?_, fun hdj => ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ ha]
    rw [hPm] at hwLo
    nlinarith
  -- The step divides `60060`, hence the target.
  have hd7 : d ≤ 7 := by nlinarith
  have hdvd : d ∣ 60060 := by interval_cases d <;> norm_num
  have hρ (k : ℕ) (hk : d ∣ k) : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ := by
    filter_upwards [h60060] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdvd.trans hn),
      (ZMod.natCast_eq_zero_iff k d).mpr hk, zero_mul]
  -- The ends of the Lev intervals in units of the least member.
  let L (k : ℕ) : ℝ := (k : ℝ) - 2 * j + 2 * j * (b / a) - j * (j + 1) * d * m
  have hL (k : ℕ) : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (t * a) = L k * a := by
    simp only [L, hPm]
    field_simp
    ring
  have hU (k : ℕ) : (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (t * a) =
      (((k : ℝ) - 2 * j) * (b / a) + 2 * j + j * (j + 1) * d * m) * a := by
    simp only [hPm]
    field_simp
    ring
  have hnlo {X : ℝ} (hX : 1 ≤ X * a) : nlo ≤ X := le_of_mul_le_mul_right (hlo.trans hX) ha
  have hnhi {X : ℝ} (hX : X * a ≤ 1) : X ≤ nhi := le_of_mul_le_mul_right (hX.trans hhi) ha
  have h₀ := two_mul_le_firstArity hd j
  have hd₀ : d ∣ firstArity d j := Dvd.intro _ rfl
  by_cases hentry : 1 ≤ L (firstArity d j) * a
  · exact Or.inl (hnlo hentry)
  right
  -- The lower ends rise by `d a ≥ a` per step and pass `1`.
  push Not at hentry
  have hLpos : 0 ≤ L (firstArity d j) * a := by
    rw [← hL]
    have hP0 : 0 ≤ P (t * a) := hm.le
    have h₀' : (2 * j : ℝ) ≤ firstArity d j := by exact_mod_cast h₀
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left hwLo (by positivity : (0 : ℝ) ≤ j + 1),
      mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hab)]
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / a)
  have hstep (i : ℕ) : L (firstArity d j + d * i) * a = L (firstArity d j) * a + d * i * a := by
    simp only [L]
    push_cast
    ring
  obtain ⟨i, -, hlt, hge⟩ := A1.exists_cross (fun i => L (firstArity d j + d * i) * a) N
    (by simpa using hentry) (by
      rw [hstep]
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : 1 ≤ (N : ℝ) * a := by rwa [div_le_iff₀ ha] at hN
      nlinarith)
  have hH : 2 * j ≤ firstArity d j + d * i := by omega
  have hupper := (hlev _ hH (hρ _ (dvd_add hd₀ (dvd_mul_right d i)))).resolve_left (by
    rw [hL]
    exact not_le.mpr hlt)
  rw [hU] at hupper
  refine ⟨i, ?_, hnhi hupper, hnlo ?_⟩
  · refine hnhi (le_trans ?_ hupper)
    have hH' : (2 * j : ℝ) ≤ ((firstArity d j + d * i : ℕ) : ℝ) := by exact_mod_cast hH
    have hb : 1 ≤ b / a := (one_le_div ha).mpr hab
    have hm0 : 0 ≤ m := by rw [hmdef]; positivity
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hH') (sub_nonneg.mpr hb),
      (by positivity : (0 : ℝ) ≤ j * (j + 1) * d * m)]
  · have h := hge
    simp only [show firstArity d j + d * (i + 1) = (firstArity d j + d * i) + d by ring] at h
    convert h using 2
    simp only [L]
    push_cast
    ring

end Erdos361.Row3
