module

public import Erdos361.Exact.OuterProfileData
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Erdos361.Exact.OuterFirstElevenLev
import all Erdos361.Exact.RigidPositive
import Erdos361.Exact.RigidPositiveDouble
import Erdos361.Exact.RigidPositiveTrim

/-!
# Positive minimum scales on the first order-eleven ramp

After trimming, equality in Lev's growth bound forces full limiting
density on a progression of step at most five. Ten copies reach
the omitted target for steps dividing ten, and twelve copies
suffice for the remaining steps.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem outer_first_eleven_positive_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, ∀ i : ℕ, 0 < i → i ≤ 10 → i ∣ n)
    (hc : 1 / 10 < c) (hc' : c < 1 / 9)
    (heq : P c = (2 * c - 1 / 10) / 11) (htrim : 0 < P (min c (2 * a)))
    (hgcd : ∀ᶠ n in U, (prefixMembers (S n) ⌊c * n⌋₊).gcd id = 1)
    (hsup : Tendsto (fun n => (((prefixMembers (S n) ⌊c * n⌋₊).sup id : ℕ) : ℝ) / n) U (𝓝 c))
    (htwo : Tendsto (fun n => (((insert 0 (prefixMembers (S n) ⌊c * n⌋₊)) +
      (insert 0 (prefixMembers (S n) ⌊c * n⌋₊))).card : ℝ) / n) U (𝓝 (3 * P c))) :
    False := by
  let C (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  have hc0 : 0 < c := by linarith
  have hmpos : 0 < P c := by linarith
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  obtain ⟨d, j, ρ, y, b, hd, hj, -, -, -, hpack, -, hy, hw, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc0.le hmpos
  have hb : b = c := by
    refine tendsto_nhds_unique hy (hsup.congr' ?_)
    filter_upwards [hblock] with n h
    have htop : (C n).sup id = y n := le_antisymm
      (Finset.sup_le fun z hz => (Finset.mem_Icc.mp (h.2.2.2.2 hz)).2)
      (Finset.le_sup (f := id) h.1)
    exact congrArg (fun x : ℕ => (x : ℝ) / n) htop
  subst b
  obtain ⟨q, hq, hq₁, hq₂⟩ := positive_double hP hc0 hmpos htrim htwo
  have hfr := Shared.limitingFreiman U C d (P c) (c - a) q (fun n => leastPositive (S n)) y (by
    filter_upwards [hblock] with n h
    exact ⟨h.2.2.2.1, h.1, h.2.2.2.2, h.2.2.1⟩) hd hP.le_atTop hlim hmpos hw hq
  have hunit (h : 2 * a < c) : d = 1 := by
    have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    obtain ⟨n, hb, hg, hn, hlt⟩ :=
      (hblock.and (hgcd.and (hpos.and
        ((hP.scale.const_mul 2).eventually (gt_mem_nhds h))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hbound : leastPositive (S n) + leastPositive (S n) ≤ ⌊c * n⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_add, ← two_mul]
      rw [← mul_div_assoc, div_lt_iff₀ hn'] at hlt
      exact hlt.le
    exact step_one_of_double hb.2.2.2.1
      (fun _ hz => (Finset.mem_Icc.mp (hb.2.2.2.2 hz)).1) hb.2.2.1 hg hbound
  have hwidth := positive_width hmpos (by linarith) hd hj hpack hq₁ hq₂ hfr hunit
  have hhigh : c ≤ 2 * a := by
    by_contra! h
    rw [hunit h, Nat.cast_one, one_mul] at hwidth
    linarith
  have hd₆ : d < 6 := by
    by_contra! h
    have h' : (6 : ℝ) ≤ d := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hmpos.le]
  have hj₁ : j = 1 := by
    rw [← hwidth] at hpack
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h := le_of_mul_le_mul_right hpack hmpos
    have h' := le_of_mul_le_mul_left (show (d : ℝ) * j ≤ d * 1 by simpa using h) hd'
    exact le_antisymm (by exact_mod_cast h') hj
  subst j
  have hcount : ∃ r : ℕ, 2 ≤ r ∧ d ∣ r ∧ (r : ℝ) * a < 1 ∧ 1 < (r : ℝ) * c := by
    by_cases h : d ∣ 10
    · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      refine ⟨10, by decide, h, ?_, ?_⟩
      · push_cast
        linarith [le_mul_of_one_le_left hmpos.le hd']
      · push_cast
        linarith
    have hd' : d = 3 ∨ d = 4 := by
      rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> first | exact False.elim (h (by decide)) | decide
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    refine ⟨12, by decide, ?_, ?_, ?_⟩
    · rcases hd' with rfl | rfl <;> decide
    · push_cast
      linarith [mul_le_mul_of_nonneg_right h3 hmpos.le]
    · push_cast
      linarith
  obtain ⟨r, hr, hdr, hra, hrc⟩ := hcount
  have hhit := hfill r hr 1 1 (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨n, hn, hmiss, hmul⟩ := (hhit.and (hP.omits.and hdiv)).exists
  exact hmiss (hn n (by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hmul d hd (by omega)),
      (ZMod.natCast_eq_zero_iff r d).mpr hdr, zero_mul]) (by simp) (by simp))

/-- On the first order-eleven ramp the minimum must have zero scale. -/
theorem outer_first_eleven_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (D : OuterProfileData U S P a c 9)
    (hm : (2 * c - 1 / 10) / 11 ≤ P c) (ha : 0 < a) : False := by
  have hc : 1 / 10 < c := by
    simpa only [Nat.cast_ofNat, show (9 : ℝ) + 1 = 10 by norm_num] using D.hl
  have hc' : c < 1 / 9 := by simpa using D.hu
  have hdiv : ∀ᶠ n : ℕ in U, ∀ i : ℕ, 0 < i → i ≤ 10 → i ∣ n := D.hd
  obtain ⟨T, b, hT, _, htrim⟩ := positive_trim D.hP ha (by linarith : 0 < c)
    (by linarith : 0 < P c)
  let C (n : ℕ) := prefixMembers (T n) ⌊c * n⌋₊
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P c)) := hT.tendsto c
  obtain ⟨heq, hgcd, hsup, htwo⟩ :=
    outer_first_eleven_lev (S := T) hT.le_atTop hc hc' hm hlim (by
      filter_upwards [hdiv, hT.omits] with n hn hmiss
      exact ⟨hn, hmiss, fun _ hx => Finset.mem_Icc.mpr (mem_prefixMembers.mp hx).1,
        fun _ hx => (mem_prefixMembers.mp hx).2⟩)
  exact outer_first_eleven_positive_trim hT hdiv hc hc' heq htrim hgcd hsup htwo

end Erdos361.Reciprocal
