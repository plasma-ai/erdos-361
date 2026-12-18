module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # The high part of the short-prefix range -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row10

/-- The dividing cutoff of the short-prefix argument. -/
noncomputable def shortCutoff (c : ℝ) : ℝ := min (1 / 8) (1 / 2 - c)

/-- The mass allowed above the dividing cutoff. -/
noncomputable def shortHighCap (c : ℝ) : ℝ := max (1 / 12) ((4 * c - 1) / 6)

/-- The geometric inequalities for the high part, on the two sides of the kink at `3/8`. -/
private theorem shortHigh_gates {c : ℝ} (hch : c ≤ 9 / 22) :
    0 < shortCutoff c ∧ 0 < shortHighCap c ∧ c - shortCutoff c ≤ 3 * shortHighCap c ∧
      1 ≤ 4 * shortCutoff c + 6 * shortHighCap c ∧ 4 * c - 6 * shortHighCap c ≤ 1 ∧
      4 * c - 8 * shortHighCap c < 1 ∧ 3 * c - 3 * shortHighCap c < 1 ∧
      shortCutoff c < 2 * shortHighCap c := by
  unfold shortCutoff shortHighCap
  by_cases hc : c ≤ 3 / 8
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    exact ⟨by norm_num, by norm_num, by linarith, by norm_num, by linarith,
      by linarith, by linarith, by norm_num⟩
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- Membership in a repeated sum of elements of a submonoid implies membership in it. -/
private theorem mem_of_nsmul_block {S : AddSubmonoid ℕ} {B : Finset ℕ} {h z : ℕ}
    (hB : ∀ x ∈ B, x ∈ S) (hz : z ∈ h • B) : z ∈ S := by
  obtain ⟨xs, _, hxs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp hz
  exact S.list_sum_mem fun x hx => hB x (hxs x hx)

/-- A block above the dividing cutoff cannot exceed the high-part cap. The triple interval can
be padded by a smaller positive member when one is available. Otherwise the excess over `c/4`
makes the triple and quadruple intervals overlap. -/
theorem shortHigh_mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {X : ℕ → Finset ℕ} {lo hi : ℕ → ℕ} {a b c m : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (homit : ∀ᶠ n in U, n ∉ S n)
    (h6 : ∀ᶠ n in U, 6 ∣ n) (hch : c ≤ 9 / 22)
    (hX : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) ∧
      ∀ z ∈ X n, z ∈ S n)
    (hlo : Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 a))
    (hhi : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 b))
    (hm : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 m))
    (ha : shortCutoff c ≤ a) (hb : 1 / 3 < b) (hbc : b ≤ c)
    (hsmall : (∀ᶠ n in U, ∃ x : ℕ, 0 < x ∧ x ∈ S n ∧ (x : ℝ) ≤ shortCutoff c * n) ∨
      c / 4 < m) : m ≤ shortHighCap c := by
  by_contra! hmH
  obtain ⟨hA0, hH0, hspan, hl2, hu2, hlFour, hlThree, hwidth⟩ := shortHigh_gates hch
  have hm0 : 0 < m := hH0.trans hmH
  have hw : Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    apply (hhi.sub hlo).congr'
    filter_upwards [hX] with n hn
    have hnle := (Finset.mem_Icc.mp (hn.2.2.1 hn.1)).2
    simp [Nat.cast_sub hnle, sub_div]
  obtain ⟨d, k, ρ, hd, hk, _, _, _, hpack, hspan', hfill, hends⟩ :=
    Shared.levLimitingBlock U X lo hi m a (b - a) hU
      (hX.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) hm hm0 hlo hw
  have hprod : d * k ≤ 2 := by
    by_contra! h
    have hr : (3 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hr hm0.le
    linarith [hpack]
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d (by omega : 0 < k)).trans hprod
  have hk2 : k ≤ 2 := (Nat.le_mul_of_pos_left k (by omega : 0 < d)).trans hprod
  let L (h n : ℕ) := h * lo n + d * levEndpoint ((hi n - lo n) / d) (X n).card
  let Z (h n : ℕ) : ℝ := (h * hi n : ℕ) - d * (levEndpoint ((hi n - lo n) / d) (X n).card : ℝ)
  let ell (d k h : ℕ) : ℝ := h * a + 2 * k * (b - a) - k * (k + 1) * d * m
  let top (d k h : ℕ) : ℝ := h * a + (h - 2 * (k : ℝ)) * (b - a) + k * (k + 1) * d * m
  have hL (h : ℕ) : Tendsto (fun n => (L h n : ℝ) / n) U (𝓝 (ell d k h)) := (hends h).1
  have hZ (h : ℕ) : Tendsto (fun n => Z h n / n) U (𝓝 (top d k h)) := by
    simpa only [Z, Nat.cast_mul, sub_div] using (hends h).2
  have hmem (h : ℕ) (hh : 2 * k ≤ h) : ∀ᶠ n in U, ∀ z : ℕ,
      (z : ZMod d) = h * ρ → L h n ≤ z → (z : ℝ) ≤ Z h n → z ∈ S n := by
    filter_upwards [hfill h hh, hX] with n hfn hXn
    intro z hz hzlo hzhi
    apply mem_of_nsmul_block hXn.2.2.2
    apply hfn z hz hzlo
    unfold Z at hzhi
    exact_mod_cast (show (z : ℝ) + d * (levEndpoint ((hi n - lo n) / d) (X n).card : ℝ) ≤
      ((h * hi n : ℕ) : ℝ) by linarith)
  have hitFour (hcast : ∀ᶠ n : ℕ in U, (n : ZMod d) = (4 : ℕ) * ρ)
      (hbelow : ell d k 4 < 1) (habove : 1 < top d k 4) : False := by
    have hhit := Shared.strictStraddle U S d (fun n => L 4 n) (Z 4) (ell d k 4) (top d k 4)
      hU (hL 4) (hZ 4) hbelow habove (by
        filter_upwards [hmem 4 (by omega), hcast] with n hmn hcn
        intro z hzl hzh hzn
        exact hmn z (hzn.trans hcn) (by exact_mod_cast hzl) hzh)
    exact (hhit.and homit).exists.elim fun _ h => h.2 h.1
  interval_cases d
  · have hcast : ∀ᶠ n : ℕ in U, (n : ZMod 1) = (4 : ℕ) * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    interval_cases k
    · norm_num at hspan' hpack
      have h4 : 1 < top 1 1 4 := by dsimp [top]; norm_num; linarith
      have h3 : ell 1 1 3 < 1 := by dsimp [ell]; norm_num; linarith
      have hpos := hU (eventually_gt_atTop 0)
      have hlo3 := (hL 3).eventually (gt_mem_nhds h3)
      have hhi4 := (hZ 4).eventually (lt_mem_nhds h4)
      rcases hsmall with hshort | hmass
      · have hwide : shortCutoff c < top 1 1 3 - ell 1 1 3 := by
          dsimp [ell, top]; norm_num; linarith
        have hw := ((hZ 3).sub (hL 3)).eventually (lt_mem_nhds hwide)
        have hhit : ∀ᶠ n in U, n ∈ S n := by
          filter_upwards [hmem 3 (by decide), hlo3, hw, hshort, hpos] with n hmn hln hwn hsn hn
          obtain ⟨x, hx, hxS, hxn⟩ := hsn
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          have hln' : L 3 n ≤ n := by
            change (L 3 n : ℝ) / n < 1 at hln
            rw [div_lt_iff₀ hn', one_mul] at hln
            exact_mod_cast hln.le
          change shortCutoff c < Z 3 n / n - (L 3 n : ℝ) / n at hwn
          rw [← sub_div, lt_div_iff₀ hn'] at hwn
          let z := L 3 n + (n - L 3 n) % x
          have hzn : z ≤ n := by
            dsimp [z]
            have := Nat.mod_le (n - L 3 n) x
            omega
          have hzx : (z : ZMod x) = n := by
            apply (ZMod.natCast_eq_natCast_iff' z n x).mpr
            have heq := (Nat.mod_modEq (n - L 3 n) x).add_left (L 3 n)
            rwa [Nat.add_sub_cancel' hln'] at heq
          have hzZ : (z : ℝ) ≤ Z 3 n := by
            have hzx' : z ≤ L 3 n + x := by
              dsimp [z]
              have := Nat.mod_lt (n - L 3 n) hx
              omega
            have hzR : (z : ℝ) ≤ (L 3 n : ℝ) + x := by exact_mod_cast hzx'
            linarith
          exact Shared.padding (S n) x z n hxS
            (hmn z (Subsingleton.elim _ _) (Nat.le_add_right _ _) hzZ) hzn hzx.symm
        exact (hhit.and homit).exists.elim fun _ h => h.2 h.1
      · have hoverlap : ell 1 1 4 < top 1 1 3 := by
          dsimp [ell, top]; norm_num; linarith
        have hhit : ∀ᶠ n in U, n ∈ S n := by
          filter_upwards [hmem 3 (by decide), hmem 4 (by decide), hlo3, hhi4,
            (hL 4).eventually_lt (hZ 3) hoverlap, hpos] with n h3n h4n hln hhn hon hn
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          change (L 3 n : ℝ) / n < 1 at hln
          change 1 < Z 4 n / n at hhn
          change (L 4 n : ℝ) / n < Z 3 n / n at hon
          rw [div_lt_iff₀ hn', one_mul] at hln
          rw [lt_div_iff₀ hn', one_mul] at hhn
          rw [div_lt_div_iff_of_pos_right hn'] at hon
          by_cases hn3 : (n : ℝ) ≤ Z 3 n
          · exact h3n n (Subsingleton.elim _ _) (by exact_mod_cast hln.le) hn3
          · exact h4n n (Subsingleton.elim _ _) (by exact_mod_cast (show (L 4 n : ℝ) ≤ n by
              linarith)) hhn.le
        exact (hhit.and homit).exists.elim fun _ h => h.2 h.1
    · apply hitFour hcast <;> dsimp [ell, top] <;> norm_num <;> linarith
  · have hk1 : k = 1 := by omega
    subst k
    have hcast : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (4 : ℕ) * ρ := by
      filter_upwards [h6] with n hn
      have hdvd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 6) hn
      have hf : ((4 : ℕ) : ZMod 2) = 0 := by decide
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr hdvd, hf, zero_mul]
    norm_num at hpack hspan'
    apply hitFour hcast <;> dsimp [ell, top] <;> norm_num <;> linarith

end Erdos361.Row10
