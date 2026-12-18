module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A7.Projection
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.LargeLimit
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Anchor A7 between one third and three eighths of the cutoff

Projecting the prefix modulo `2x` keeps its mass, since the profile vanishes below `s - 2a ≤ a`.
An unbounded quotient order leaves mass at most `2a/3`. A fixed order `e ≥ 4` other than five
charges each of at most `(e + 1)/3` labels its width `s - a`, and order five pairs the double
sumset of its nonzero class. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A7

/-- **Anchor A7 for `s/3 ≤ a ≤ 3s/8`.** On multiples of six with `2/5 ≤ s ≤ 5/12`, a standing
profile whose scale lies between a third and three eighths of the cutoff has `P(s) ≤ s/4`. -/
theorem profile_le_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 2 / 5 ≤ s) (hs1 : s ≤ 5 / 12) (ha0 : s / 3 ≤ a) (ha1 : a ≤ 3 * s / 8) :
    P s ≤ s / 4 := by
  by_contra! hex
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊s * n⌋₊
  let N (n : ℕ) := semigroupPrefixCard (S n) (E n)
  let Q (n : ℕ) := (rowResidues (S n) (2 * x n) (E n)).card
  have hs : 0 ≤ s := by linarith
  have hapos : 0 < a := by linarith
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hxS := (leastPositive_actualPeriod hP hapos).mem
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P s)) := hP.tendsto s
  have hzero : ∀ c : ℝ, Tendsto (fun m : ℕ => c / m) U (𝓝 0) := fun c =>
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hP.le_atTop
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) U (𝓝 1) := tendsto_const_nhds
  -- The projection modulo `2x` keeps the mass, since the profile vanishes below `s - 2a ≤ a`.
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 (P s)) := by
    have hperiod : IsActualPeriod U S (fun n => 2 * x n) (2 * a) := by
      refine ⟨hxS.mono fun n hn => ?_, ?_, by linarith⟩
      · have hn' : x n ∈ S n := hn
        change 2 * x n ∈ S n
        rw [two_mul]
        exact (S n).add_mem hn' hn'
      · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.const_mul 2
    have h := Shared.projectedPrefixLimit U S P (fun n => 2 * x n) (2 * a) hP.toIsProfile hperiod
      E s hE
    have h0 := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
      (s - 2 * a) (by linarith)
    simpa only [windowMass, h0, sub_zero] using h
  have hNx : ∀ᶠ n in U, x n ≤ E n := by
    filter_upwards [hN.eventually (lt_mem_nhds (show 0 < P s by linarith))] with n hn
    have hmass : 0 < (N n : ℝ) := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    exact (Shared.leastPositive_le_of_semigroupPrefixCard_pos (Nat.cast_pos.mp hmass)).2
  have hbudget := ((hE.const_mul 3).sub (hx.const_mul 2)).eventually
    (gt_mem_nhds (show 3 * s - 2 * a < 1 by linarith))
  have h2E := (hE.const_mul 2).eventually (gt_mem_nhds (show 2 * s < 1 by linarith))
  let Good (n : ℕ) := 0 < x n ∧ x n ≤ E n ∧ 3 * E n < n + 2 * x n ∧ 2 * E n ≤ n ∧ n ∉ S n ∧
    x n ∈ S n
  have hgood : ∀ᶠ n in U, Good n := by
    filter_upwards [hNx, hbudget, h2E, hpos, hP.omits, hS, hxS] with n hn₀ hn₁ hn₂ hn₃ hskip hnS hxn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₃
    have hb : 3 * E n < n + 2 * x n := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_lt_iff₀ hn', one_mul] at hn₁
      exact_mod_cast (show 3 * (E n : ℝ) < n + 2 * x n by linarith)
    have h2 : 2 * E n ≤ n := by
      rw [mul_div_assoc', div_lt_iff₀ hn', one_mul] at hn₂
      exact_mod_cast hn₂.le
    exact ⟨hnS.2, hn₀, hb, h2, hskip, hxn⟩
  have hchoice (n : ℕ) : ∃ e : ℕ, Good n → 0 < e ∧ ¬ e ∣ n ∧
      3 * e * Q n ≤ 2 * (e + 1) * x n ∧ N n * e ≤ ((e + 1) / 3) * (E n - x n + e) ∧
      (e = 5 → 20 * N n + min (2 * x n) (n - 2 * E n) ≤
        4 * (E n - x n + 5) + max (2 * E n) (n - 2 * x n) + 15) := by
    by_cases hn : Good n
    · obtain ⟨hx0, hxE, hb, h2, hmiss, hxn⟩ := hn
      obtain ⟨e, he, hex, hen, hC0, hCmiss, hC3, hcap⟩ := triple_projection hxn hx0 hmiss hb
      have hphys := prefix_card_mul_le (S := S n) (E := E n) he hex
      refine ⟨e, fun _ => ⟨he, hen, ?_, ?_, ?_⟩⟩
      · calc 3 * e * Q n = 3 * (Q n * e) := by ring
          _ ≤ 3 * ((Row13.largeSupport (S n) (2 * x n) (E n) e).card * (2 * x n)) :=
            Nat.mul_le_mul_left 3 hcap
          _ = (3 * (Row13.largeSupport (S n) (2 * x n) (E n) e).card) * (2 * x n) := by ring
          _ ≤ (e + 1) * (2 * x n) := Nat.mul_le_mul_right _ hC3
          _ = 2 * (e + 1) * x n := by ring
      · exact hphys.trans (Nat.mul_le_mul_right _ (by omega))
      · rintro rfl
        exact orderFive_bound hmiss hxE h2 _ (fun z hz => mem_largeSupport hex
          (mem_prefixMembers.mp hz).2 (mem_prefixMembers.mp hz).1.2) hC0 (by omega) hCmiss
    · exact ⟨0, fun h => (hn h).elim⟩
  choose e he using hchoice
  have hrows := hgood.mono he
  rcases Row13.eventually_const_or_tendsto_atTop U e with ⟨k, hk⟩ | hUnbounded
  · obtain ⟨n, hn, hconst, hsix⟩ := (hrows.and (hk.and hS)).exists
    rw [hconst] at hn
    have hk0 : 0 < k := hn.1
    have hk4 : 4 ≤ k := by
      by_contra! h
      have hnk := hn.2.1
      have h6 := hsix.1
      interval_cases k <;> omega
    by_cases h5 : k = 5
    · subst h5
      have hfin : ∀ᶠ n in U, 20 * ((N n : ℝ) / n) + min (2 * ((x n : ℝ) / n)) (1 - 2 * ((E n : ℝ) / n)) ≤
          4 * ((E n : ℝ) / n - (x n : ℝ) / n + (5 : ℝ) / n) +
            max (2 * ((E n : ℝ) / n)) (1 - 2 * ((x n : ℝ) / n)) + (15 : ℝ) / n := by
        filter_upwards [hrows, hk, hgood, hpos] with n hn hkn hgn hn0
        rw [hkn] at hn
        obtain ⟨-, hxE, -, h2, -, -⟩ := hgn
        have hb := hn.2.2.2.2 rfl
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hreal : (20 * (N n : ℝ) + min (2 * (x n : ℝ)) ((n : ℝ) - 2 * (E n : ℝ))) ≤
            (4 * ((E n : ℝ) - x n + 5) + max (2 * (E n : ℝ)) ((n : ℝ) - 2 * (x n : ℝ)) + 15) := by
          have h' : ((20 * N n + min (2 * x n) (n - 2 * E n) : ℕ) : ℝ) ≤
              ((4 * (E n - x n + 5) + max (2 * E n) (n - 2 * x n) + 15 : ℕ) : ℝ) := by
            exact_mod_cast hb
          push_cast [Nat.cast_sub h2, Nat.cast_sub hxE, Nat.cast_sub (show 2 * x n ≤ n by omega)]
            at h'
          exact h'
        have hl : 20 * ((N n : ℝ) / n) + min (2 * ((x n : ℝ) / n)) (1 - 2 * ((E n : ℝ) / n)) =
            (20 * (N n : ℝ) + min (2 * (x n : ℝ)) ((n : ℝ) - 2 * (E n : ℝ))) / n := by
          rw [eq_div_iff hn'.ne', add_mul, min_mul_of_nonneg _ _ hn'.le]
          congr 1
          · field_simp
          · congr 1
            · field_simp
            · field_simp
        have hr : 4 * ((E n : ℝ) / n - (x n : ℝ) / n + (5 : ℝ) / n) +
            max (2 * ((E n : ℝ) / n)) (1 - 2 * ((x n : ℝ) / n)) + (15 : ℝ) / n =
            (4 * ((E n : ℝ) - x n + 5) + max (2 * (E n : ℝ)) ((n : ℝ) - 2 * (x n : ℝ)) + 15) / n := by
          rw [eq_div_iff hn'.ne', add_mul, add_mul, max_mul_of_nonneg _ _ hn'.le]
          congr 1
          · congr 1
            · field_simp
            · congr 1
              · field_simp
              · field_simp
          · field_simp
        rw [hl, hr]
        exact div_le_div_of_nonneg_right hreal hn'.le
      have hL := (hN.const_mul 20).add ((hx.const_mul 2).min (hone.sub (hE.const_mul 2)))
      have hR := ((((hE.sub hx).add (hzero 5)).const_mul 4).add
        ((hE.const_mul 2).max (hone.sub (hx.const_mul 2)))).add (hzero 15)
      have hlim := le_of_tendsto_of_tendsto hL hR hfin
      simp only [add_zero] at hlim
      rcases min_cases (2 * a) (1 - 2 * s) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases max_cases (2 * s) (1 - 2 * a) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith
    · have hF : 8 * ((k + 1) / 3) ≤ 3 * k := by omega
      have hF' : (8 : ℝ) * (((k + 1) / 3 : ℕ) : ℝ) ≤ 3 * k := by exact_mod_cast hF
      have hE' : Tendsto (fun n => (E n : ℝ) / n - (x n : ℝ) / n + (k : ℝ) / n) U (𝓝 (s - a)) := by
        simpa only [add_zero] using (hE.sub hx).add (hzero k)
      have hlim := le_of_tendsto_of_tendsto (hN.const_mul (k : ℝ))
        (hE'.const_mul (((k + 1) / 3 : ℕ) : ℝ)) (by
          filter_upwards [hrows, hk, hgood] with n hn hkn hgn
          rw [hkn] at hn
          have hxE := hgn.2.1
          have hv := hn.2.2.2.1
          rw [← sub_div, ← add_div, mul_div_assoc', mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
          rw [← Nat.cast_sub hxE, ← Nat.cast_add]
          exact_mod_cast (by simpa only [Nat.mul_comm] using hv :
            k * N n ≤ (k + 1) / 3 * (E n - x n + k)))
      have hsa : 0 ≤ s - a := by linarith
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
      have h₁ := mul_le_mul_of_nonneg_right hF' hsa
      have h₂ := mul_le_mul_of_nonneg_left (show s - a ≤ 2 * s / 3 by linarith) hkR.le
      have h₃ := mul_pos hkR (show 0 < 4 * P s - s by linarith)
      nlinarith
  · have hu := Row13.mass_le_of_unbounded_index (L := 2) hP.le_atTop hQ hx hUnbounded
      (hrows.mono fun n hn => ⟨hn.1, by exact_mod_cast hn.2.2.1⟩)
    linarith

end Erdos361.A7
