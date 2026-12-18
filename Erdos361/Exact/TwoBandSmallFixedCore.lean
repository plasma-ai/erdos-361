module

public import Erdos361.UpperBound.Rows.T6.Order50Widths
public import Erdos361.UpperBound.Rows.T6.ProfileMass
public import Erdos361.UpperBound.Anchors.A15.TripledTailLimits

import Erdos361.Certificates.T6Order50.Bound
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public import Erdos361.UpperBound.Rows.Row2.TripledCore
import all Erdos361.UpperBound.Rows.T6.Order50Profile

/-! # Tripled core reductions including equality at the benchmark -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.T6

open Erdos361.Certificates.T6Order50
open Erdos361.A15 Shared

theorem order50_profile_cap_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : (minimum : ℝ) ≤ a) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hquot : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) 50 (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) 50 (T n) (V n))
    (hex : 3 / 56 ≤ P (cutoff : ℝ)) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num [minimum] : 0 < (minimum : ℝ)).trans_le ha
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha₀
  obtain ⟨b, X, Y, hX₀, hY₀, hmiss, -, hforms⟩ := exists_fixed_tripled_labels (hquot.mono fun _ hn => hn.1)
  let Q := X + Y
  have hQ₀ : (0 : ZMod 50) ∈ Q := Finset.mem_add.mpr ⟨0, hX₀, 0, hY₀, by simp⟩
  have hfixed : ∀ᶠ n : ℕ in U, 0 < x n ∧ 50 ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 50) = X ∧
      (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod 50) = Y := by
    filter_upwards [hforms, hclass] with n hn hclassₙ
    exact ⟨hclassₙ.2, hn.1, hn.2.2⟩
  obtain ⟨n, hn, hnquot, hclassₙ⟩ := (hforms.and (hquot.and hclass)).exists
  have hcard : Q.card = 17 ∧ X.card + Y.card = 18 := by
    have h := hnquot.2
    unfold SaturatedTripledRanks at h
    rw [hn.2.2.1, hn.2.2.2] at h
    rcases h with h | ⟨-, -, -, -, hc, hr⟩
    · omega
    · exact ⟨hc, by omega⟩
  have hmissₙ : (n : ZMod 50) ∉ Q + Q + Q := by rw [hn.2.1]; exact hmiss
  obtain ⟨v, core, hv, hvbₙ, hc, hcore⟩ := order50_cover_actual hclassₙ.1 hQ₀ hcard.1 hmissₙ
  let m := v.val
  have hm : (m : ZMod 50) = v := ZMod.natCast_zmod_val v
  have hmu : IsUnit (m : ZMod 50) := by rwa [hm]
  have hvb : v * b = 10 := hn.2.1 ▸ hvbₙ
  have hbn : ∀ᶠ n : ℕ in U, (m : ZMod 50) * (n : ZMod 50) = 10 := by
    filter_upwards [hforms] with n hn
    rwa [hm, hn.2.1]
  obtain ⟨hs₁, hs₂, hs₃⟩ := list_pow_membership hcore
  have h₀core : 0 ∈ core := by
    apply List.mem_toFinset.mp
    rw [hcore]
    exact Finset.mem_image.mpr ⟨0, hQ₀, by simp⟩
  have hzero : 0 ∈ sums core core := (mem_sums_iff (fun r hr => (hs₁ r hr).1)
    (fun r hr => (hs₁ r hr).1)).mpr ⟨by decide, 0, h₀core, 0, h₀core, rfl⟩
  have hsum : (X.card : ℝ) + Y.card = 18 := by exact_mod_cast hcard.2
  have himage (k : ℕ) (hk : 0 < k) {j : ℕ} {r : ZMod 50}
      (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) (hj : v * r = (j : ZMod 50)) :
      ProfileTail U S (m : ZMod 50) (j : ZMod 50) (k * (firstHeight : ℝ)) := by
    have hrank : (X.card : ℝ) + Y.card - 1 ≤ (179 / 500 : ℝ) * 50 := by linarith only [hsum]
    have hwidth : 1 ≤ (2 : ℝ) * k * (1 - ((X.card : ℝ) + Y.card - (179 / 500 : ℝ) * 50)) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [hsum]
      norm_num
      linarith
    have htail := (repeated_core_profile_tails (by decide : 0 < 50) hx hP.le_atTop
      hT hV hzT hzV hfixed hrank hviol hk hr).2 hwidth
    have hheight : t + u - (2 - ((X.card : ℝ) + Y.card - (179 / 500 : ℝ) * 50)) * a ≤ (firstHeight : ℝ) := by
      rw [hsum]
      norm_num [firstHeight, minimum] at ha ⊢
      linarith only [ha, hbudget]
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hlim
    apply hn z
    · rw [one_mul]
      apply hv.mul_left_cancel
      rwa [← hj, hm] at hz
    · have hmul := mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg (α := ℝ) k)
      have hh := mul_le_mul_of_nonneg_right (add_le_add_left hmul ε) (Nat.cast_nonneg n)
      exact hh.trans hlim
  have htails (r : ℕ) (_ : r < 50) (hr : r ∈ core ∨ r ∈ sums core core ∨ r ∈ sums core (sums core core)) :
      ProfileTail U S (m : ZMod 50) (r : ZMod 50)
        (tailHeight core (sums core core) (sums core (sums core core)) r : ℝ) := by
    by_cases h₁ : r ∈ core
    · obtain ⟨_, p, hp, hpr⟩ := hs₁ r h₁
      have hp' : p ∈ sumFinset (fun _ : Fin 1 => X + Y) := by
        change p ∈ 0 + (X + Y)
        simpa only [zero_add, Q] using hp
      simpa only [tailHeight, List.contains_iff_mem.mpr h₁, ite_true, Nat.cast_one, one_mul] using
        himage 1 (by decide) hp' hpr
    have h₁' : core.contains r = false := Bool.eq_false_iff.mpr fun h => h₁ (List.contains_iff_mem.mp h)
    by_cases h₂ : r ∈ sums core core
    · obtain ⟨_, p, hp, hpr⟩ := hs₂ r h₂
      have hp' : p ∈ sumFinset (fun _ : Fin 2 => X + Y) := by
        change p ∈ 0 + (X + Y) + (X + Y)
        simpa only [zero_add, Q] using hp
      simpa only [tailHeight, h₁', Bool.false_eq_true, ite_false, List.contains_iff_mem.mpr h₂,
        ite_true, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using
        himage 2 (by decide) hp' hpr
    have h₂' : (sums core core).contains r = false := Bool.eq_false_iff.mpr fun h => h₂ (List.contains_iff_mem.mp h)
    obtain ⟨_, p, hp, hpr⟩ := hs₃ r (hr.resolve_left h₁ |>.resolve_left h₂)
    have hp' : p ∈ sumFinset (fun _ : Fin 3 => X + Y) := by
      change p ∈ 0 + (X + Y) + (X + Y) + (X + Y)
      simpa only [zero_add, Q] using hp
    simpa only [tailHeight, h₁', h₂', Bool.false_eq_true, ite_false, List.contains_iff_mem.mpr (hr.resolve_left h₁ |>.resolve_left h₂),
      ite_true, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using
      himage 3 (by decide) hp' hpr
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP cutoff_nonneg (by decide : 0 < 50) hmu
  let w (r : ℕ) := if r = 0 ∨ r ∈ E then D.mass r else 0
  have hwidth : WidthsHold core w := order50_widthsHold_of_tails D hP hmu ha hbn hzero htails
  have hmass := normalized_width_lt_benchmark hc hwidth
  have hsub : insert 0 E ⊆ Finset.range 50 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum_mass : ∑ r ∈ Finset.range 50, w r = 50 * P cutoff := by
    calc
      _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hsub fun r _ hr =>
        ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r := Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := D.total.symm
  rw [hsum_mass] at hmass
  linarith

end Erdos361.T6


namespace Erdos361.Row2

open A15 Shared

/-- A physical comparison on every fixed core for this order rules out a
violation in the actual quotient. -/
theorem profile_cap_of_tripled_core_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} {e : ℕ} (he : 0 < e) (he' : e ∈ deepTripledOrders)
    (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n))
    (hex : bound ≤ P cutoff)
    (hcore : ∀ {C : Finset (ZMod e)} {b : ZMod e}, C.card = (e + 1) / 3 → 0 ∈ C →
      b ∉ C + C + C → Aperiodic (C + C + C) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
        ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ)) →
      (∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
        ProfileTail U S (1 : ZMod e) r ((k : ℝ) * (87 / 250))) → P cutoff < bound) :
    windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num [shortEnd] : 0 < shortEnd).trans_le ha
  have hx := minimumPeriod hP hmin ha₀
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ := exists_fixed_tripled_labels (hQ.mono fun _ h => h.1)
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hQ.and hlabels).exists
  have hranks := hn.2
  dsimp only [SaturatedTripledRanks] at hranks
  rw [hXn, hYn] at hranks
  obtain ⟨hcard, hslots⟩ : (X + Y).card = (e + 1) / 3 ∧ X.card + Y.card = (e + 1) / 3 + 1 := by
    rcases hranks with h8 | ⟨-, -, -, -, hcard, hslot⟩
    · subst e
      simp [deepTripledOrders] at he'
    · exact ⟨hcard, hslot.trans (congrArg (· + 1) hcard)⟩
  have hz : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  have hfixed : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = X ∧
      (rowResidues (S n) (leastPositive (S n)) (V n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Y :=
    (hmin.and hlabels).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hUpper : a ≤ (1 - 3 * Row20.anchor) / 2 := haU.trans (by norm_num [highStart, Row20.anchor])
  have hraw (k : ℕ) (hk : 0 < k) (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ) :=
    tripled_profile_tail_at_height he he' hx hP.le_atTop ha hUpper hbudget hT hV hzT hzV hfixed hslots hviol hk hr
  have hsmall : (X.card : ℝ) + Y.card - 1 ≤ (179 / 500 : ℝ) * e := by
    have hf : ((1 : ℚ) : ℝ) ≤ (tripledFiberRate e : ℝ) := Rat.cast_le.mpr (by exact_mod_cast (tripledHeight_bounds he').1)
    have hsize : (X.card : ℝ) + Y.card = (((e + 1) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hslots
    simp only [tripledFiberRate, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] at hf
    linarith only [hf, hsize]
  have hrough (k : ℕ) (hk : 0 < k) (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod e) r ((k : ℝ) * (87 / 250)) := by
    apply (repeated_core_profile_tails he hx hP.le_atTop hT hV hzT hzV hfixed hsmall hviol hk hr).1.transport _
      (fun _ h => h)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    norm_num [highStart] at haU
    linarith only [haU, hbudget]
  exact hex.not_gt (hcore hcard hz hmiss haper (hlabels.mono fun _ h => h.2.1) hraw hrough)

end Erdos361.Row2
