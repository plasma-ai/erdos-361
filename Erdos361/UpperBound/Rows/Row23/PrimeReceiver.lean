module

public import Erdos361.UpperBound.General.SaturatedPrimeReceiver
import Erdos361.Certificates.Row23PrimeCaps.Data
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.Rows.Row23.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The moving-cutoff prime receivers on the Row 23 ramp -/

@[expose] public section

open Filter
open scoped Pointwise BigOperators

namespace Erdos361.Row23

open Shared Certificates Certificates.Cert6C Certificates.Row23PrimeCaps

/-- Below the tail height, increasing the cutoff only weakens a receiver row. -/
private theorem receiverRows_mono_cutoff {e : ℕ} {T Q : List ℕ} {s t lo C zeroBound : ℝ} {m : ℕ → ℝ}
    (hst : s ≤ t) (htC : t ≤ C) (hrows : ReceiverRows e T Q s lo C zeroBound m) :
    ReceiverRows e T Q t lo C zeroBound m := by
  refine ⟨hrows.nonneg, fun r hr => (hrows.cap r hr).trans (sub_le_sub_right hst _), ?_, ?_, ?_, hrows.denseZero⟩
  · intro w h₁ h₈ hQ hT
    have h := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)
    exact (hrows.tail w h₁ h₈ hQ hT).trans (by linarith only [h])
  · intro w h₁ h₈ hQ hb
    have h := hrows.deficit w h₁ h₈ hQ hb
    rw [max_eq_right (sub_nonneg.mpr (hst.trans htC))] at h
    rw [max_eq_right (sub_nonneg.mpr htC)]
    have hmul := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)
    have hmax := max_le_max_left 0 (sub_le_sub_right hmul 1)
    linarith only [h, hmax]
  · intro r w h₂ h₈ hQ hb hr
    let k : ℝ := (r :: w).length
    have h₂' : (2 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast h₂
    have hnormal (x : ℝ) (hx : x ≤ C) :
        k * x - 1 + max 0 (C - x) + max 0 (1 - (k - 1) * x - lo) =
          C + max ((k - 1) * x - 1) (-lo) := by
      rw [max_eq_right (sub_nonneg.mpr hx)]
      calc
        _ = C + (((k - 1) * x - 1) + max 0 (1 - (k - 1) * x - lo)) := by ring
        _ = _ := by
          rw [add_max, add_zero, show (k - 1) * x - 1 + (1 - (k - 1) * x - lo) = -lo by ring]
    have hmax := max_le_max_right (-lo) (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hst (show 0 ≤ k - 1 by linarith only [h₂'])) 1)
    have h := hrows.receiver r w h₂ h₈ hQ hb hr
    change ((r :: w).map m).sum ≤ k * s - 1 + max 0 (C - s) + max 0 (1 - (k - 1) * s - lo) at h
    change ((r :: w).map m).sum ≤ k * t - 1 + max 0 (C - t) + max 0 (1 - (k - 1) * t - lo)
    rw [hnormal s (hst.trans htC)] at h
    rw [hnormal t htC]
    exact h.trans (add_le_add_right hmax C)

/-- The order-eleven and order-thirteen receivers give the stronger uniform bound `1/10`
throughout the ramp. -/
theorem primeCeiling {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)} {T V : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : (5 * s - 1) / 11 < P s)
    (ha₀ : 17 / 2000 ≤ a) (ha₁ : a ≤ 3 / 70) (he : e = 11 ∨ e = 13)
    (hb₀ : b ≠ 0) (hA : 0 ∈ A) (hAB : A ⊆ B)
    (hmiss : b ∉ (A + B) + (A + B)) (hcard : 2 * (A + B).card + 1 = e)
    (hsat : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧
      SaturatedWindowPair (S n) n (leastPositive (S n)) (T n) (V n) e A B)
    (htail : ∀ c ∈ A + B, LabelTail U S e c (23 / 50)) : P s ≤ 1 / 10 := by
  let : Fact e.Prime := ⟨by rcases he with rfl | rfl <;> decide⟩
  have he₀ : 0 < e := (Fact.out : e.Prime).pos
  have hs : (rampCutoff.val : ℝ) = 71 / 168 := by norm_num [rampCutoff, NQ.val, NQ.den]
  have hf : (rampFloor.val : ℝ) = 17 / 2000 := by norm_num [rampFloor, NQ.val, NQ.den]
  have hC : (rampTail.val : ℝ) = 23 / 50 := by norm_num [rampTail, NQ.val, NQ.den]
  have hzero : (0 : ZMod e) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
  have hdvd : ∀ᶠ n in U, e ∣ leastPositive (S n) := hsat.mono fun _ hn => hn.2.orderDvd
  have hzeroCap {μ lam : ZMod e → ℝ} (hL : LabelProfile U S s e μ lam) :
      μ 0 ≤ (rampZero e).val := by
    obtain ⟨_, _, h₁₁, h₁₃⟩ := conductors_excluded hP h420 hs₀ hs₁ hex
    have hbound {C : ℝ} (hNoTail : ¬ LabelTail U S e 0 C) := denseZeroClass_labelMass_le hP he₀
      (by linarith only [hs₀]) (by linarith only [ha₁, hs₀]) hdvd hL hNoTail
    rcases he with rfl | rfl
    · exact (hbound h₁₁).trans (max_le
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₁])
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₁, ha₀]))
    · exact (hbound h₁₃).trans (max_le
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₁])
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₁, ha₀]))
  obtain ⟨D, Q, m, hD, hQ, hrows, hsum⟩ := exists_primeReceiverRows
    (s := s) (lo := rampFloor.val) (C := rampTail.val) (zeroBound := (rampZero e).val)
    hP (by linarith only [hs₀]) (by linarith only [hs₁]) (by rwa [hf])
    (by linarith only [ha₁, hs₀]) (by rw [hC]; norm_num) (by rw [hC]; linarith only [hs₁])
    hb₀ (hsat.mono fun _ hn => hn.1) hzero hcard hmiss (fun c hc => by rw [hC]; exact htail c hc)
    (fun hL => hzeroCap hL)
  have hrows' := receiverRows_mono_cutoff (show s ≤ (rampCutoff.val : ℝ) by rwa [hs])
    (show (rampCutoff.val : ℝ) ≤ rampTail.val by rw [hs, hC]; norm_num) hrows
  have hbound : ∑ r ∈ insert 0 Q, m r ≤ (e : ℝ) * rampBound.val := by
    rcases he with rfl | rfl
    · exact Cert6C.bound_of_tableAt (by decide) (by decide) rampTable11_ok hD hQ hrows'
    · exact Cert6C.bound_of_tableAt (by decide) (by decide) rampTable13_ok hD hQ hrows'
  have hQ₀ : 0 ∉ Q := fun h => (Finset.mem_filter.mp (hQ h)).2.1 rfl
  rw [Finset.sum_insert hQ₀, hsum] at hbound
  exact (le_of_mul_le_mul_left hbound (Nat.cast_pos.mpr he₀)).trans (by norm_num [rampBound, NQ.val, NQ.den])

end Erdos361.Row23
