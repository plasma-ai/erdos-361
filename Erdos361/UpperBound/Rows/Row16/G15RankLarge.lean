module

public import Erdos361.UpperBound.Rows.Row16.G15RankProfile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The analytic G15 rank bound at orders at least 43 -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates.Row16R40Envelope (kernelOK occupancy)

private theorem g15_rank_kernel_large {e f : ℕ} (he : 43 ≤ e) (heodd : Odd e) (hf : 0 < f)
    (hfe : f ∣ e) (hnot : ¬ e / f ∣ 60) :
    7 * (f * (1 + (((e + 1) / 2) / f - 1) / 2)) ≤ 2 * e := by
  by_cases hf₁ : f = 1
  · subst f
    simp only [Nat.div_one, Nat.one_mul]
    omega
  let d := e / f
  let m := (e + 1) / 2
  have hfd : f * d = e := Nat.mul_div_cancel' hfe
  have hde : d ∣ e := ⟨f, by rw [Nat.mul_comm, hfd]⟩
  have hdo : Odd d := Odd.of_dvd_nat heodd hde
  have hd : 0 < d := by
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn, mul_zero] at hfd
    omega
  have hd₇ : 7 ≤ d := by
    by_contra! h
    change ¬ d ∣ 60 at hnot
    interval_cases d <;> exact hnot (by decide)
  obtain ⟨q, hq⟩ := hdo
  have hEq : 2 * ((q + 1) * f) = e + f := by rw [← hfd, hq]; ring
  have hmf : m < (q + 1) * f := by dsimp only [m]; omega
  have hm : m / f ≤ q := by
    have h := (Nat.div_lt_iff_lt_mul hf).mpr hmf
    omega
  have hterm : 7 * (1 + (m / f - 1) / 2) ≤ 2 * d := by omega
  change 7 * (f * (1 + (m / f - 1) / 2)) ≤ 2 * e
  calc
    _ = (7 * (1 + (m / f - 1) / 2)) * f := by ring
    _ ≤ (2 * d) * f := Nat.mul_le_mul_right f hterm
    _ = 2 * e := by rw [Nat.mul_assoc, Nat.mul_comm d f, hfd]

/-- Every eligible two-word kernel at large order yields density at most two sevenths. -/
theorem g15_rank_occupancy_large {e : ℕ} (he : 43 ≤ e) (heodd : Odd e) :
    7 * occupancy e 60 ((e + 1) / 2) 2 ≤ 2 * e := by
  let m := (e + 1) / 2
  let K := (List.range' 1 m).filter (kernelOK e 60)
  let w f := f * (1 + (m / f - 1) / 2)
  have hterm (f : ℕ) (h : f ∈ K) : 7 * w f ≤ 2 * e := by
    obtain ⟨hr, hK⟩ := List.mem_filter.mp h
    obtain ⟨j, _, hEq⟩ := List.mem_range'.mp hr
    have hf : 0 < f := by omega
    rw [kernelOK, Bool.and_eq_true, Bool.not_eq_true'] at hK
    obtain ⟨hd, hno⟩ := hK
    have hdiv : f ∣ e := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hd)
    have hnot : ¬ e / f ∣ 60 := fun hx =>
      Bool.false_ne_true (hno.symm.trans (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hx)))
    exact g15_rank_kernel_large he heodd hf hdiv hnot
  change 7 * (K.foldr (fun f q => max (w f) q) 0) ≤ 2 * e
  revert hterm
  generalize hK : K = L
  clear hK
  induction L with
  | nil => simp
  | cons f L ih =>
    intro hterm
    have hf := hterm f (List.mem_cons_self ..)
    have hL := ih fun g hg => hterm g (List.mem_cons_of_mem _ hg)
    simp only [List.foldr_cons]
    rcases le_total (w f) (L.foldr (fun f q => max (w f) q) 0) with h | h
    · rw [max_eq_right h]
      exact hL
    · rw [max_eq_left h]
      exact hf

/-- At order at least 43, the early two-label cap and the later two-sevenths
occupancy alone put the standing profile strictly below the G15 benchmark. -/
theorem g15_profile_le_rankLarge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 43 ≤ e)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s)) :
    P s < (2 * s - 1 / 6) / 7 := by
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ := g15_exists_labelWidths hP h60 (by omega)
    hs₀ hs₁ hb hC₀ hcard hmiss htail
  let D := 4 * s - 1
  let cap := occupancy e 60 ((e + 1) / 2) 2
  let cut (j : ℕ) := if j = 0 then 0 else s
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hD₀ : 0 ≤ D := by dsimp [D]; linarith only [hs₀]
  have hD₁ : D ≤ s := by dsimp [D]; linarith only [hs₁]
  have hce : (cap : ℝ) ≤ (2 / 7) * e := by
    have hod : Odd e := ⟨C.card, by omega⟩
    have h : (7 : ℝ) * cap ≤ 2 * e := by exact_mod_cast g15_rank_occupancy_large he hod
    linarith only [h]
  have hmono : Monotone cut := by
    intro i j hij
    by_cases hi : i = 0
    · rw [hi]
      by_cases hj : j = 0 <;> simp [cut, hj, hs]
    · have hj : j ≠ 0 := by omega
      simp [cut, hi, hj]
  have hcut : cut 1 = s := by simp [cut]
  have hcut₀ : cut 0 = 0 := by simp [cut]
  have hcap' (j : ℕ) (hj : j < 1) : (V.filter fun r => z r < cut (j + 1)).card ≤ cap := by
    rw [show j = 0 by omega, zero_add, hcut]
    exact hcap 2 s (by decide) (by norm_num)
  have h := width_le_splitRectangles V z cut 1 hD₀ (hcut.symm ▸ hD₁) hmono hcut₀ hz
    (fun _ => cap) 2 hcap' hearly
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, hcut, hcut₀,
    min_eq_left hD₁, min_eq_right hD₀, sub_zero,
    max_eq_right (sub_nonneg.mpr hD₁), zero_sub, max_eq_left (neg_nonpos.mpr hD₀)] at h
  have hlo : ((min cap 2 : ℕ) : ℝ) * D ≤ 2 * D :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hD₀
  have hhi := mul_le_mul_of_nonneg_right hce (sub_nonneg.mpr hD₁)
  have hE : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hPcap : P s ≤ 2 * D / e + 2 * (s - D) / 7 := by
    calc
      P s ≤ (2 * D + (2 * (s - D) / 7) * e) / e := by
        apply (le_div_iff₀ hE).mpr
        rw [mul_comm (P s)]
        linarith only [hmass, h, hlo, hhi,
          show ((2 / 7 : ℝ) * e) * (s - D) = 2 * (s - D) / 7 * e by ring]
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hE.ne']
  have hhead : 2 * D / (e : ℝ) ≤ 2 * D / 43 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (Nat.cast_le.mpr he)
  have hscore : 2 * D / 43 + 2 * (s - D) / 7 < (2 * s - 1 / 6) / 7 := by
    dsimp only [D]
    linarith only [hs₀]
  exact hPcap.trans_lt ((add_le_add hhead le_rfl).trans_lt hscore)

end Erdos361.Row16
