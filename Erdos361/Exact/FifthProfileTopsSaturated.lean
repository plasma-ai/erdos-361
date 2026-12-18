module

public import Erdos361.Exact.FifthProfileTopsFull
import Erdos361.Exact.FifthProfileTopsTiny
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Saturated early prefixes in the fifth-band shifted comparison -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {d : ℕ} {r : ZMod d}

/-- Early mass in a single class gives a full zero class at the same
order or at twice that order. A threefold representation enforces
sparsity in class zero at the original order. -/
theorem fifth_profile_tops_saturated (D : FifthProfileData U S P a s)
    (_hg : FifthGcd U S (4 / 21)) (_ha : a ≤ 5 / 42)
    (hc : Band5ShiftedCase U S d d r) (hd : 16 ≤ d) (ha₀ : a = 0)
    (hrow : ∀ᶠ n in U, WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 3 (n : ZMod d))
    (hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 4 / 21 → ∀ μ z : ZMod d → ℝ,
      LabelProfile U S t d μ z → t / 2 ≤ μ 0) : FifthProfileTwo U S := by
  have hd₀ : 0 < d := by omega
  have hx := hc.fiber.mono fun _ h => h.2.1
  obtain ⟨e, he, hex, htail⟩ := fifth_profile_tops_tiny_double D hd ha₀ hx hsmall
  have hd' := hc.order_lt
  have he₀ : 16 ≤ e := by omega
  exfalso
  apply fifth_profile_tops_full D ha₀ he₀ (by omega) (hex.mono fun _ h => h.1) htail
  intro q hq hqe hlt hmiss c hzero
  have hqd : q ≤ d := by
    have := Nat.le_of_dvd (show 0 < e - q by omega) (Nat.dvd_sub hqe (dvd_refl q))
    omega
  rcases hqd.eq_or_lt with hEq | hq'
  · subst d
    have hz : c = 0 := hzero.resolve_left (by omega)
    subst c
    rcases U.em fun n => 2 * (windowFiber (S n) (leastPositive (S n)) q
        ⌊(4 / 21 : ℝ) * n⌋₊ 0).card ≤ leastPositive (S n) / q with h | h
    · exact h
    have hf := (hc.fiber.and h).mono fun _ h =>
      And.intro h.1.1 (And.intro h.1.2.1 (lt_of_not_ge h.2))
    have hw := eventually_not_wordSum_of_halfFull D.hP (by norm_num) (k := 3) hq (by norm_num) hf
    obtain ⟨_, hm, hn⟩ := (hw.and hrow).exists
    exact (hm (by simpa only [zero_add, sub_zero] using hn)).elim
  · filter_upwards [hc.sparse q hq hq', hex, hmiss] with n hn hx' hm
    exact hn (hqe.trans hx'.1) hm c

/-- A full zero class above a smaller missing order contradicts
the sparsity premise. At the original order the rank bound applies. -/
theorem fifth_profile_tops_saturated_full (D : FifthProfileData U S P a s)
    (_hg : FifthGcd U S (4 / 21)) (_ha : a ≤ 5 / 42)
    (hc : Band5ShiftedCase U S d d r) (hd : 16 ≤ d) (ha₀ : a = 0)
    (hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 4 / 21 → t / d ≤ P t) : FifthProfileTwo U S := by
  obtain ⟨e, he, hed, hex, htail⟩ := fifth_profile_tops_tiny D hd ha₀ hsmall
  have hd' := hc.order_lt
  have hx := hex.mono fun _ h => h.1
  exfalso
  rcases hed.eq_or_lt with rfl | hlt
  · apply fifth_profile_tops_full D ha₀ hd (by omega) hx htail
    intro q hq hqe hlt hmiss c _
    filter_upwards [hc.sparse q hq hlt, hx, hmiss] with n hn hn' hm
    exact hn (hqe.trans hn') hm c
  · have : NeZero e := ⟨he.ne'⟩
    obtain ⟨μ, z, hL⟩ := exists_labelProfile U (S := S) (by norm_num : (0 : ℝ) ≤ 4 / 21) e
    have hzero := labelTail_lowerWidth D.hP.le_atTop hL he le_rfl htail
    have hA : ∀ y ∈ ({0} : Finset (ZMod e)), 0 < μ y := by
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      norm_num at hzero
      linarith
    have hbound := fifth_profile_tops_fiber D ha₀ hx htail hL hA (dvd_refl e) 0 2 (by
      filter_upwards [hc.sparse e he hlt, hex] with n hn hn'
      exact hn hn'.1 hn'.2 0)
    have hsingle : (({0} : Finset (ZMod e)).filter fun r => (r.cast : ZMod e) = 0) = {0} := by
      ext r
      simp
    rw [hsingle, Finset.card_singleton, mul_one] at hbound
    omega

end Erdos361.Reciprocal
