module

public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.UpperBound.Outer.LowBands.Band5Dividing
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicEight
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicEleven
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicHighPhysical
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicNine
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicNineSparse
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicThirteen
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicTwelve
import Mathlib.Tactic.NormNum

/-! # The proper shifted quotients in band five -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense (Support)

/-- **Proper Band 5 quotient.** Minimality gives half-full bounds at smaller missing
orders. At a dividing order an actual majority gives a shifted comparison on the same
aperiodic support. -/
theorem band5_periodic_shiftedCase_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 5 / 42)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) {d e : ℕ} {r : ZMod d}
    (hcase : Band5ShiftedCase U S d e r) (hlt : e < d) : P (4 / 21) ≤ 1 / 42 := by
  have hau : a ≤ 4 / 21 := ha.trans (by norm_num)
  have hx := hcase.fiber.mono fun _ h => h.1
  have hmiss := hcase.fiber.mono fun _ h => h.2.2.1
  have hrow := hx.and hcase.row
  have hmajor (c : ZMod e) (hc : ∀ᶠ n : ℕ in U, leastPositive (S n) / e <
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ c).card) :
      ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
        leastPositive (S n) / e <
          2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ c).card ∧
        Support e 3 (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) :=
    (hrow.and hc).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2.1⟩
  have he0 : 0 < e := lt_of_lt_of_le (by decide : 0 < 6) hcase.quotient_ge
  have hsparse (h : ∀ᶠ n : ℕ in U, ¬ e ∣ n) : ∀ᶠ n : ℕ in U, ∀ c : ZMod e,
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / e :=
    ((hcase.sparse e he0 hlt).and (hcase.row.and h)).mono fun _ h => h.1 h.2.1.1 h.2.2
  have hsmaller (j : ℕ) (hj0 : 0 < j) (hje : j < e) := hcase.sparse j hj0 (hje.trans hlt)
  have hproper := hcase.proper_order hlt
  have hed := hcase.quotient_dvd
  have hd := hcase.order_lt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hproper
  rcases hproper with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact band5_six_shifted_le hP hau
      (hn.mono fun _ h => (by norm_num : 6 ∣ 420).trans h) hcase.row
  · rcases U.em fun n : ℕ => 8 ∣ n with h8 | h8
    · exact band5_periodic_eight_dividing_le hP hau h8 hcase.row
    exact band5_periodic_eight_le hP
      ((hn.and h8).mono fun _ h => ⟨(by norm_num : 4 ∣ 420).trans h.1, h.2⟩) hrow (hsparse h8)
  · have hn3 := hn.mono fun _ h => (by norm_num : 3 ∣ 420).trans h
    rcases U.em fun n : ℕ => 9 ∣ n with h9 | h9
    · exact band5_periodic_nine_dividing_le hP hau h9 hcase.row
    rcases U.em fun n => (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with hsmall | hlarge
    · exact band5_nine_twoLabels_le hP hau hn3
        ((hrow.and (h9.and hsmall)).mono fun _ h => ⟨h.1.2.1, h.2.1, h.2.2⟩)
    refine band5_periodic_nine_sparse_three_le hP hn3 (r := ZMod.cast r) ?_ (hsparse h9)
    exact (hrow.and hlarge).mono fun _ h => by
      have hcard := h.1.2.2.2.1.card
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by omega, h.1.2.2.2.2⟩
  · have hd' : d = 22 ∨ d = 33 := by obtain ⟨m, hm⟩ := hed; omega
    have hdl : d ∣ Nat.lcm 420 11 := by rcases hd' with rfl | rfl <;> decide
    have h11 : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n := (hn.and hmiss).mono fun _ ⟨hn, hdn⟩ h11 =>
      hdn (hdl.trans (Nat.lcm_dvd hn h11))
    exact band5_periodic_eleven_le hP (r := ZMod.cast r)
      (hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) (hsparse h11)
  · have h12 := hn.mono fun _ h => (by norm_num : 12 ∣ 420).trans h
    rcases sparse_or_exists_halfFull U S (4 / 21) 12 with h | ⟨c, hc⟩
    · exact band5_periodic_twelve_sparse_le hP h12 hrow h
    · exact band5_dividing_majority_le hP ha (Or.inl rfl) h12 (hmajor c hc) hsmaller
  · have hd' : d = 26 := by obtain ⟨m, hm⟩ := hed; omega
    have hdl : d ∣ Nat.lcm 420 13 := hd'.symm ▸ (by decide : 26 ∣ Nat.lcm 420 13)
    have h13 : ∀ᶠ n : ℕ in U, ¬ 13 ∣ n := (hn.and hmiss).mono fun _ ⟨hn, hdn⟩ h13 =>
      hdn (hdl.trans (Nat.lcm_dvd hn h13))
    exact band5_periodic_thirteen_le hP ((hrow.and (hsparse h13)).mono fun _ h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2.2.1, h.2⟩)
  · have h4 := hn.mono fun _ h => (by norm_num : 4 ∣ 420).trans h
    rcases U.em fun n : ℕ => 16 ∣ n with h16 | h16
    · rcases sparse_or_exists_halfFull U S (4 / 21) 16 with h | ⟨c, hc⟩
      · exact band5_periodic_sixteen_le hP h4 hrow h
      · exact band5_dividing_majority_le hP ha (Or.inr rfl) h16 (hmajor c hc) hsmaller
    · exact band5_periodic_sixteen_le hP h4 hrow (hsparse h16)
  · have hd' : d = 34 := by obtain ⟨m, hm⟩ := hed; omega
    have hdl : d ∣ Nat.lcm 420 17 := hd'.symm ▸ (by decide : 34 ∣ Nat.lcm 420 17)
    have h17 : ∀ᶠ n : ℕ in U, ¬ 17 ∣ n := (hn.and hmiss).mono fun _ ⟨hn, hdn⟩ h17 =>
      hdn (hdl.trans (Nat.lcm_dvd hn h17))
    exact band5_periodic_seventeen_le hP h17 hrow (hsparse h17)
  · have hd' : d = 36 := by obtain ⟨m, hm⟩ := hed; omega
    have hdl : d ∣ Nat.lcm 420 18 := hd'.symm ▸ (by decide : 36 ∣ Nat.lcm 420 18)
    have h18 : ∀ᶠ n : ℕ in U, ¬ 18 ∣ n := (hn.and hmiss).mono fun _ ⟨hn, hdn⟩ h18 =>
      hdn (hdl.trans (Nat.lcm_dvd hn h18))
    exact band5_periodic_eighteen_le hP
      ((hn.and h18).mono fun _ h => ⟨(by norm_num : 6 ∣ 420).trans h.1, h.2⟩) hrow (hsparse h18)

end Erdos361
