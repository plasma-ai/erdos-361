module

public import Erdos361.Certificates.Row3Caps.Sound
import Erdos361.Certificates.Row3Caps.Data
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The layer bounds of the power caps of row 3: the cover

At each arity `h = 6, 7, 8, 9`, every case `(e, j)` with `e ≤ last h` other than the support
cases has a chain. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Caps

theorem val_beta6 : (beta 6).val = 1 / 6 := by norm_num [beta, NQ.val, NQ.den]

theorem val_beta7 : (beta 7).val = 37 / 250 := by norm_num [beta, NQ.val, NQ.den]

theorem val_beta8 : (beta 8).val = 13 / 100 := by norm_num [beta, NQ.val, NQ.den]

theorem val_beta9 : (beta 9).val = 23 / 200 := by norm_num [beta, NQ.val, NQ.den]

/-- **The layer chains of the caps.** At arity `6 ≤ h ≤ 9`, an order `e ≤ last h` with
`e ∤ 60060`, `j > e β` labels and `h (j - 1) + gap ≤ e`, other than a support case, has a chain
of layers from `1/25` to `67/220` of total at most `3 e/55`. -/
theorem caps_chain {h e j : ℕ} (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9) (he : e ≤ last h)
    (h60060 : ¬e ∣ 60060) (hβ : (e : ℚ) * (beta h).val < j) (hj : 1 ≤ j)
    (hrank : h * (j - 1) + gap h e ≤ e) (hsupp : (e, j) ∉ supports h) :
    ∃ segs, ChainHolds h e j (1 / 25) 0 segs := by
  have hadm : admissible h e j = true := by
    have hmod : ¬Nat.mod 60060 e = 0 := fun h0 => h60060 (Nat.dvd_of_mod_eq_zero h0)
    have hlt : NQ.lt (NQ.nsmul e (beta h)) (NQ.ofNat j) = true := by
      rw [NQ.lt_iff, NQ.val_nsmul, NQ.val_ofNat]
      exact hβ
    have h1 : (!(Nat.beq (Nat.mod 60060 e) 0)) = true := by
      cases hb : Nat.beq (Nat.mod 60060 e) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hmod
    have h5 : (supports h).contains (e, j) = false := by simpa using hsupp
    have h4 : Nat.ble (Nat.add (Nat.mul h (Nat.sub j 1)) (gap h e)) e = true :=
      Nat.ble_eq_true_of_le hrank
    simp only [admissible, h1, hlt, Nat.ble_eq_true_of_le hj, h4, h5, Bool.not_false,
      Bool.and_self]
  interval_cases h
  · exact arityOK_sound cases6_ok (by norm_num) he hadm
  · exact arityOK_sound cases7_ok (by norm_num) he hadm
  · exact arityOK_sound cases8_ok (by norm_num) he hadm
  · exact arityOK_sound cases9_ok (by norm_num) he hadm

end Erdos361.Certificates.Row3Caps
