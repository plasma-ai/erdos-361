module

public import Erdos361.UpperBound.Rows.Row16.R40EnvelopeArithmetic
public import Erdos361.Certificates.Row16R40Envelope.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The large exceptional triples in the Row 16 R40 range -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Envelope
open Certificates.Row16R40Triples (blocks knots)

/-- At orders 23 and 26 the occupancy integral after the doubled tail
already bounds the standing profile strictly below the block benchmark. -/
theorem r40_large_triple_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} {l u : NQ}
    (hP : StandingProfile U S P a) (he : e = 23 ∨ e = 26)
    (hs : 0 ≤ s) (hsu : s ≤ (u.val : ℝ)) (hu : 3 * (u.val : ℝ) < 1)
    (hlo : (1 / 6 : ℚ) ≤ 2 * l.val) (hlu : (l, u) ∈ blocks knots)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hzero : 0 ∈ C) (hC : e - (e + 1) / 3 ≤ (C + C).card)
    (htail : ∀ r ∈ C + C, LabelTail U S e r (2 * (u.val : ℝ))) :
    P s < (2 * (l.val : ℝ) - 1 / 6) / 7 := by
  have he₀ : 0 < e := by omega
  let k := (e + 1) / 3
  have hk : 0 < k := by dsimp [k]; omega
  have hC₀ : 0 ∈ C + C := by simpa only [add_zero] using Finset.add_mem_add hzero hzero
  have hu₀ := hs.trans hsu
  have hbudgetEq : ((budget u).val : ℝ) = 1 - 2 * (u.val : ℝ) := by
    have h : (2 * u.val : ℚ) ≤ 1 := by
      exact_mod_cast (show 2 * (u.val : ℝ) ≤ 1 by linarith only [hu, hu₀])
    have hval : (budget u).val = 1 - 2 * u.val := by
      simpa [budget, NQ.val_tsub, NQ.val_mul, NQ.val_ofNat] using
        (max_eq_left (sub_nonneg.mpr h))
    exact_mod_cast hval
  have hL := r40_profile_le_score (m := k) (k := k) (b' := 1) (H := 2 * (u.val : ℝ))
    (u := u) (B := budget u) hP he₀ hk hs (by linarith only [hu₀])
    hsu (by linarith only [hu, hbudgetEq]) hbudgetEq.le hb hC₀ hC htail
    (fun f hf _ hfk _ hdvd => by
      have hq : 2 ≤ e / f := (Nat.le_div_iff_mul_le hf).mpr (by
        change f ≤ (e + 1) / 3 at hfk
        omega)
      have heq := Nat.dvd_one.mp hdvd
      omega)
  have hout := List.all_eq_true.mp (List.all_eq_true.mp large_ok e
    (by simpa using he)) (l, u) hlu
  have hout' := (NQ.lt_iff _ _).mp hout
  have hbnd := (Rat.cast_lt (K := ℝ)).mpr hout'
  rw [lowerBound, NQ.val_mul, NQ.val_ofFrac _ (by decide : 0 < 7), NQ.val_tsub, NQ.val_mul,
    NQ.val_ofNat, NQ.val_ofFrac _ (by decide : 0 < 6)] at hbnd
  change ((score e 1 k k u (budget u)).val : ℝ) <
    (((e : ℚ) / 7 * max (2 * l.val - 1 / 6) 0 : ℚ) : ℝ) at hbnd
  rw [max_eq_left (sub_nonneg.mpr hlo)] at hbnd
  push_cast at hbnd
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg e)
  have h := hL.trans_lt hbnd
  linarith only [h]

end Erdos361.Row16
