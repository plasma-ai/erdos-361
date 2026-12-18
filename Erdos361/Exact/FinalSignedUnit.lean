module

public import Erdos361.Exact.FinalPackingExceptional
public import Erdos361.UpperBound.Rows.Row24.X7Lower
import all Erdos361.UpperBound.Rows.Row24.UnitSigned
import Erdos361.Exact.FinalNumericUnit
import Erdos361.Exact.FinalSignedRows
import Erdos361.Exact.FinalSignedTight
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strictness for the signed unit donor

The only certificate whose cost can reach the ramp carries a positive
monotonicity row on a translated prefix of positive mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem final_signed_unit (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : a ≤ (24 * s - 7) / 33) (ha₂ : a ≤ 27 / 250) (hsli : (4 * s - 1) / 8 ≤ a)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hR : RArchiveCover a s) (hstrict : FinalPackingStrict D)
    (he : P s = (5 * s - 1) / 11) : False := by
  obtain ⟨slab, hslab, hm⟩ := hR.unit
  obtain ⟨c, hc, hsLo, hsHi, haLo, haHi⟩ :=
    Slab.cover (List.all_eq_true.mp unitRSlabs_ok slab hslab) hm
  have hw := D.span_hi
  norm_num only [hd, hk, Nat.cast_one, one_mul] at hw
  have ha : 1 / 11 ≤ a := by linarith only [hs₁, ha₀]
  have ha' : 0 < a := by linarith only [ha]
  have hdvd : D.d ∣ 420 := by rw [hd]; exact one_dvd _
  obtain ⟨q, hq, hleft, hright⟩ :=
    packingDonor_threshold hP D.toPrefixDonor h420 hdvd ha hp
  let h := max 1 (q - 1)
  have hh₀ : 1 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  have hcs := unitCell_constraints D.toPrefixDonor hd hk ha' (by linarith only [hs₁])
    hp hf hw (c.cell.withThreshold h) hsLo hsHi haLo haHi (fun k hk' hkh => by
      change k ≤ h at hkh
      have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
      exact hright k (by omega) (by simpa [hk] using hk') (Subsingleton.elim _ _))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega))
  have hok := c.checked h hh₀ hh₁
  cases hcase : c.caseAt h with
  | empty ws =>
    rw [hcase] at hok
    exact (c.cell.withThreshold h).false_of_empty hok hcs
  | rows cert =>
    rw [hcase] at hok
    change cert.ok (c.cell.withThreshold h) = true at hok
    let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    have hT : cert.Tight x P := by
      refine Certificate.tight hok hcs (fun t ht => hz t (ht.trans ha'.le)) ?_
        (by simpa only [val_cutoff, val_ramp, x] using he)
      retain_signed_rows
        (profile_le_of_unit_signed hP h420 ha' D.toPrefixDonor hd hk hp hw hok hcs)
    obtain ⟨rfl, hlt⟩ := final_numeric_unit (x := x) hc hh₀ hh₁ hcase
      ⟨hs₀, hs₁, hsli, ha₁, ha₂, ha₀⟩ hcs hT.1
    obtain ⟨wr, hmem, hweight, hr⟩ := positive_unit_row
    have hrow := hT.2 wr hmem hweight
    rw [hr] at hrow
    norm_num [Row.terms, termsValue, Row.cost, Form.val, Form.const, x] at hrow
    rw [show 2 * a + -(2 * P (s - 3 * a)) + 2 * (D.b - a) =
      2 * a + 2 * (D.b - a - P (s - 3 * a)) by ring, ← sub_eq_add_neg] at hrow
    exact (hstrict.1 hlt).ne (sub_eq_zero.mp hrow)

end Erdos361.Reciprocal
