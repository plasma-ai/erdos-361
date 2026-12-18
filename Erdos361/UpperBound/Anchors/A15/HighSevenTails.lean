module

public import Erdos361.Certificates.A15Powers.HighSeven
public import Erdos361.UpperBound.Anchors.A15.PureTails

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical tails at a violation of the shifted seventh-window cap -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared Certificates Certificates.A15Powers

/-- The shifted seventh-word sample supplies the exact ordinary and shortened tail heights. -/
theorem high_seven_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {e b : ℕ} {Q : Finset (ZMod e)}
    (he : 0 < e) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hrank : (e, Q.card) ∈ sevenRanks) (hviol : (1 / 6 : ℝ) * a < z)
    (ht : t ≤ 459 / 3080) (ha₀ : 1 / 20 ≤ a) (ha₁ : a ≤ 1223 / 23100)
    {h : ℕ} (hh : 2 ≤ h) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S (1 : ZMod e) r (height (sevenGate e b Q.card) h).val := by
  let g := sevenGate e b Q.card
  let k := Nat.div h 2
  let p : ℝ := g.pair.val
  let cap : ℝ := 459 / 3080
  have hp := sevenPair_eq (b := b) hrank
  have hp₁ : 1 ≤ p := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hp.2.1
  have hp₂ : p ≤ 2 := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hp.2.2
  have hpair := congrArg (Rat.cast : ℚ → ℝ) hp.1
  push_cast at hpair
  change p = 2 - (2 * (Q.card : ℝ) - (1 / 3 : ℝ) * e) at hpair
  have hrank' : 2 * (Q.card : ℝ) - 1 ≤ (1 / 3 : ℝ) * e := by linarith only [hpair, hp₁]
  have hviol' : (1 / 3 : ℝ) * a < z + z := by linarith only [hviol]
  have hbase : 0 ≤ 2 * cap - p * a := by
    have hm := mul_le_mul_of_nonneg_right hp₂ hx.pos.le
    dsimp [cap]
    linarith only [hm, ha₁]
  let test := NQ.le (NQ.ofNat 1) (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2)))
  by_cases htest : test = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have hnum : 1 ≤ (k : ℝ) * max (2 * p - 2) 0 := by
      simpa [p, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))).val from by exact_mod_cast htest')
    rw [max_eq_left (by linarith only [hp₁])] at hnum
    have hfit : 1 ≤ 2 * (k : ℝ) * (1 - (2 * (Q.card : ℝ) - (1 / 3 : ℝ) * e)) := by
      nlinarith only [hnum, congrArg (fun u : ℝ => 2 * (k : ℝ) * u) hpair]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase
      (Or.inr ⟨hpair, hfit⟩) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - (k : ℝ) * p * a ≤ (height g h).val
    change NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    have hheight : (height g h).val =
        max ((h : ℝ) * cap - (k : ℝ) * (p * (1 / 20))) 0 := by
      unfold height
      rw [ite_eq_left htest]
      change ((NQ.tsub (NQ.nsmul h (NQ.ofFrac 459 3080))
        (NQ.nsmul k (NQ.mul g.pair (NQ.ofFrac 1 20)))).val : ℝ) = _
      norm_num [cap, p, NQ.val_tsub, NQ.val_nsmul, NQ.val_mul, NQ.val_ofNat,
        NQ.val_ofFrac, Rat.cast_max]
    rw [hheight]
    apply le_max_of_le_left
    have hnonneg : 0 ≤ (k : ℝ) * p :=
      mul_nonneg (Nat.cast_nonneg k) (by linarith only [hp₁])
    nlinarith only [mul_le_mul_of_nonneg_left ha₀ hnonneg]
  · have hbase' : 0 ≤ 2 * cap - (0 : ℝ) * a := by norm_num [cap]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase' (Or.inl rfl) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - ((h / 2 : ℕ) : ℝ) * 0 * a ≤ (height g h).val
    change ¬ NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    unfold height
    rw [ite_eq_right htest]
    norm_num [g, sevenGate, cap, NQ.val_nsmul, NQ.val_ofFrac]

end Erdos361.A15
