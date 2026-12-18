module

public import Erdos361.Exact.TwoBandTerminal
public import Erdos361.UpperBound.Rows.Row20.Joint.DonorRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Joint certificate rows at the left order-eleven endpoint -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row20 Row20.Joint Certificates

/-- In fixed cells, only the paired and eighth-power estimates need
the larger cutoff. The sparse samples stay below the left endpoint. -/
theorem two_band_mid_joint_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TwoBandTerminal U S P a (83 / 280)) (ha : 0 < a)
    (hp : WindowPairCapUpTo P a (921 / 3080))
    (ht : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ 3 / 10 → v ≤ 3 / 10 → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 4 / 11 * a)
    (hs : ∀ t : ℝ, 1 / 30 ≤ t → t ≤ 83 / 280 → P t ≤ Row2.sparseEnvelope t)
    (he : ∀ t : ℝ, 0 ≤ t → 8 * t ≤ 1 + a → windowMass P a t ≤ 31 / 200 * a)
    {c : Cell} (hc : c ∈ cells) (hsl : (c.sLo.val : ℝ) ≤ 83 / 280)
    (hsr : (83 : ℝ) / 280 ≤ c.sHi.val) (hal : (c.aLo.val : ℝ) ≤ a)
    (har : a ≤ (c.aHi.val : ℝ)) :
    RowsHold c (c.position a) (fun i => windowMass P a (c.cutoff (83 / 280) - (i : ℝ) * a)) := by
  have hcut : 0 ≤ c.cutoff (83 / 280) ∧ c.cutoff (83 / 280) ≤ 921 / 3080 := by
    cases hf : c.fixed <;> norm_num [Cell.cutoff, hf, anchor]
  have hsample : c.cutoff (83 / 280) ≤ (sampling c).val := by
    rw [cast_sampling]
    cases hf : c.fixed <;> simp [Cell.cutoff, hf, hsr, anchor]
  intro r hr
  by_cases hel : Row2.Dual.elementaryRowOKAt (sampling c) c r = true
  · exact Row2.Dual.elementaryRow_sound_at D.hP ha hsample hal har hel
  by_cases h₂ : Row2.Dual.pairRowOK 2 (NQ.ofFrac 1 2) c r = true
  · have hb : ((2 : ℕ) : ℝ) * c.cutoff (83 / 280) ≤ 1 := by push_cast; linarith [hcut.2]
    refine Row2.Dual.pairRow_sound D.hP ha (by decide) hcut.1 hb (NQ.ofFrac 1 2) ?_
      hsample hal har h₂
    intro u v hu hut hv hvt h
    have hpair := hp u v hu (hut.trans hcut.2) hv (hvt.trans hcut.2) (by simpa using h)
    norm_num [NQ.val_ofFrac]
    linarith only [hpair]
  by_cases h₃ : Row2.Dual.pairRowOK 3 (NQ.ofFrac 4 11) c r = true
  · have hb : ((3 : ℕ) : ℝ) * c.cutoff (83 / 280) ≤ 1 := by push_cast; linarith [hcut.2]
    refine Row2.Dual.pairRow_sound D.hP ha (by decide) hcut.1 hb (NQ.ofFrac 4 11) ?_
      hsample hal har h₃
    intro u v hu hut hv hvt h
    simpa [NQ.val_ofFrac] using ht u v hu hv (by linarith [hcut.2]) (by linarith [hcut.2])
      (by simpa using h)
  by_cases hsp : jointSparseRowOK c r = true
  · obtain ⟨hsparse, hsuffix⟩ := Bool.and_eq_true_iff.mp hsp
    exact Row2.Dual.sparseRow_sound_at D.hP hsample (by norm_num : (83 : ℝ) / 280 ≤ 1)
      hs hal har ((cast_le hsuffix).trans hsl) hsparse
  by_cases h₈ : pureEightRowOK c r = true
  · exact pureEightRow_sound D.hP D.ha he hsample hal har h₈
  have hd := List.all_eq_true.mp (List.all_eq_true.mp standard_or_donor c hc) r hr
  simp [standardRowOK, Bool.eq_false_iff.mpr hel, Bool.eq_false_iff.mpr h₂,
    Bool.eq_false_iff.mpr h₃, Bool.eq_false_iff.mpr hsp, Bool.eq_false_iff.mpr h₈] at hd
  exact donorRow_sound D.hP D.hS hsample hal har (donorRow_checked hc hr hd)

end Erdos361.Reciprocal
