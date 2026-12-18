module

public import Erdos361.Exact.TwoBandTerminal
public import Erdos361.Certificates.Row2Dual.Data
public import Erdos361.Certificates.Row20Joint.Sound
public import Erdos361.UpperBound.Rows.Row2.Small
import all Erdos361.UpperBound.Rows.Row2.Dual.Cover
import all Erdos361.UpperBound.Rows.Row2.Dual.Sparse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The fixed dual cover at equality

The doubled, tripled, sparse and eighth-power bounds are applied at the
terminal cutoff. The remaining rows hold independently of its mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Row20.Joint Row2 Row2.Dual

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem fixed_sparse (hP : StandingProfile U S P a)
    (hs : ∀ t, 1 / 30 ≤ t → t ≤ cutoff → P t ≤ sparseEnvelope t) {c : Cell}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ (c.aHi.val : ℝ)) {r : Row}
    (hr : sparseRowOK c r = true) :
    ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (cutoff - (i : ℝ) * a) ≤
      cost (c.position a) r := by
  have hsample : ((NQ.ofFrac 921 3080).val : ℝ) = cutoff := by norm_num [NQ.val_ofFrac, cutoff]
  refine sparseRow_sound_at hP (le_of_eq hsample.symm) (by norm_num [cutoff]) hs hlo hhi ?_ hr
  rw [sparseCutoffAt_value, hsample]
  have haLo : (0 : ℝ) ≤ c.aLo.val := by exact_mod_cast NQ.val_nonneg c.aLo
  exact max_le (by norm_num [cutoff]) (max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) haLo))
    (by norm_num [cutoff]))

/-- The strict costs of the fixed cells exclude equality at the right endpoint. -/
theorem two_band_mid_fixed_rows (D : TwoBandTerminal U S P a (921 / 3080))
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hp : WindowPairCapUpTo P a (921 / 3080)) (hl : 27 / 1000 ≤ a) (hu : a ≤ 1223 / 29260)
    (ht : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ cutoff → v ≤ cutoff → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 179 / 500 * a)
    (hs : ∀ t, 1 / 30 ≤ t → t ≤ cutoff → P t ≤ sparseEnvelope t)
    (he : ∀ t : ℝ, 0 ≤ t → 8 * t ≤ 1 + a → windowMass P a t ≤ a / 7)
    (hcells : ∀ c ∈ Row2.Dual.cells, ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ {m : ℕ → ℝ},
      (∀ i, 0 ≤ m i) → RowsHold c t m → ∑ i ∈ Finset.range c.bins, m i < 3 / 56) :
    False := by
  obtain ⟨c, hc, hcl, hcr⟩ := Row2.Dual.scale_cover hl hu
  obtain ⟨hfixed, hcheck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp Row2.Dual.cells_ok c hc)
  have hpos := Cell.position_mem hcl hcr
  have ha : 0 < a := by linarith only [hl]
  have hpair₂ (t u : ℝ) (ht₀ : 0 ≤ t) (htc : t ≤ cutoff) (hu₀ : 0 ≤ u) (huc : u ≤ cutoff)
      (hb : (2 : ℕ) * (t + u) ≤ 1 + a) :
      windowMass P a t + windowMass P a u ≤ ((NQ.ofFrac 1 2).val : ℝ) * a := by
    have h := hp t u ht₀ htc hu₀ huc (by simpa using hb)
    norm_num [NQ.val_ofFrac]
    linarith only [h]
  have hpair₃ (t u : ℝ) (ht₀ : 0 ≤ t) (htc : t ≤ cutoff) (hu₀ : 0 ≤ u) (huc : u ≤ cutoff)
      (hb : (3 : ℕ) * (t + u) ≤ 1 + a) :
      windowMass P a t + windowMass P a u ≤ ((NQ.ofFrac 359 1000).val : ℝ) * a := by
    have h := ht t u ht₀ hu₀ htc huc (by simpa using hb)
    norm_num [NQ.val_ofFrac]
    linarith only [h, ha]
  have hcut : 0 ≤ cutoff := by norm_num [cutoff]
  have hsampling : cutoff ≤ (sampling c).val := by rw [cast_sampling, hfixed]; exact le_rfl
  have hbottom : cutoff - (c.bins : ℝ) * a ≤ a := by
    have hsample := sampled_le_bins hcheck
    rw [cast_sampling] at hsample
    simp only [hfixed, ite_true] at hsample
    change cutoff ≤ _ at hsample
    have hscale := mul_le_mul_of_nonneg_left hcl (show (0 : ℝ) ≤ (c.bins + 1 : ℕ) by positivity)
    push_cast at hsample hscale
    linarith only [hsample, hscale]
  have hphysical : RowsHold c (c.position a) (fun i => windowMass P a (cutoff - (i : ℝ) * a)) := by
    intro r hr
    by_cases hel : elementaryRowOK c r = true
    · exact elementaryRow_sound D.hP ha hcl hcr hel
    by_cases hp₂ : pairRowOK 2 (NQ.ofFrac 1 2) c r = true
    · exact pairRow_sound D.hP ha le_rfl hcut (by norm_num [cutoff]) (NQ.ofFrac 1 2)
        hpair₂ hsampling hcl hcr hp₂
    by_cases hp₃ : pairRowOK 3 (NQ.ofFrac 359 1000) c r = true
    · exact pairRow_sound D.hP ha (by decide) hcut (by norm_num [cutoff]) (NQ.ofFrac 359 1000)
        hpair₃ hsampling hcl hcr hp₃
    by_cases hsp : sparseRowOK c r = true
    · exact fixed_sparse D.hP hs hcl hcr hsp
    by_cases hp₁₂ : pureRowOK 12 (NQ.ofFrac 1 8) c r = true
    · apply pureRow_sound D.hP D.ha 12 (NQ.ofFrac 1 8) _ hsampling hcl hcr hp₁₂
      intro t ht₀ hb
      have h := twelfth_window D.hP hS ha ht₀ (by simpa using hb)
      norm_num [NQ.val_ofFrac]
      linarith only [h]
    by_cases hp₈ : pureRowOK 8 (NQ.ofFrac 1 7) c r = true
    · apply pureRow_sound D.hP D.ha 8 (NQ.ofFrac 1 7) _ hsampling hcl hcr hp₈
      intro t ht₀ hb
      have h := he t ht₀ (by simpa using hb)
      norm_num [NQ.val_ofFrac]
      linarith only [h]
    have h := List.all_eq_true.mp (List.all_eq_true.mp fixedRows_ok c hc) r hr
    have hd : isDonorRow r = true := by
      simpa only [fixedRowOK, Bool.eq_false_iff.mpr hel, Bool.eq_false_iff.mpr hp₂,
        Bool.eq_false_iff.mpr hp₃, Bool.eq_false_iff.mpr hsp, Bool.eq_false_iff.mpr hp₁₂,
        Bool.eq_false_iff.mpr hp₈, Bool.false_or] using h
    exact fixedDonorRow_sound D.hP hS hc hcl hcr hr hd
  have hmass := hcells c hc hpos.1 hpos.2 (m := fun i =>
    windowMass P a (cutoff - (i : ℝ) * a))
    (fun i => sub_nonneg.mpr (Shared.profile_monotone D.hP.toIsProfile
      (sub_le_self (cutoff - (i : ℝ) * a) D.ha)))
    hphysical
  rw [← windowTelescoping D.hP cutoff c.bins hbottom] at hmass
  exact hmass.not_ge D.hm.ge

end Erdos361.Reciprocal
