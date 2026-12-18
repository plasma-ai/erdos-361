module

public import Erdos361.Exact.TwoBandTerminal
public import Erdos361.UpperBound.Rows.Row20.Small
import all Erdos361.UpperBound.Rows.Row20.DensePhysical
import Erdos361.Certificates.T6Dense.Cover
import Erdos361.Certificates.T6Dense.Ramp
import Erdos361.UpperBound.Rows.T6.DenseEleven
import Erdos361.UpperBound.Rows.T6.DenseWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse prefixes at the two right endpoints above two sevenths

The positive minimum subtracts its scale from the width of the
zero class. This makes the inherited bound strict at both endpoints.
The exceptional orders eleven and twenty-two can occur only at the
earlier endpoint, where the same loss is strict on the ramp.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20 Shared T6
open Certificates.Dense (conductor LateEleven)

/-- A dense prefix would leave the terminal profile short of three
fifty-sixths after accounting for the missing initial multiples. -/
theorem two_band_small_sparse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a B : ℝ} (D : TwoBandTerminal U S P a B)
    (ha : 0 < a) (hu : a ≤ 1223 / 29260) :
    ∀ t : ℝ, 1 / 30 ≤ t → t ≤ B → P t ≤ Row20.sparseScore t := by
  intro t ht₀ ht₁
  by_contra! hbig
  have hS := D.hS.mono fun _ h => h.1
  have hB : left ≤ B ∧ B ≤ right ∧ a ≤ B := by
    rcases D.hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num [left, right] <;> linarith
  obtain ⟨hl, hr, haB⟩ := hB
  obtain ⟨d, hd₀, hd₁, hnot, htail⟩ :=
    denseConductor_of_large_prefix D.hP hS ht₀ (ht₁.trans hr) hbig
  have hleft (hd : d ∣ 22) : B = 83 / 280 := by
    rcases D.hB with ⟨h, _⟩ | ⟨_, h11⟩
    · exact h
    obtain ⟨n, hn, hn', hn''⟩ := (hnot.and (hS.and h11)).exists
    exact (hn (hd.trans (by omega))).elim
  have hs₀ := ha.le.trans haB
  obtain ⟨b, u, E, hb₀, hb₁, hbd, hgcd, hu, hE, hadm, hrealize⟩ :=
    denseLabels_of_conductor D.hP hs₀ hr hd₀ hd₁ hS hnot htail
  have hd : 0 < d := by omega
  have hu' := (ZMod.isUnit_iff_coprime u d).mpr hu
  obtain ⟨W⟩ := denseMassData_of_labels D.hP hs₀ hd hu' hE (hrealize.mono fun _ h => h.2)
  have h0 : 0 ∉ E := fun h => (Finset.mem_Ioo.mp (hE h)).1.false
  have hmass := W.mass_le hd h0 (le_min le_rfl haB) (w := fun r => B - W.mass r) (by simp)
  rw [D.hm, le_div_iff₀ (Nat.cast_pos.mpr hd)] at hmass
  rcases Row20.dense_pair_cases hd₀ hd₁ hb₀ hb₁ hbd (by rwa [Nat.gcd_comm]) with
    hinherited | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hlate : ¬ LateEleven d E := by
      rintro ⟨rfl, _⟩
      norm_num at hinherited
      exact (not_le.mpr hb₁) (Nat.le_of_dvd hb₀ hinherited)
    have hw := W.widthsHold D.hP hl hd₀ hd₁ hu' htail (hrealize.mono fun _ h => h.1) hadm
      (fun h => (hlate h).elim)
    have hcap := Certificates.T6Dense.inherited_clipped_width hd₀ hd₁ hb₀ hb₁ hbd hinherited
      hE hadm hw (s := B)
    have hclip : (Certificates.Dense.benchmark : ℝ) + max 0 (B - Certificates.Dense.anchor) =
        3 / 56 := by
      rcases D.hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        norm_num [Certificates.Dense.benchmark, Certificates.Dense.anchor]
    rw [hclip] at hcap
    linarith only [hcap, hmass, ha]
  · have h := Row20.orderEleven_profile_le D.hP hl hr hu hE hadm htail hrealize
    rw [D.hm, min_eq_left haB, ramp, hleft (by decide)] at h
    linarith
  · by_cases hearly : LateEleven 22 E ∧ W.height 11 ≤ (conductor 11 : ℝ) - conductor 22
    · obtain ⟨htail', hnot'⟩ := W.early_eleven_conductor D.hP hu' htail
        (Row20.late_eleven_mem hearly.1) hearly.2
      have h := Row20.orderEleven_of_conductor D.hP hl hr hS hnot' htail'
      rw [D.hm, min_eq_left haB, ramp, hleft (by decide)] at h
      linarith
    have hw := W.widthsHold D.hP hl hd₀ hd₁ hu' htail (hrealize.mono fun _ h => h.1) hadm
      (fun hlate => by
        have hheight : (conductor 11 : ℝ) - conductor 22 < W.height 11 :=
          lt_of_not_ge fun h => hearly ⟨hlate, h⟩
        have hpack := W.packing 11 (Row20.late_eleven_mem hlate)
        norm_num [conductor] at hheight ⊢
        linarith)
    have hc := Certificates.T6Dense.ramp_width (Or.inr ⟨rfl, rfl⟩) hE hadm
      (by simp [Certificates.Dense.Exceptional]) hw hl hr
    norm_num at hmass hc
    linarith only [ha, hmass, hc, hleft (by decide)]

end Erdos361.Reciprocal
