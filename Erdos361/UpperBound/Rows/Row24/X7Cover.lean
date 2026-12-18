module

public import Erdos361.Certificates.Row24Signed.X7JoinData
public import Erdos361.UpperBound.Rows.Row24.X7Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: routing the common X7 cutoff subdivision -/

@[expose] public section

namespace Erdos361.Row24

open Certificates.Row24Signed

/-- The packing points above the upper edge of the X7 reduction. -/
def AboveX7 (a s : ℝ) : Prop :=
  ∃ c ∈ x7ReduceCells, (c.sLo : ℝ) ≤ s ∧ s ≤ (c.sHi : ℝ) ∧ c.upper.val s < a

private theorem x7Chain_cover {lo hi : ℚ} {bs : List X7Band}
    (hok : x7ChainOK hi lo bs = true) (hne : bs ≠ []) {s : ℝ} (hlo : (lo : ℝ) ≤ s)
    (hhi : s ≤ (hi : ℝ)) : ∃ b ∈ bs, b.ok = true ∧ (b.sLo : ℝ) ≤ s ∧ s ≤ (b.sHi : ℝ) := by
  induction bs generalizing lo with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    simp only [x7ChainOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases le_or_gt s (b.sHi : ℝ) with hs | hs
    · exact ⟨b, by simp, hok.1.2, hok.1.1 ▸ hlo, hs⟩
    · have hnext : bs ≠ [] := by
        intro hnil
        have hb : b.sHi = hi := by simpa [hnil, x7ChainOK] using hok.2
        exact ((show (b.sHi : ℝ) = (hi : ℝ) by rw [hb]) ▸ hs).not_ge hhi
      obtain ⟨c, hc, hokc, hs₀, hs₁⟩ := ih hok.2 hnext hs.le
      exact ⟨c, List.mem_cons_of_mem _ hc, hokc, hs₀, hs₁⟩

private theorem X7Band.within_sound {b : X7Band} {c : Cell} (hok : b.within c = true) {s : ℝ}
    (hs₀ : (b.sLo : ℝ) ≤ s) (hs₁ : s ≤ (b.sHi : ℝ)) : (c.sLo : ℝ) ≤ s ∧ s ≤ (c.sHi : ℝ) := by
  simp only [X7Band.within, decide_eq_true_eq] at hok
  exact ⟨(Rat.cast_le.mpr hok.1).trans hs₀, hs₁.trans (Rat.cast_le.mpr hok.2)⟩

private theorem X7Band.slab_mem {b : X7Band} {slabs : List Slab} {i : ℕ} {lower upper : Line}
    (hok : (slabs[i]?).any (b.sameRegion lower upper) = true)
    {a s : ℝ} (hs₀ : (b.sLo : ℝ) ≤ s) (hs₁ : s ≤ (b.sHi : ℝ))
    (ha₀ : lower.val s ≤ a) (ha₁ : a ≤ upper.val s) : ∃ slab ∈ slabs, slab.region.Mem a s := by
  cases h : slabs[i]? with
  | none => simp [h] at hok
  | some slab =>
    simp only [h, Option.any, X7Band.sameRegion, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨h₀, h₁⟩ := X7Band.within_sound (b := b) hok.1 hs₀ hs₁
    exact ⟨slab, List.mem_of_getElem? h, h₀, h₁, hok.2.1.symm ▸ ha₀, hok.2.2.symm ▸ ha₁⟩

private theorem X7Band.archives_mem {b : X7Band} {c : Cell} {lower upper : Line}
    (hred : x7ReduceCells[b.reduce]? = some c) (hok : b.archivesOK lower upper = true)
    {a s : ℝ} (hc : c.Mem a s) (hs₀ : (b.sLo : ℝ) ≤ s) (hs₁ : s ≤ (b.sHi : ℝ))
    (ha₀ : lower.val s ≤ a) (ha₁ : a ≤ upper.val s) : RArchiveCover a s := by
  simp only [X7Band.archivesOK, Bool.and_eq_true] at hok
  refine ⟨X7Band.slab_mem (b := b) hok.1.1.1 hs₀ hs₁ ha₀ ha₁, X7Band.slab_mem (b := b) hok.1.1.2 hs₀ hs₁ ha₀ ha₁,
    X7Band.slab_mem (b := b) hok.1.2 hs₀ hs₁ ha₀ ha₁, ?_⟩
  cases h : b.stepFour with
  | none =>
    left
    have hi : b.reduce < 17 := by simpa only [h, Nat.blt_eq] using hok.2
    have hm : lowStepFourCells[b.reduce]? = some c := by
      simpa only [lowStepFourCells, List.getElem?_take_of_lt hi] using hred
    exact ⟨c, List.mem_of_getElem? hm, hc⟩
  | some ids =>
    right
    have ht := hok.2
    simp only [h, Bool.and_eq_true] at ht
    exact ⟨X7Band.slab_mem (b := b) ht.1 hs₀ hs₁ ha₀ ha₁, X7Band.slab_mem (b := b) ht.2 hs₀ hs₁ ha₀ ha₁⟩

/-- Above the sliver, the common cutoff subdivisions choose the upper band, the wedge or R. -/
theorem x7_classify {a s : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (ha₀ : (18 - 24 * s) / 77 ≤ a) (ha₁ : (4 * s - 1) / 8 ≤ a) :
    AboveX7 a s ∨ ((∃ c ∈ x7ReduceCells, c.Mem a s) ∧
      ((∃ c ∈ x7WedgeCells, c.Mem a s) ∨ RArchiveCover a s)) := by
  obtain ⟨b, -, hb, hb₀, hb₁⟩ := x7Chain_cover (s := s) x7Bands_ok (by decide)
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hs₀)
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hs₁)
  cases hred : x7ReduceCells[b.reduce]? with
  | none => simp [X7Band.ok, hred] at hb
  | some c =>
    simp only [X7Band.ok, hred, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hc := X7Band.within_sound (b := b) hb.1.1 hb₀ hb₁
    have hl : c.lower.val s ≤ a := by
      rcases hb.1.2 with h | h <;>
        rw [h] <;> norm_num [Line.val] <;> linarith
    rcases le_or_gt a (c.upper.val s) with hh | hh
    · have hmem : c.Mem a s := ⟨hc.1, hc.2, hl, hh⟩
      refine Or.inr ⟨⟨c, List.mem_of_getElem? hred, hmem⟩, ?_⟩
      cases hw : b.wedge with
      | none =>
        exact Or.inr (X7Band.archives_mem (b := b) hred (by simpa only [hw] using hb.2) hmem hb₀ hb₁ hl hh)
      | some i =>
        cases hget : x7WedgeCells[i]? with
        | none => simp [hw, hget] at hb
        | some w =>
          have h := hb.2
          simp only [hw, hget, Option.any, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases le_or_gt a (w.upper.val s) with htop | htop
          · have hcut := X7Band.within_sound (b := b) h.1.1 hb₀ hb₁
            exact Or.inl ⟨w, List.mem_of_getElem? hget, hcut.1, hcut.2, h.1.2.symm ▸ hl, htop⟩
          · exact Or.inr (X7Band.archives_mem (b := b) hred h.2 hmem hb₀ hb₁ htop.le hh)
    · exact Or.inl ⟨c, List.mem_of_getElem? hred, hc.1, hc.2, hh⟩

end Erdos361.Row24
