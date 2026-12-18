module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
public import Erdos361.Exact.FinalNumericFour
import all Erdos361.UpperBound.Rows.Row24.DonorFourArchive
import all Erdos361.UpperBound.Rows.Row24.DonorFourSigned
import Erdos361.Exact.FinalSignedTight
import Erdos361.Exact.FinalSignedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness for the step-four packing donor

Residues one and three use opposite orientations of the first archive.
The second archive covers residue two. In either archive equality at the
cutoff forces equality in the cost comparison for the selected strip.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row19 Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem four_strip {archive : List CheckedFourStrip} {slabs : List Slab}
    {r : ClassIndex} (hlabels : archive.all (fun strip => decide (strip.label = r)) = true)
    (hslabs : slabs.all (Slab.okFor (archive.map CheckedFourStrip.cell)) = true)
    (hR : ∃ slab ∈ slabs, slab.region.Mem a s) :
    ∃ strip ∈ archive, strip.cell.Mem a s ∧ strip.label = r := by
  obtain ⟨slab, hslab, hmem⟩ := hR
  obtain ⟨cell, hcell, hc⟩ := Slab.coverCells (List.all_eq_true.mp hslabs slab hslab) hmem
  obtain ⟨strip, hstrip, rfl⟩ := List.mem_map.mp hcell
  exact ⟨strip, hstrip, hc, of_decide_eq_true (List.all_eq_true.mp hlabels strip hstrip)⟩

private theorem four_orientation (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 4)
    (hr₀ : D.r.val ≠ 0) (hR₁ : ∃ slab ∈ fourRSlabs1, slab.region.Mem a s)
    (hR₂ : ∃ slab ∈ fourRSlabs2, slab.region.Mem a s) :
    ∃ strip ∈ fourArchive1 ++ fourArchive2, strip.cell.Mem a s ∧
      ∃ mirror, actualClass mirror strip.label = D.r.val := by
  by_cases h₂ : D.r.val = 2
  · obtain ⟨strip, hm, hc, hl⟩ := four_strip fourArchive2_labels fourRSlabs2_ok hR₂
    exact ⟨strip, List.mem_append_right _ hm, hc, false, by simpa [actualClass, hl] using h₂.symm⟩
  obtain ⟨strip, hm, hc, hl⟩ := four_strip fourArchive1_labels fourRSlabs1_ok hR₁
  refine ⟨strip, List.mem_append_left _ hm, hc, ?_⟩
  by_cases h₁ : D.r.val = 1
  · exact ⟨false, by simpa [actualClass, hl] using h₁.symm⟩
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hr : D.r.val < 4 := (ZMod.val_lt D.r).trans_le hd.le
  have h₃ : D.r.val = 3 := by omega
  exact ⟨true, by simpa [actualClass, hl] using h₃.symm⟩

/-- A nonzero residue and the two slab covers exclude step four at equality. -/
theorem final_signed_four (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : (18 - 24 * s) / 77 ≤ a)
    (ha₁ : (4 * s - 1) / 8 < a) (haβ : a ≤ (24 * s - 7) / 33) (haMax : a < 27 / 250)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hr : D.r ≠ 0) (hR₁ : ∃ slab ∈ fourRSlabs1, slab.region.Mem a s)
    (hR₂ : ∃ slab ∈ fourRSlabs2, slab.region.Mem a s)
    (hp : 0 < P (s - 3 * a)) (hf : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (heq : P s = (5 * s - 1) / 11) : False := by
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hr₀ : D.r.val ≠ 0 := by
    intro h
    apply hr
    simpa only [h, Nat.cast_zero] using (ZMod.natCast_zmod_val D.r).symm
  obtain ⟨strip, hm, hc, mirror, hclass⟩ := four_orientation D hd hr₀ hR₁ hR₂
  have ha : 1 / 11 ≤ a := by linarith only [hs₁, ha₀]
  have haPos : 0 < a := by linarith only [ha]
  have hw : D.b - a ≤ 8 * P (s - 3 * a) := by
    have h := D.span_hi
    norm_num [hd, hk] at h ⊢
    exact h
  have hdvd : D.d ∣ 420 := by rw [hd]; decide
  obtain ⟨q, hq, hleft, hright⟩ := packingDonor_threshold hP D.toPrefixDonor h420 hdvd ha hp
  let h := max 1 (q - 1)
  let c := strip.cell.withThreshold h
  have hh₀ : 1 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  have hcs := fourCell_constraints D.toPrefixDonor hd hk haPos (by linarith only [hs₁]) hp hf
    hw (c := c) hc strip.label (fun k hk' hkh hres => by
      change k ≤ h at hkh
      have hres' := actualClass_gap D.toPrefixDonor hd (c := 0) hclass (h := k) (j := 0)
        (by simpa using hres)
      exact hright k (by omega) (by simpa [hk] using hk') (by simpa using hres'))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega))
  have hok := strip.checked h hh₀ hh₁
  cases he : strip.caseAt h with
  | empty ws =>
    have hz := witness_sound (cs := c.fourConstraints strip.label)
      (f := Form.const (-1)) (ws := ws) (by simpa only [he, ClassEvidence.ok] using hok) hcs
    norm_num at hz
  | rows cert =>
    rw [he] at hok
    change cert.ok c strip.label = true at hok
    let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
    have hx : NumericRegion x := ⟨hs₀, hs₁, ha₁.le, haβ, haMax.le, ha₀⟩
    have hlt := four_numeric_lt hx hm hh₀ hh₁ he hcs
    let Q (i : ClassIndex) := classProfile U S D.d (actualClass mirror i)
    have hsum (u : ℝ) : ∑ i, Q i u = P u := by
      simpa only [Q, hd] using classProfile_actual_sum hP mirror u
    apply hlt.ne
    refine (ClassCertificate.tight (x := x) (Q := Q) hok hcs
      (fun _ _ hu => classProfile_zero_below_scale hP _ _ (hu.trans haPos.le)) ?_ ?_).1
    · retain_signed_rows (profile_le_of_four_signed hP h420 haPos hs₁.le
        D.toPrefixDonor hd hk hp hw D.top_limit
        ((D.members.and D.step_const).mono fun _ hn => ⟨hn.1.2.2, hn.2⟩) hclass hr₀ hok hcs)
    · simpa only [hsum, val_cutoff, val_ramp, x] using heq

end Erdos361.Reciprocal
