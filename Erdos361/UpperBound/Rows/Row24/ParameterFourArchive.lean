module

public import Erdos361.Certificates.Row24Signed.ParameterFour.Index
public import Erdos361.UpperBound.Rows.Row24.ParameterFourSigned
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: mass and span boxes for the parameter-four donor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Certificates.Row24Signed

def ParameterBox.Mem (box : ParameterBox) (p w : ℝ) : Prop :=
  (∀ q ∈ box.pLo.toList, (q : ℝ) ≤ p) ∧ (∀ q ∈ box.pHi.toList, p ≤ (q : ℝ)) ∧
    (∀ q ∈ box.wLo.toList, (q : ℝ) ≤ w) ∧ (∀ q ∈ box.wHi.toList, w ≤ (q : ℝ))

/-- A checked partition into mass and span boxes gives a checked certificate at every point. -/
theorem ParameterBoxTree.cover {c : Cell} {tree : ParameterBoxTree} {box : ParameterBox}
    (hok : tree.ok c box = true) {p w : ℝ} (hm : box.Mem p w) :
    ∃ leaf : ParameterBox, ∃ evidence : Evidence, leaf.Mem p w ∧ evidence.okParameterFour c leaf = true := by
  induction tree generalizing box with
  | leaf e => exact ⟨box, e, hm, hok⟩
  | massCut q lower upper ihL ihR =>
    simp only [ParameterBoxTree.ok, Bool.and_eq_true] at hok
    rcases le_total p (q : ℝ) with h | h
    · exact ihL hok.1 ⟨hm.1, by simpa using h, hm.2.2⟩
    · exact ihR hok.2 ⟨by simpa using h, hm.2⟩
  | spanCut q lower upper ihL ihR =>
    simp only [ParameterBoxTree.ok, Bool.and_eq_true] at hok
    rcases le_total w (q : ℝ) with h | h
    · exact ihL hok.1 ⟨hm.1, hm.2.1, hm.2.2.1, by simpa using h⟩
    · exact ihR hok.2 ⟨hm.1, hm.2.1, by simpa using h, hm.2.2.2⟩

end Erdos361.Certificates.Row24Signed

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem val_leftParameterFour (D : PackingPrefix U S P a (s - 3 * a))
    (hd : D.d = 1) (hk : D.k = 4) (h : ℕ) :
    (leftParameterFour h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.toPrefixDonor.left h := by
  simp [leftParameterFour, A10.PrefixDonor.left, hd, hk]
  ring

private theorem val_rightParameterFour (D : PackingPrefix U S P a (s - 3 * a))
    (hd : D.d = 1) (hk : D.k = 4) (h : ℕ) :
    (rightParameterFour h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.toPrefixDonor.right h := by
  simp [rightParameterFour, A10.PrefixDonor.right, hd, hk]
  ring

private theorem parameterFour_constraints (D : PackingPrefix U S P a (s - 3 * a))
    (hd : D.d = 1) (hk : D.k = 4) (ha : 0 < a) (_hs : s ≤ 1) (hp : 0 < P (s - 3 * a))
    (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a)) {c : Cell} (hc : c.Mem a s)
    (hbelow : ∀ h, 8 ≤ h → h ≤ c.threshold → D.toPrefixDonor.right h ≤ 1)
    (habove : ∀ h, c.threshold < h → 1 ≤ D.toPrefixDonor.left h)
    {box : ParameterBox} (hm : box.Mem (P (s - 3 * a)) (D.b - a)) :
    ∀ f ∈ box.constraints c, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  have hspan := D.span
  have hwidth := D.span_hi
  norm_num [hd, hk] at hspan hwidth
  have hroom := D.b_le
  have hba := D.b_ge
  obtain ⟨hsLo, hsHi, haLo, haHi⟩ := hc
  change (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a at haLo
  change a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s at haHi
  intro f hf
  simp only [ParameterBox.constraints, Cell.parameterFourConstraints, List.append_assoc, List.mem_append] at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_cutoff,
        val_mass, val_span, val_ramp, Rat.cast_ofNat, Rat.cast_one, sub_nonneg] <;> linarith
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    simpa only [Form.val_sub, val_mass, Form.val_const, sub_nonneg] using hm.1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    simpa only [Form.val_sub, val_mass, Form.val_const, sub_nonneg] using hm.2.1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    simpa only [Form.val_sub, val_span, Form.val_const, sub_nonneg] using hm.2.2.1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    simpa only [Form.val_sub, val_span, Form.val_const, sub_nonneg] using hm.2.2.2 q hq
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    split_ifs with hi
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, val_rightParameterFour D hd hk, sub_nonneg] using
        hbelow (i + 8) (by omega) hi
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, val_leftParameterFour D hd hk, sub_nonneg] using
        habove (i + 8) (lt_of_not_ge hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- A checked parameter-four strip proves the ramp for the actual donor. -/
theorem profile_le_of_parameterFour_strip (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9) (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 4)
    (hp : 0 < P (s - 3 * a))
    (strip : CheckedParameterFourStrip) (hc : strip.cell.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  have hstep := Row6.smallStep_above_prefixTop hP D.top_limit D.d_pos (by rw [hd]; decide)
    (by filter_upwards [D.members, D.step_const] with n h₁ h₂; exact ⟨h₁.2.2, h₂⟩)
  have hmass := packingDonor_floor_of_purity hP h420 (by linarith) hs hsliver D.toPrefixDonor hstep
  have hdvd : D.d ∣ 420 := by rw [hd]; exact one_dvd _
  obtain ⟨q, hq, hleft, hright⟩ := packingDonor_threshold hP D.toPrefixDonor h420 hdvd ha hp
  let h := max 7 (q - 1)
  let c := strip.cell.withThreshold h
  have hh₀ : 7 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  obtain ⟨box, evidence, hm, hcheck⟩ := ParameterBoxTree.cover
    (p := P (s - 3 * a)) (w := D.b - a) (strip.checked h hh₀ hh₁) (by
      simp [ParameterBox.Mem, ParameterBox.unbounded])
  have hcs := parameterFour_constraints D hd hk (by linarith) (by linarith) hp (by linarith) (c := c) hc
    (fun k hk' hkh => by
      change k ≤ h at hkh
      have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
      exact hright k (by omega) (by simpa [hk] using hk') (Subsingleton.elim _ _))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega)) hm
  cases evidence with
  | empty ws =>
    have h := witness_sound (cs := box.constraints c) (f := Form.const (-1)) (ws := ws) hcheck hcs
    norm_num at h
  | rows cert =>
    exact hex.not_ge (profile_le_of_parameterFour_signed hP h420 (by linarith) hs D hd hk hp hcheck hcs)

/-- Slab membership selects a parameter-four certificate strip. -/
theorem profile_le_on_parameterFour_R (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9) (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 4)
    (hp : 0 < P (s - 3 * a))
    (hR : ∃ slab ∈ parameterFourRSlabs, slab.region.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨slab, hslab, hmem⟩ := hR
  obtain ⟨cell, hcell, hc⟩ := Slab.coverCells (List.all_eq_true.mp parameterFourRSlabs_ok slab hslab) hmem
  obtain ⟨strip, -, rfl⟩ := List.mem_map.mp hcell
  exact profile_le_of_parameterFour_strip hP h420 ha hs hsliver D hd hk hp strip hc

end Erdos361.Row24
