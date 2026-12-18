module

public import Erdos361.Certificates.Row24Signed.Three.Index
public import Erdos361.UpperBound.Rows.Row24.DonorThreeSigned
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: coverage of the parameter-three donor

A certified trapezoid covers the scale and cutoff. Its verified chain
of width slices covers the entire span line for each Lev threshold.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem widthChain_cover {c : Cell} {w : ℝ} {lower : Option ℚ} {slices : List WidthSlice}
    (hok : widthChainOK c lower slices = true) (hlo : ∀ q ∈ lower.toList, (q : ℝ) ≤ w) :
    ∃ slice ∈ slices, slice.ok c = true ∧
      (∀ q ∈ slice.lower.toList, (q : ℝ) ≤ w) ∧ (∀ q ∈ slice.upper.toList, w ≤ (q : ℝ)) := by
  induction slices generalizing lower with
  | nil => simp [widthChainOK] at hok
  | cons slice tail ih =>
    simp only [widthChainOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlo' : ∀ q ∈ slice.lower.toList, (q : ℝ) ≤ w := by simpa only [hok.1.1] using hlo
    cases he : slice.upper with
    | none =>
      exact ⟨slice, by simp, hok.1.2, hlo', by simp [he]⟩
    | some q =>
      rcases le_or_gt w (q : ℝ) with h | h
      · exact ⟨slice, by simp, hok.1.2, hlo', by simpa [he]⟩
      · obtain ⟨part, hpart, hchecked, hpartLo, hpartHi⟩ :=
          ih (by simpa only [he] using hok.2) (by simpa using h.le)
        exact ⟨part, List.mem_cons_of_mem _ hpart, hchecked, hpartLo, hpartHi⟩

private theorem threeCell_constraints (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hd : D.d = 1) (hk : D.k = 3) (ha : 0 < a) (hs : s ≤ 1)
    (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a ≤ P (s - 3 * a))
    (hw : D.b - a ≤ 4 * P (s - 3 * a)) {c : Cell} (hc : c.Mem a s)
    (hbelow : ∀ h, 6 ≤ h → h ≤ c.threshold → D.right h ≤ 1)
    (habove : ∀ h, c.threshold < h → 1 ≤ D.left h) {lo hi : Option ℚ}
    (hlo : ∀ q ∈ lo.toList, (q : ℝ) ≤ D.b - a) (hhi : ∀ q ∈ hi.toList, D.b - a ≤ (q : ℝ)) :
    ∀ f ∈ c.threeConstraints lo hi, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  have hspan := D.span
  norm_num [hd, hk] at hspan
  have hroom := D.b_le
  have hba := D.b_ge
  obtain ⟨hsLo, hsHi, haLo, haHi⟩ := hc
  change (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a at haLo
  change a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s at haHi
  intro f hf
  simp only [Cell.threeConstraints, List.append_assoc, List.mem_append] at hf
  rcases hf with hf | hf | hf | hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_cutoff,
        val_mass, val_span, val_ramp, Rat.cast_ofNat, Rat.cast_one, sub_nonneg] <;> linarith
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    simpa only [Form.val_sub, val_span, Form.val_const, sub_nonneg] using hlo q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    simpa only [Form.val_sub, val_span, Form.val_const, sub_nonneg] using hhi q hq
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    split_ifs with hi
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, val_rightThree D hd hk, sub_nonneg] using
        hbelow (i + 6) (by omega) hi
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, val_leftThree D hd hk, sub_nonneg] using
        habove (i + 6) (lt_of_not_ge hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- A checked parameter-three strip proves the ramp for the actual donor and cutoff. -/
theorem profile_le_of_three_strip (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 3)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 4 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1)
    (strip : CheckedThreeStrip) (hc : strip.cell.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  have hstep := Row6.smallStep_above_prefixTop hP hy (by decide : 1 ≤ 1) (by decide : 1 < 8) hdata
  have hmass := packingDonor_floor_of_purity hP h420 (by linarith) hs hsliver D hstep
  have hdvd : D.d ∣ 420 := by rw [hd]; exact one_dvd _
  obtain ⟨q, hq, hleft, hright⟩ := packingDonor_threshold hP D h420 hdvd ha hp
  let h := max 5 (q - 1)
  let c := strip.cell.withThreshold h
  have hh₀ : 5 ≤ h := le_max_left _ _
  have hh₁ : h ≤ 12 := max_le (by norm_num) (by omega)
  obtain ⟨slice, -, hchecked, hlo, hhi⟩ :=
    widthChain_cover (w := D.b - a) (strip.checked h hh₀ hh₁) (by simp)
  have hcs := threeCell_constraints D hd hk (by linarith) (by linarith) hp (by linarith) hw
    (c := c) hc (fun k hk' hkh => by
      change k ≤ h at hkh
      have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
      exact hright k (by omega) (by simpa [hk] using hk') (Subsingleton.elim _ _))
    (fun k hkh => by
      change h < k at hkh
      exact hleft k (by omega)) hlo hhi
  cases he : slice.evidence with
  | empty ws =>
    have hz := witness_sound (cs := c.threeConstraints slice.lower slice.upper)
      (f := Form.const (-1)) (ws := ws) (by simpa only [WidthSlice.ok, he] using hchecked) hcs
    norm_num at hz
  | rows cert =>
    exact hex.not_ge (profile_le_of_three_signed hP h420 (by linarith) hs D hd hk hp hw hy hdata
      (by simpa only [WidthSlice.ok, he] using hchecked) hcs)

/-- An exact slab cover transfers the strip proofs to the entire region. -/
theorem profile_le_on_three_R (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 11 ≤ a) (hs : s ≤ 4 / 9)
    (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 3)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 4 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1)
    (hR : ∃ slab ∈ threeRSlabs, slab.region.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨slab, hslab, hmem⟩ := hR
  obtain ⟨cell, hcell, hc⟩ := Slab.coverCells (List.all_eq_true.mp threeRSlabs_ok slab hslab) hmem
  obtain ⟨strip, -, rfl⟩ := List.mem_map.mp hcell
  exact profile_le_of_three_strip hP h420 ha hs hsliver D hd hk hp hw hy hdata strip hc

end Erdos361.Row24
