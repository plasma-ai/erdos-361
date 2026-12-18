module

public import Erdos361.UpperBound.Outer.LowBands.Band5OnsetPhysical
public import Erdos361.Certificates.LowBandsDense.Band5Aperiodic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Word bounds in the preliminary Band 5 scan -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.Band5Onset (Completes Physical u)
open Certificates.Band5Transport (Word label)
open Certificates.LowBandsDense Certificates.LowBandsDense.Kernel
open Certificates.LowBandsDense.Band5ShiftedScan

/-- A one-label reach test identifies occupancy of a value in the normalized row. -/
theorem band5_hit_one_iff {d i : ℕ} [NeZero d] (A : Finset (ZMod d)) (hi : i < d) :
    hit (reach d (labelList A) 1) i = true ↔ i ∈ 0 :: labelList A := by
  rw [← labels_reach_one A]
  simp [hit, hi]

/-- A reached complementary residue supplies three labels after padding with zero. -/
theorem band5_completes_of_hit {d b i j : ℕ} [NeZero d] (A : Finset (ZMod d))
    (hb : b < d) (hi : i < d) (hj : j < d)
    (h : hit (reach d (labelList A) 3) ((b + 2 * d - i - j) % d) = true) :
    Completes d b (0 :: labelList A) i j := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨-, W, hlen, hmem, hsum⟩ := (testBit_reach hd
    (fun k hk => (labelList_range hk).2) 3 ((b + 2 * d - i - j) % d)).mp h
  let V := W ++ List.replicate (3 - W.length) 0
  have hvlen : V.length = 3 := by simp [V, Nat.add_sub_of_le hlen]
  have hvsum : V.sum = W.sum := by simp [V, List.sum_append]
  have hV : ∀ k ∈ V, k ∈ 0 :: labelList A := by
    intro k hk
    rcases List.mem_append.mp hk with hw | hz
    · exact List.mem_cons_of_mem 0 (hmem k hw)
    · rw [(List.mem_replicate.mp hz).2]
      exact List.mem_cons_self
  have htarget : (i + j + V.sum) % d = b := by
    calc
      _ = (i + j + V.sum % d) % d := (Nat.add_mod_mod _ _ _).symm
      _ = (i + j + (b + 2 * d - i - j)) % d := by rw [hvsum, hsum, Nat.add_mod_mod]
      _ = (b + 2 * d) % d := by congr 1; omega
      _ = b := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  obtain ⟨v, w, x, heq⟩ := List.length_eq_three.mp hvlen
  refine ⟨v, hV _ (by simp [heq]), w, hV _ (by simp [heq]), x, hV _ (by simp [heq]), ?_⟩
  simpa [heq, Nat.add_assoc] using htarget

/-- The scan and onset certificates encode the same residue after the donor pair. -/
theorem band5_shiftedTarget_eq {d b r : ℕ} [NeZero d] (hr : r < d) :
    Certificates.Band5Onset.shiftedTarget d b r = shiftedTarget d b r := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 : (2 * r) % d ≤ b + d := (Nat.mod_lt _ hd).le.trans (Nat.le_add_left _ _)
  have h2 : 2 * r ≤ b + 2 * d := by omega
  have hcast : (Certificates.Band5Onset.shiftedTarget d b r : ZMod d) =
      (shiftedTarget d b r : ZMod d) := by
    simp only [Certificates.Band5Onset.shiftedTarget, shiftedTarget, ZMod.natCast_mod,
      Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
    ring
  have honset : Certificates.Band5Onset.shiftedTarget d b r < d := Nat.mod_lt _ hd
  have hscan : shiftedTarget d b r < d := Nat.mod_lt _ hd
  simpa only [ZMod.val_natCast_of_lt honset, ZMod.val_natCast_of_lt hscan] using congrArg ZMod.val hcast

/-- An absent positive word consumes the full cutoff, including when some letters are zero. -/
theorem band5_absent_word_onsets {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {z : ZMod d → ℝ}
    (σ : ZMod d ≃+ ZMod d) (hP : StandingProfile U S P a)
    (hZ : PositiveLabelOnsets U S u d A z) (hA0 : 0 ∈ A)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊u * n⌋₊ = A)
    (W : List ℕ) (hne : W ≠ []) (hW : ∀ j ∈ W, j ∈ 0 :: labelList (A.image σ))
    (hout : label d W ∉ 0 :: labelList (A.image σ)) :
    u ≤ (W.map fun j => z (σ.symm (j : ZMod d))).sum := by
  let f (j : ℕ) := σ.symm (j : ZMod d)
  have hlabels := band5Labels_eq_labelList σ hA0
  rw [← hlabels] at hW hout
  have hmem : ∀ x ∈ W.map f, x ∈ A := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact (mem_band5Labels.mp (hW j hj)).2
  have hsum : (W.map f).sum = f (label d W) := by
    rw [show W.map f = (W.map fun i : ℕ => (i : ZMod d)).map σ.symm from by simp [List.map_map, f],
      ← map_list_sum, ← Nat.cast_list_sum]
    simp [f, label, ZMod.natCast_mod]
  have hmissing : f (label d W) ∉ A := fun hin =>
    hout (mem_band5Labels.mpr ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d)), hin⟩)
  have hrow := hZ.closure hP hA (W.map f) hmem (by simpa using hne)
  rw [hsum, ite_eq_right hmissing, List.map_map] at hrow
  change u ≤ ((W.flatMap fun j : ℕ => [(j : ZMod d)]).map fun j => z (σ.symm j)).sum
  rw [← List.map_eq_flatMap, List.map_map]
  exact hrow

/-- The mass and onset of each letter together consume at most one cutoff per copy. -/
theorem band5_word_mass_onsets_le {B W : List ℕ} {m z : ℕ → ℝ}
    (hfit : ∀ i ∈ B, m i + z i ≤ u) (hW : ∀ i ∈ W, i ∈ B) :
    (W.map m).sum + (W.map z).sum ≤ (W.length : ℝ) * u := by
  induction W with
  | nil => simp
  | cons i W ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hfit i (hW i List.mem_cons_self), ih fun j hj => hW j (List.mem_cons_of_mem _ hj)]

/-- A shifted word loses thirteen quarters of the cutoff from its scaled mass budget. -/
theorem band5_shifted_mass_scaled {a : ℝ} (ha : 0 ≤ a) (h : ℕ) :
    (massScale : ℝ) * ((h : ℝ) * u - (1 - 2 * u + a)) ≤
    ((4 * h - 13 : ℕ) : ℝ) * (units / 4) := by
  by_cases hh : 13 ≤ 4 * h
  · rw [Nat.cast_sub hh, Nat.cast_mul]
    norm_num [massScale, units, u]
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
    have hh' : (4 : ℝ) * h ≤ 13 := by exact_mod_cast (show 4 * h ≤ 13 by omega)
    norm_num [massScale, u]
    linarith

/-- Normalized pair caps follow from the absent and shifted word budgets. -/
theorem band5_pairUpper_of_physical {d b r : ℕ} [NeZero d] (A : Finset (ZMod d))
    (hA0 : 0 ∈ A) (hb : b < d) (hr : r < d) {a : ℝ} {m z : ℕ → ℝ}
    (hphys : Physical d b r (0 :: labelList A) a m z)
    (habsent : ∀ W : List ℕ, W ≠ [] → (∀ j ∈ W, j ∈ 0 :: labelList A) →
      label d W ∉ 0 :: labelList A → u ≤ (W.map z).sum)
    {i j U V : ℕ} (hi : i ∈ 0 :: labelList A) (hj : j ∈ 0 :: labelList A)
    (hU : (massScale : ℝ) * m i ≤ U) (hV : (massScale : ℝ) * m j ≤ V) :
    (massScale : ℝ) * m i + (massScale : ℝ) * m j ≤
    (pairUpper d b r (reach d (labelList A) 1) (reach d (labelList A) 3) i j U V : ℝ) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hi' := (cast_mem hA0 hi).2
  have hj' := (cast_mem hA0 hj).2
  have hm0 (k : ℕ) (hk : k ∈ 0 :: labelList A) : 0 ≤ (massScale : ℝ) * m k :=
    mul_nonneg (by positivity) (hphys.mass_nonneg k hk)
  refine pairUpper_sound hU hV (hm0 i hi) (hm0 j hj) ?_ ?_ ?_
  · intro hcase
    have hpair := hphys.pair i hi j hj (hcase.imp
      (fun hfalse hmem => Bool.false_ne_true (hfalse.symm.trans
        ((band5_hit_one_iff A (Nat.mod_lt _ hd)).mpr hmem)))
      (band5_completes_of_hit A hb hi' hj'))
    norm_num [massScale, units, u] at hpair ⊢
    linarith
  · intro h k hh hk _ hmiss
    let W := List.replicate h i ++ List.replicate k j
    have hW : ∀ v ∈ W, v ∈ 0 :: labelList A := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (List.mem_replicate.mp hv).2.symm ▸ hi
      · exact (List.mem_replicate.mp hv).2.symm ▸ hj
    have hWlabel : label d W = (h * i + k * j) % d := by
      simp [W, label, List.sum_append]
    have hout : label d W ∉ 0 :: labelList A := by
      rw [hWlabel]
      exact fun hin => Bool.false_ne_true (hmiss.symm.trans
        ((band5_hit_one_iff A (Nat.mod_lt _ hd)).mpr hin))
    have hrow := habsent W (by simp [W, hh.ne']) hW hout
    have hmass := band5_word_mass_onsets_le hphys.box hW
    simp only [W, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      List.length_append, List.length_replicate, nsmul_eq_mul, Nat.cast_add] at hrow hmass
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ h + k by omega), Nat.cast_add, Nat.cast_one]
    norm_num [massScale, units, u] at hrow hmass ⊢
    nlinarith only [hrow, hmass]
  · intro h k hh _ _ hi0 hj0 hshift
    let W := List.replicate h i ++ List.replicate k j
    have hW : Word (0 :: labelList A) W := by
      refine ⟨by simp [W, hh.ne'], ?_⟩
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (List.mem_replicate.mp hv).2.symm ▸ ⟨hi0, hi⟩
      · exact (List.mem_replicate.mp hv).2.symm ▸ ⟨hj0, hj⟩
    have hlab : label d W = Certificates.Band5Onset.shiftedTarget d b r := by
      simpa [W, label, List.sum_append, List.sum_replicate_nat, band5_shiftedTarget_eq hr] using hshift
    have hrow := hphys.shifted W hW hlab
    have hmass := band5_word_mass_onsets_le hphys.box (fun v hv => (hW.2 v hv).2)
    simp only [W, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      List.length_append, List.length_replicate, nsmul_eq_mul, Nat.cast_add] at hrow hmass
    rw [Nat.mul_div_assoc _ (by decide : 4 ∣ units), Nat.cast_mul]
    have hscaled := band5_shifted_mass_scaled hphys.scale_nonneg (h + k)
    rw [Nat.cast_add] at hscaled
    norm_num [massScale, units] at hscaled ⊢
    nlinarith only [hrow, hmass, hscaled]

end Erdos361
