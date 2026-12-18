module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.Outer.LevLattice
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A physical reserve from a dense top label

The positive prefix of a fixed label produces a run in its doubled label. Padding this run
by the least member yields every target in that class above twice the finite deficit. -/

@[expose] public section

namespace Erdos361

/-- The cutoff plus one lattice step minus the occupied length of a positive prefix label. -/
noncomputable def topLabelDeficit (S : AddSubmonoid ℕ) (E d : ℕ) (r : ZMod d) : ℕ :=
  E + d - d * (labelMembers S E d r).card

/-- The finite deficit of an occupied class pays for its least positive representative. -/
theorem exists_mem_le_topLabelDeficit {S : AddSubmonoid ℕ} {E d : ℕ} {r : ZMod d}
    (hd : 0 < d) (h : (labelMembers S E d r).Nonempty) :
    ∃ X ∈ labelMembers S E d r, X ≤ topLabelDeficit S E d r := by
  let T := labelMembers S E d r
  let X := T.min' h
  have hX : X ∈ T := T.min'_mem h
  have hXE := (mem_labelMembers.mp hX).2.1
  have hp := card_mul_le_of_same_label hd T r (lo := X) (hi := E) fun z hz =>
    ⟨T.min'_le z hz, (mem_labelMembers.mp hz).2.1, (mem_labelMembers.mp hz).2.2.2⟩
  refine ⟨X, hX, ?_⟩
  change X ≤ E + d - d * T.card
  omega

/-- Two occurrences of a dense physical class, padded by the least positive member,
fill the doubled class above twice its finite deficit. -/
theorem mem_of_topLabelReserve {S : AddSubmonoid ℕ} {E d x n : ℕ} {r : ZMod d}
    (hd : 0 < d) (hdx : d ∣ x) (hx : 0 < x) (hxS : x ∈ S)
    (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdense : 2 * topLabelDeficit S E d r ≤ E)
    (hnr : (n : ZMod d) = r + r) (hn : 2 * topLabelDeficit S E d r ≤ n) : n ∈ S := by
  classical
  let T := labelMembers S E d r
  have hT : T.Nonempty := by
    by_contra! h
    have hc : T.card = 0 := by simp [h]
    change 2 * (E + d - d * T.card) ≤ E at hdense
    rw [hc, Nat.mul_zero, Nat.sub_zero] at hdense
    omega
  let X := T.min' hT
  let Y := T.max' hT
  have hXm : X ∈ T := T.min'_mem hT
  have hYm : Y ∈ T := T.max'_mem hT
  obtain ⟨hXpos, _, hXS, hrX⟩ := mem_labelMembers.mp hXm
  have hxX : x ≤ X := hxmin X hXS (by omega)
  have hYE : Y ≤ E := (mem_labelMembers.mp hYm).2.1
  have hXY : X ≤ Y := T.min'_le _ hYm
  have hclass (z : ℕ) (hz : z ∈ T) : X ≤ z ∧ z ≤ Y ∧ z ≡ X [MOD d] :=
    ⟨T.min'_le _ hz, T.le_max' _ hz, (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      ((mem_labelMembers.mp hz).2.2.2.trans hrX.symm)⟩
  let A := T.image fun z => (z - X) / d
  let L := (Y - X) / d
  obtain ⟨hc, _, _, hA, hback⟩ := normalize_facts hXm hYm hclass
  change A.card = T.card at hc
  have hAL : A ⊆ Finset.range (L + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hA hi)).2)
  have hcap : A.card ≤ L + 1 := (Finset.card_le_card hAL).trans_eq (Finset.card_range _)
  let D := L + 1 - A.card
  have hD : D + A.card = L + 1 := Nat.sub_add_cancel hcap
  have hL : d * L = Y - X :=
    Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hXY).mp (hclass Y hYm).2.2.symm)
  have hspan : X + d * L = Y := by omega
  have hDs : d * D + d * T.card = d * L + d := by
    simpa only [Nat.mul_add, Nat.mul_one, hc] using congrArg (d * ·) hD
  let F := topLabelDeficit S E d r
  have hF : F + d * T.card = E + d := by
    change E + d - d * T.card + d * T.card = E + d
    apply Nat.sub_add_cancel
    omega
  change 2 * F ≤ E at hdense
  change 2 * F ≤ n at hn
  have hxφ : d * (x / d) = x := Nat.mul_div_cancel' hdx
  have hφ : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hx hdx) hd
  have hwidth : 4 * D + x / d ≤ 2 * L + 1 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc d * (4 * D + x / d) = 4 * (d * D) + x := by rw [Nat.mul_add, hxφ]; ring
      _ ≤ 2 * (d * L) + d := by omega
      _ = d * (2 * L + 1) := by ring
  have hmod : (d : ℤ) ∣ (n : ℤ) - 2 * X := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hnr, hrX, two_mul, sub_self]
  refine Shared.mem_of_run (W := (2 : ℤ) * X) (D := 2 * D) hxS hxφ hφ hd ?_ hmod ?_
  · intro i hi
    have hmem := mem_of_denseProgressionDouble A hAL (fun j hj =>
      (mem_labelMembers.mp (hback j hj)).2.2.1) (g := 2 * D + i) (by omega) (by omega)
    exact ⟨_, hmem, by push_cast; rfl⟩
  · have hleft : 2 * X + d * (2 * D) ≤ n := by
      rw [show d * (2 * D) = 2 * (d * D) by ring]
      omega
    exact_mod_cast hleft

/-- A word of physical weight `w` may be followed by a dense reserve whenever the
residue matches and the remaining budget pays twice its deficit. -/
theorem mem_of_word_topLabelReserve {S : AddSubmonoid ℕ} {E d x n w : ℕ} {r : ZMod d}
    (hd : 0 < d) (hdx : d ∣ x) (hx : 0 < x) (hxS : x ∈ S)
    (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdense : 2 * topLabelDeficit S E d r ≤ E) (hwS : w ∈ S)
    (hnr : (n : ZMod d) = (w : ZMod d) + (r + r))
    (hn : w + 2 * topLabelDeficit S E d r ≤ n) : n ∈ S := by
  have hwn : w ≤ n := by omega
  have hm : ((n - w : ℕ) : ZMod d) = r + r := by rw [Nat.cast_sub hwn, hnr]; abel
  have hrest := mem_of_topLabelReserve hd hdx hx hxS hxmin hdense hm (by omega)
  simpa only [Nat.sub_add_cancel hwn] using S.add_mem hrest hwS

end Erdos361
