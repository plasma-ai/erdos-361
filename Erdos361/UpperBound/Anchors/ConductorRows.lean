module

public import Erdos361.UpperBound.General.LabelRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Label inequalities for literal conductor bounds

A positive-mass label has a representative below the cutoff minus its mass, up to
arbitrarily small slack. Translating another label by that representative loses at most
the width of the translation at the top of the prefix. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Anchors

/-- A label of mass `μ r > 0` has representatives costing at most `s - μ r`. -/
theorem labelCost_of_width {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {e : ℕ} (he : 0 < e) {μ lam : ZMod e → ℝ} (hP : StandingProfile l S P a)
    (hs : 0 ≤ s) (hL : LabelProfile l S s e μ lam) {r : ZMod e} (hr : 0 < μ r) :
    LabelCost l S e r (s - μ r) := by
  obtain ⟨m, hm, hcost⟩ := labelCost_of_leastScale hP.le_atTop hL hr
  refine ⟨m, hm, fun ε hε => (hcost ε hε).mono fun n hn => hn.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [(labelPacking he hP hs hL hr).1])
    (Nat.cast_nonneg n)

/-- Translating the first label by one representative of the second label loses at most the
width of the translation at the top of the prefix, plus its rounding term. -/
private theorem labelCard_le_add_of_translate {S : AddSubmonoid ℕ} {E e m : ℕ}
    (he : 0 < e) {r u : ZMod e} (hm : m ∈ S) (hmu : (m : ZMod e) = u) :
    e * (labelMembers S E e r).card ≤ e * (labelMembers S E e (r + u)).card + m + e := by
  classical
  let A := labelMembers S E e r
  let L := A.filter (fun z => z + m ≤ E)
  let H := A.filter (fun z => ¬ z + m ≤ E)
  have hL : L.card ≤ (labelMembers S E e (r + u)).card := by
    apply Finset.card_le_card_of_injOn (fun z => z + m)
    · intro z hz
      obtain ⟨hzA, hzcut⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz0, _, hzS, hzr⟩ := mem_labelMembers.mp hzA
      exact mem_labelMembers.mpr ⟨show 1 ≤ z + m by omega, hzcut, S.add_mem hzS hm, by
        rw [Nat.cast_add, hzr, hmu]⟩
    · intro x _ y _ hxy
      exact Nat.add_right_cancel hxy
  have hH : e * H.card ≤ m + e := by
    refine (card_mul_le_of_same_label (lo := E - m) (hi := E) he H r ?_).trans ?_
    · intro z hz
      obtain ⟨hzA, hzcut⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hzE, _, hzr⟩ := mem_labelMembers.mp hzA
      exact ⟨by omega, hzE, hzr⟩
    · omega
  have hsplit : L.card + H.card = A.card := Finset.card_filter_add_card_filter_not _
  change e * A.card ≤ _
  rw [← hsplit, Nat.mul_add]
  exact (Nat.add_le_add (Nat.mul_le_mul_left e hL) hH).trans_eq (Nat.add_assoc _ _ _).symm

/-- A representative of cost `κ` translates one mass into the sum label, with loss at most
`κ` from truncation at the common cutoff. -/
theorem labelMass_sub_le_of_labelCost {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {s κ : ℝ} {e : ℕ} (he : 0 < e) (hl : l ≤ atTop) {μ lam : ZMod e → ℝ}
    (hL : LabelProfile l S s e μ lam) {r u : ZMod e} (hcost : LabelCost l S e u κ) :
    μ r - κ ≤ μ (r + u) := by
  obtain ⟨m, hm, hmε⟩ := hcost
  by_contra! h
  let ε := (μ r - κ - μ (r + u)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have herr : Tendsto (fun n : ℕ => (e : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hright : Tendsto (fun n : ℕ =>
      (e * (labelMembers (S n) ⌊s * n⌋₊ e (r + u)).card : ℝ) / n + (κ + ε) + (e : ℝ) / n)
      l (𝓝 (μ (r + u) + (κ + ε))) := by
    simpa only [add_zero] using ((hL.mass (r + u)).add tendsto_const_nhds).add herr
  have hfinal := le_of_tendsto_of_tendsto (hL.mass r) hright (by
    filter_upwards [hm, hmε ε hε, hl (eventually_gt_atTop 0)] with n hn hmle hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hcard := labelCard_le_add_of_translate (E := ⌊s * n⌋₊) (r := r) he hn.1 hn.2
    have hcast :
        (e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e r).card ≤
          (e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e (r + u)).card + m n + e := by
      exact_mod_cast hcard
    have hle : (m n : ℝ) / n ≤ κ + ε := (div_le_iff₀ hn').mpr hmle
    calc
      _ ≤ ((e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e (r + u)).card + m n + e) / n :=
        div_le_div_of_nonneg_right hcast hn'.le
      _ ≤ _ := by rw [add_div, add_div]; linarith)
  dsimp [ε] at hfinal
  linarith

/-- If a nonempty word of positive-mass labels lands in a zero-mass label, its total input
mass is at most `(h - 1) * s`. Translate the first label by one lift from each other slot. -/
theorem labelMass_word_le_of_absent {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} {e h : ℕ} (he : 0 < e) (hP : StandingProfile l S P a)
    (hs : 0 ≤ s) {μ lam : ZMod e → ℝ} (hL : LabelProfile l S s e μ lam)
    (w : Fin h → ZMod e) (hh : 1 ≤ h) (hw : ∀ i, 0 < μ (w i)) (h0 : μ (∑ i, w i) = 0) :
    ∑ i, μ (w i) ≤ ((h : ℝ) - 1) * s := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hcost : LabelCost l S e (∑ i : Fin k, w i.succ) (∑ i : Fin k, (s - μ (w i.succ))) :=
    labelCost_sum fun i => labelCost_of_width he hP hs hL (hw i.succ)
  have hrow := labelMass_sub_le_of_labelCost (r := w 0) he hP.le_atTop hL hcost
  rw [← Fin.sum_univ_succ w, h0] at hrow
  rw [Fin.sum_univ_succ]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hrow
  push_cast
  linarith

end Erdos361.Anchors
