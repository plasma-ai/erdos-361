module

public import Erdos361.Exact.FourthProfileDefs
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The odd progression is confined to the common join -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {μ lam : ZMod 2 → ℝ}

/-- A positive amount of the odd label is lost at every earlier cutoff. -/
theorem fourth_odd_left (hP : StandingProfile U S P a)
    (hL : LabelProfile U S (7 / 30) 2 μ lam) (hm : μ 1 = 7 / 30 - 1 / 6)
    (hl : lam 1 = 1 / 6) (hs : 0 ≤ s) (hu : s < 7 / 30) : P s < P (7 / 30) := by
  obtain ⟨ν, κ, hK⟩ := exists_labelProfile (S := S) U hs 2
  have hsub (n : ℕ) (r : ZMod 2) :
      labelMembers (S n) ⌊s * n⌋₊ 2 r ⊆ labelMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊ 2 r := by
    intro z hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_labelMembers.mp hz
    exact mem_labelMembers.mpr ⟨h₁, h₂.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg n))), h₃, h₄⟩
  have hle (i : ZMod 2) : ν i ≤ μ i := by
    apply le_of_tendsto_of_tendsto' (hK.mass i) (hL.mass i)
    intro n
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card (hsub n i))) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hlt : ν 1 < μ 1 := by
    rcases le_or_gt (ν 1) 0 with h | h
    · linarith
    obtain ⟨x, hx, hX⟩ := hL.least 1 (by linarith)
    obtain ⟨y, hy, hY⟩ := hK.least 1 h
    have hmin : lam 1 ≤ κ 1 := by
      apply le_of_tendsto_of_tendsto hX hY
      filter_upwards [hx, hy] with n hxn hyn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hxn.2 _ (hsub n 1 hyn.1)))
        (Nat.cast_nonneg _)
    linarith [(labelPacking (by decide : 0 < 2) hP hs hK h).1]
  have hsum : ∑ i, ν i < ∑ i, μ i :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨1, Finset.mem_univ _, hlt⟩
  rw [sum_labelMass hP.toIsProfile hK, sum_labelMass hP.toIsProfile hL] at hsum
  exact lt_of_mul_lt_mul_left hsum (Nat.cast_nonneg 2)

/-- After taking the shell member and two least odd members, the odd
prefix and its reflection are disjoint subsets of one odd interval. -/
private theorem odd_reflection {S : AddSubmonoid ℕ} {n E x y : ℕ}
    (ho : n ∉ S) (hy : y ∈ S) (hres : (y : ZMod 2) = n)
    (hx : x ∈ labelMembers S E 2 1) (hmin : ∀ z ∈ labelMembers S E 2 1, x ≤ z)
    (hfit : y + 3 * x + E ≤ n) :
    4 * (labelMembers S E 2 1).card + y + 4 * x ≤ n + 2 := by
  let A := labelMembers S E 2 1
  let B := A.image (fun z => n - (y + x + x + z))
  have hb (z : ℕ) (hz : z ∈ A) : y + x + x + z ≤ n := by
    have := (mem_labelMembers.mp hz).2.1
    omega
  have hcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro z hz w hw he
    have := hb z hz
    have := hb w hw
    dsimp at he
    omega
  have hxS := (mem_labelMembers.mp hx).2.2.1
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw'
    have h := S.add_mem (S.add_mem (S.add_mem (S.add_mem hy hxS) hxS)
      (mem_labelMembers.mp hz).2.2.1) (mem_labelMembers.mp hw).2.2.1
    exact ho (by rwa [Nat.add_sub_cancel' (hb z hz)] at h)
  have hbound := card_mul_le_of_same_label (by decide : 0 < 2) (A ∪ B) 1
    (lo := x) (hi := n - (y + 3 * x)) (by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨_, hzE, _, hr⟩ := mem_labelMembers.mp hz
        exact ⟨hmin z hz, by omega, hr⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      have hwE := (mem_labelMembers.mp hw).2.1
      have := hmin w hw
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.cast_sub (hb w hw), Nat.cast_add, Nat.cast_add, Nat.cast_add, hres,
        (mem_labelMembers.mp hx).2.2.2, (mem_labelMembers.mp hw).2.2.2]
      generalize (n : ZMod 2) = r
      fin_cases r <;> decide)
  rw [Finset.card_union_of_disjoint hdis, hcard] at hbound
  have := (mem_labelMembers.mp hx).2.1
  change 4 * A.card + y + 4 * x ≤ n + 2
  omega

/-- A dense extension supplies a member of the target parity. Four
odd prefix members would then complete the target. -/
theorem fourth_odd_right (hP : StandingProfile U S P a)
    (hL : LabelProfile U S (7 / 30) 2 μ lam) (hm : μ 1 = 7 / 30 - 1 / 6)
    (hl : lam 1 = 1 / 6) (hs : 7 / 30 < s) (hu : s < 1 / 4)
    (hfull : P s - P (7 / 30) = s - 7 / 30) : False := by
  obtain ⟨y, Y, hy, hY, hlo, hhi⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop (by norm_num : (0 : ℝ) ≤ 7 / 30))
    (tendsto_floor_mul_div hP.le_atTop (by linarith : 0 ≤ s))
    hs (fun n => (n : ZMod 2)) (by norm_num; linarith)
  obtain ⟨x, hx, hX⟩ := hL.least 1 (by linarith)
  have hfit := (hY.add (hX.const_mul 3)).eventually
    (gt_mem_nhds (show Y + 3 * lam 1 < 1 - 7 / 30 by linarith))
  have hle : 2 * μ 1 + Y + 4 * lam 1 ≤ 1 + 0 := by
    apply le_of_tendsto_of_tendsto ((((hL.mass 1).const_mul 2).add hY).add (hX.const_mul 4))
      (tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left
        hP.le_atTop))
    filter_upwards [hx, hy, hfit, hP.omits, hP.le_atTop (eventually_gt_atTop 0)]
      with n hxn hyn hfn ho hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hn'] at hfn
    have hE : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
    have hf : y n + 3 * x n + ⌊(7 / 30 : ℝ) * n⌋₊ ≤ n := by
      exact_mod_cast (show (y n : ℝ) + 3 * x n + ⌊(7 / 30 : ℝ) * n⌋₊ ≤ n by linarith)
    have h := odd_reflection ho hyn.1 hyn.2 hxn.1 hxn.2 hf
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_le_iff₀ hn',
      add_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
    norm_num
    linarith [show 4 * ((labelMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊ 2 1).card : ℝ) +
      y n + 4 * x n ≤ n + 2 by exact_mod_cast h]
  linarith

end Erdos361.Reciprocal
