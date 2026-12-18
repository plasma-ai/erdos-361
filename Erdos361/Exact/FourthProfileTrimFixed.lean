module

public import Erdos361.Exact.FourthProfileTrimRanks
public import Erdos361.UpperBound.Rows.Row0.MixedWindow
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding fixed quotients at the large-minimum join -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Four copies of the full prefix and one of the shorter prefix
project to a common quotient of order e. -/
def FourthTrimRows (S : AddSubmonoid ℕ) (n E Z e : ℕ) : Prop :=
  0 < e ∧ e ∣ leastPositive S ∧
    (n : ZMod e) ∉ (4 : ℕ) • rowResidues S e E + rowResidues S e Z ∧
    4 * (rowResidues S e E).card + (rowResidues S e Z).card ≤ e + 3 ∧
    (rowResidues S (leastPositive S) E).card * e ≤ (rowResidues S e E).card * leastPositive S ∧
    (rowResidues S (leastPositive S) Z).card * e ≤ (rowResidues S e Z).card * leastPositive S

private theorem fourth_trim_count {e : ℕ} [NeZero e] {E : ℕ → ℕ} {c : ℝ}
    (hP : StandingProfile U S P a)
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c))
    {B : Finset (ZMod e)} (hB : ∀ᶠ n in U, rowResidues (S n) e (E n) ⊆ B) :
    P c * e ≤ B.card * max 0 (c - a) := by
  have h := A1.prefix_le_of_labels hP E hE B
    (hB.mono fun _ h _ hz _ hle => h (natCast_mem_rowResidues hz hle))
    (fun _ n => (leastPositive (S n) : ℝ)) (fun _ => a) (fun _ => hP.scale)
    (fun _ => Eventually.of_forall fun n z hz h₁ _ => by
      exact_mod_cast (Nat.sInf_le ⟨h₁, hz⟩ : leastPositive (S n) ≤ z))
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

/-- Only the projected counts in the last window and the two
prefix widths are needed to reduce a fixed order to eleven. -/
theorem fourth_trim_fixed {e : ℕ} {E Z : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 10 ≤ a) (hu : a ≤ 2 / 15) (hm : P (7 / 30) = 1 / 30)
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)))
    (hw : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (E n)).card : ℝ) / n)
      U (𝓝 (windowMass P a (7 / 30))))
    (hZ : ∀ᶠ n : ℕ in U, ⌊(7 / 30 - a) * n⌋₊ ≤ Z n ∧ Z n ≤ E n)
    (hf : ∀ᶠ n in U, FourthTrimRows (S n) n (E n) (Z n) e) : False := by
  classical
  obtain ⟨_, he, _⟩ := hf.exists
  let _ : NeZero e := ⟨he.ne'⟩
  have hlabels : ∀ᶠ n in U, ∃ B C : Finset (ZMod e),
      rowResidues (S n) e (E n) = B ∧ rowResidues (S n) e (Z n) = C :=
    Eventually.of_forall fun _ => ⟨_, _, rfl, rfl⟩
  obtain ⟨B, hB⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hlabels
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hB
  obtain ⟨n, hn, h₁, h₂, hdiv⟩ := (hf.and (hC.and (hZ.and hS))).exists
  obtain ⟨-, -, hmiss, hr, -⟩ := hn
  rw [h₁.1, h₁.2] at hmiss hr
  have hc : 0 ∈ C := h₁.2 ▸ zero_mem_rowResidues (S n) e (Z n)
  have hsub : C ⊆ B := h₁.1 ▸ h₁.2 ▸ rowResidues_mono (S n) e h₂.2
  have hd : ¬ e ∣ 420 := by
    intro hd
    apply hmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdiv.1)]
    have hb : (0 : ZMod e) ∈ (4 : ℕ) • B := by
      have h : (0 : ZMod e) ∈ B + B := Finset.mem_add.mpr ⟨0, hsub hc, 0, hsub hc, zero_add _⟩
      rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, two_nsmul]
      exact Finset.mem_add.mpr ⟨0, h, 0, h, zero_add _⟩
    exact Finset.mem_add.mpr ⟨0, hb, 0, hc, zero_add _⟩
  have h₈ : e = 8 → B.card ≤ 1 := by
    rintro rfl
    exact fourth_trim_eight hdiv.1 (hsub hc) hc hmiss
  have ht := fourth_trim_count hP hE (B := B) (hC.mono fun _ h => by rw [h.1])
  rw [hm, max_eq_right (by linarith : 0 ≤ 7 / 30 - a)] at ht
  have hp := fourth_trim_count (E := fun n => ⌊(7 / 30 - a) * n⌋₊) (c := 7 / 30 - a)
    hP (tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by linarith)))) (B := C) (by
        filter_upwards [hC, hZ] with n h h'
        rw [← h.2]
        exact rowResidues_mono _ _ h'.1)
  rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by linarith] at hp
  have hcap : (e : ℝ) * windowMass P a (7 / 30) ≤ B.card * a := by
    apply le_of_tendsto_of_tendsto (hw.const_mul _) (hP.scale.const_mul _)
    filter_upwards [hf, hC] with n hn h
    have hbound := hn.2.2.2.2.1
    rw [h.1, Nat.mul_comm _ e] at hbound
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbound) (Nat.cast_nonneg n)
  obtain ⟨rfl, hj, ha', hw'⟩ := fourth_trim_ranks he hd (Finset.card_pos.mpr ⟨0, hc⟩)
    (Finset.card_le_card hsub) hr h₈ ha (by linarith only [ht]) hcap
    (by unfold windowMass; rw [hm]; linarith only [hp])
  apply fourth_trim_eleven hP ha' hw' hE hw (hsub hc) hj
  have hx := leastPositive_actualPeriod hP (by linarith)
  filter_upwards [hS, hx.mem, hf, hC] with n hn hmem hr h
  exact ⟨hn.2, hmem, hr.2.1, (Row0.image_cast_rowResidues hr.2.1 _).trans h.1⟩

end Erdos361.Reciprocal
