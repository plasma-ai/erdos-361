module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row13.EarlyCharge
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limiting widths and reflection charges for one label -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- Use the target as the minimum of a label with no member in the prefix. -/
noncomputable def row13_firstLabel (S : AddSubmonoid ℕ) (n E : ℕ) (r : ZMod 7) : ℕ :=
  if h : (labelMembers S E 7 r).Nonempty then (labelMembers S E 7 r).min' h else n

/-- The first representative is no larger than any member of the same label. -/
theorem row13_firstLabel_le {S : AddSubmonoid ℕ} {n E w : ℕ} {r : ZMod 7}
    (hw : w ∈ labelMembers S E 7 r) : row13_firstLabel S n E r ≤ w := by
  have h : (labelMembers S E 7 r).Nonempty := ⟨w, hw⟩
  simpa only [row13_firstLabel, dite_eq_left h] using (labelMembers S E 7 r).min'_le w hw

/-- A minimum strictly below the target is an actual positive representative. -/
theorem row13_firstLabel_mem {S : AddSubmonoid ℕ} {n E : ℕ} {r : ZMod 7}
    (h : row13_firstLabel S n E r < n) : row13_firstLabel S n E r ∈ labelMembers S E 7 r := by
  by_cases hne : (labelMembers S E 7 r).Nonempty
  · simpa only [row13_firstLabel, dite_eq_left hne] using (labelMembers S E 7 r).min'_mem hne
  · simp [row13_firstLabel, hne] at h

/-- The cut separating early summands from the late part of a label. -/
def row13_earlyCut (n E h : ℕ) : ℕ := min E (n / h)

/-- The part of a label above its early cutoff. -/
noncomputable def row13_lateMembers (S : AddSubmonoid ℕ) (n E h : ℕ) (r : ZMod 7) :
    Finset ℕ := by
  classical
  exact (labelMembers S E 7 r).filter (fun w => n / h < w)

/-- The early and late parts partition the members of the label. -/
theorem row13_card_label_split (S : AddSubmonoid ℕ) (n E h : ℕ) (r : ZMod 7) :
    (labelMembers S E 7 r).card =
      (labelMembers S (row13_earlyCut n E h) 7 r).card +
      (row13_lateMembers S n E h r).card := by
  classical
  have hsplit : (labelMembers S E 7 r).filter (fun w => ¬ n / h < w) =
      labelMembers S (row13_earlyCut n E h) 7 r := by
    ext z
    simp only [Finset.mem_filter, Shared.mem_labelMembers, row13_earlyCut, le_min_iff, not_lt]
    tauto
  rw [← hsplit, row13_lateMembers, Nat.add_comm, Finset.card_filter_add_card_filter_not]

/-- A late part starts no lower than its first representative and its hitting cutoff. -/
private theorem row13_lateMembers_count {S : AddSubmonoid ℕ} {n E h : ℕ} {r : ZMod 7} :
    (7 : ℤ) * (row13_lateMembers S n E h r).card ≤
      max 0 ((E : ℤ) - max (row13_firstLabel S n E r : ℤ) (n / h : ℕ) + 7) := by
  classical
  apply Shared.mul_card_le_of_modEq
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hzlo := row13_firstLabel_le (n := n) hz'.1
    have hzE := (Shared.mem_labelMembers.mp hz'.1).1.2
    exact ⟨max_le (by exact_mod_cast hzlo) (by exact_mod_cast hz'.2.le), by exact_mod_cast hzE⟩
  · intro z hz w hw
    exact (ZMod.natCast_eq_natCast_iff z w 7).mp
      ((Shared.mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.trans
        (Shared.mem_labelMembers.mp (Finset.mem_filter.mp hw).1).2.2.symm)

/-- At a fixed label, the reflected early mass charges the zero deficit and the late
mass is at most the width above its hitting cutoff and its limiting minimum. -/
theorem row13_sevenClass_estimate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s ℓ z μ L ρ : ℝ} {r b : ZMod 7} {h k : ℕ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (has : 3 * a ≤ s)
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) (hℓ : 1 - s - a / 2 ≤ ℓ)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b) (hr : h • r = b)
    (hh : 0 < h) (hratio : (h = 2 ∧ k = 2) ∨ 4 * k ≤ 3 * h)
    (hz0 : 0 ≤ z) (hzBudget : ℓ ≤ (k : ℝ) * z)
    (hz : Tendsto (fun n => (row13_firstLabel (S n) n ⌊s * n⌋₊ r : ℝ) / n) U (𝓝 z))
    (hμ : Tendsto (fun n => (7 : ℝ) *
      (labelMembers (S n) (row13_earlyCut n ⌊s * n⌋₊ h) 7 r).card / n) U (𝓝 μ))
    (hL : Tendsto (fun n => (7 : ℝ) *
      (row13_lateMembers (S n) n ⌊s * n⌋₊ h r).card / n) U (𝓝 L))
    (hρ : Tendsto (fun n => (7 : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ 7 0).card / n) U (𝓝 ρ)) :
    (h : ℝ) * μ ≤ s - ρ ∧ L ≤ max 0 (s - max z (1 / h)) := by
  let E (n : ℕ) := ⌊s * n⌋₊
  let m (n : ℕ) := row13_firstLabel (S n) n (E n) r
  let B (n : ℕ) := row13_earlyCut n (E n) h
  have hE (n : ℕ) : (E n : ℝ) ≤ s * n :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have hEscale : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hns := hP.le_atTop (eventually_gt_atTop 0)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0) := tendsto_const_nhds
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) U (𝓝 1) := tendsto_const_nhds
  have hθ (v : ℝ) : Tendsto (fun n : ℕ => v / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hcut : Tendsto (fun n => ((n / h : ℕ) : ℝ) / n) U (𝓝 (1 / h)) := by
    have hcast (n : ℕ) : ⌊1 / (h : ℝ) * n⌋₊ = n / h := by
      rw [show 1 / (h : ℝ) * n = (n : ℝ) / h by ring, Nat.floor_div_eq_div]
    have H := Shared.tendsto_div_of_abs_sub_le (l := (U : Filter ℕ)) hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ 1 / (h : ℝ) by positivity)))
    simpa only [hcast] using H
  have hmax : Tendsto (fun n => ((max (m n) (n / h) : ℕ) : ℝ) / n) U (𝓝 (max z (1 / h))) := by
    refine (hz.max hcut).congr' ?_
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    change max ((m n : ℝ) / n) (((n / h : ℕ) : ℝ) / n) =
      ((max (m n) (n / h) : ℕ) : ℝ) / n
    rw [Nat.cast_max, max_div_div_right hn'.le]
  have hLbound : L ≤ max 0 (s - max z (1 / h)) := by
    have H := hzero.max ((hEscale.sub hmax).add (hθ 7))
    rw [add_zero] at H
    refine le_of_tendsto_of_tendsto hL H ?_
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have Hn : (7 : ℝ) * (row13_lateMembers (S n) n (E n) h r).card ≤
        max 0 ((E n : ℝ) - (max (m n) (n / h) : ℕ) + 7) := by
      have Hn := row13_lateMembers_count (S := S n) (n := n) (E := E n) (h := h) (r := r)
      exact_mod_cast Hn
    calc
      (7 : ℝ) * (row13_lateMembers (S n) n (E n) h r).card / n ≤
          max 0 ((E n : ℝ) - (max (m n) (n / h) : ℕ) + 7) / n :=
        div_le_div_of_nonneg_right Hn hn'.le
      _ = _ := by rw [← max_div_div_right hn'.le, zero_div, add_div, sub_div]
  have hBounds (l : ℕ → ℕ) (t : ℝ)
      (hl : Tendsto (fun n => (l n : ℝ) / n) U (𝓝 t))
      (hlmin : ∀ n, l n ≤ leastPositive (S n)) (hlbudget : ∀ᶠ n in U, h * B n + l n ≤ n) :
      (h : ℝ) * μ + ρ ≤ max 0 (max s (max 0 (1 - (h : ℝ) * z)) - t) := by
    have Hsub : Tendsto (fun n => ((n - h * m n : ℕ) : ℝ) / n) U
        (𝓝 (max 0 (1 - (h : ℝ) * z))) := by
      refine (hzero.max (hone.sub (hz.const_mul (h : ℝ)))).congr' ?_
      filter_upwards [hns] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Shared.natCast_sub_eq_max, Nat.cast_mul, ← max_div_div_right hn'.le, zero_div, sub_div,
        div_self hn'.ne', mul_div_assoc]
      exact max_comm _ _
    have Hmax : Tendsto (fun n => ((max (E n) (n - h * m n) : ℕ) : ℝ) / n) U
        (𝓝 (max s (max 0 (1 - (h : ℝ) * z)))) := by
      refine (hEscale.max Hsub).congr' ?_
      filter_upwards [hns] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Nat.cast_max, max_div_div_right hn'.le]
    have Hright := (hzero.max ((Hmax.sub hl).add (hθ 7))).add (hθ (7 * h))
    rw [add_zero, add_zero] at Hright
    refine le_of_tendsto_of_tendsto ((hμ.const_mul (h : ℝ)).add hρ) Hright ?_
    filter_upwards [hb, hP.omits, hns, hlbudget] with n hbn hnS hn hbl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm (w : ℕ) (hw : w ∈ labelMembers (S n) (B n) 7 r) : m n ≤ w := by
      apply row13_firstLabel_le
      obtain ⟨⟨hw0, hwB⟩, hwS, hwr⟩ := Shared.mem_labelMembers.mp hw
      exact Shared.mem_labelMembers.mpr ⟨⟨hw0, hwB.trans (min_le_left _ _)⟩, hwS, hwr⟩
    have hlower (w : ℕ) (hw : w ∈ labelMembers (S n) (E n) 7 0) : l n ≤ w :=
      (hlmin n).trans (Nat.sInf_le (show w ∈ {v | 0 < v ∧ v ∈ S n} from
        ⟨(Shared.mem_labelMembers.mp hw).1.1, (Shared.mem_labelMembers.mp hw).2.1⟩))
    have hcount := row13_early_reflection hnS hh (hr.trans hbn.symm) hbl hm hlower
    have hcount' : (7 : ℝ) * ((labelMembers (S n) (E n) 7 0).card +
        (h : ℝ) * (labelMembers (S n) (B n) 7 r).card) ≤
        max 0 ((max (E n) (n - h * m n) : ℕ) - (l n : ℝ) + 7) + 7 * h := by
      exact_mod_cast hcount
    have H := div_le_div_of_nonneg_right hcount' hn'.le
    rw [add_div, ← max_div_div_right hn'.le, zero_div, add_div, sub_div] at H
    convert H using 1
    dsimp only [E, B, m]
    ring
  refine ⟨?_, hLbound⟩
  rcases hratio with ⟨rfl, rfl⟩ | hratio
  · have hB : ∀ᶠ n in U, 2 * B n + leastPositive (S n) ≤ n := by
      have hgap : a < 1 - 2 * s := by linarith
      filter_upwards [hns, hP.scale.eventually (gt_mem_nhds hgap)] with n hn hx
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_lt_iff₀ hn'] at hx
      have hB' : (B n : ℝ) ≤ E n := by exact_mod_cast (min_le_left (E n) (n / 2))
      have hE' := hE n
      exact_mod_cast (show 2 * (B n : ℝ) + leastPositive (S n) ≤ n by nlinarith)
    have H := hBounds (fun n => leastPositive (S n)) a hP.scale (fun _ => le_rfl) hB
    norm_num only [Nat.cast_ofNat] at hzBudget H ⊢
    have hm : max s (max 0 (1 - (2 : ℝ) * z)) ≤ s + a :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith [H.trans (max_le (by linarith) (by linarith) : max 0 (max s (max 0 (1 - 2 * z)) - a) ≤ s)]
  · have hB : ∀ᶠ n in U, h * B n + 0 ≤ n := Eventually.of_forall (fun n => by
      rw [Nat.add_zero, Nat.mul_comm]
      exact (Nat.mul_le_mul_right h (min_le_right (E n) (n / h))).trans (Nat.div_mul_le_self ..))
    have hzero' : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) := by
      simpa only [Nat.cast_zero, zero_div] using hzero
    have H := hBounds (fun _ => 0) 0 hzero' (fun _ => Nat.zero_le _) hB
    have hr' : (4 : ℝ) * k ≤ 3 * h := by exact_mod_cast hratio
    have hmax' : 1 - (h : ℝ) * z ≤ s := by
      nlinarith [mul_le_mul_of_nonneg_right hr' hz0, hzBudget]
    have hmax₁ : max s (max 0 (1 - (h : ℝ) * z)) ≤ s :=
      max_le le_rfl (max_le (show 0 ≤ s by linarith) hmax')
    linarith [H.trans (max_le (by linarith) (by linarith) : max 0 (max s (max 0 (1 - h * z)) - 0) ≤ s)]

end Erdos361
