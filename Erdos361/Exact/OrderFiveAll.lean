module

public import Erdos361.Exact.OrderFiveTable
public import Erdos361.Exact.OrderFiveCorrection
public import Erdos361.Exact.OrderFiveModel
import Erdos361.Exact.OuterPairs
import Erdos361.Exact.OrderFiveMiddle
import Erdos361.Exact.OrderFiveNine
import Erdos361.Exact.OrderFiveRank
import Erdos361.Exact.OrderFiveShortConductor
import Erdos361.Exact.OrderFiveShortData
import Erdos361.Exact.OrderFiveShortMass
import Erdos361.Exact.OrderFiveShortSlope
import Erdos361.Exact.OrderFiveShortTen
import Erdos361.Exact.SquareRootCases
import Erdos361.RealParameters
import Erdos361.UpperBound.Rows.Row10.ConductorRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Both exact counts outside the multiples of thirty

Below 9/22 the short prefix gives a conductor. Equality
in the residue bound forces order five or ten, and the word inequalities
exclude ten. The ordinary strips and the rank argument handle the rest
of the increasing part of the table.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row10

/-- On the open short-prefix interval the only possible conductor
at equality has order five. -/
theorem order_five_short {c : ℝ} (hl : 3 / 8 < c) (hu : c < 9 / 22) : OrderFivePositive c := by
  intro U S P a hP hS ha he
  have h6 := hS.mono fun _ h => h.1
  have hm := order_five_short_mass hP hS hl hu.le he
  obtain ⟨d, hd4, hd12, hd6, hnd, _, h10, hCc, hC2c, hC⟩ :=
    order_five_short_conductor hP h6 hl hu ha hm
  let _ : NeZero d := ⟨by omega⟩
  have hd : 0 < d := by omega
  obtain ⟨r, _, hr⟩ := Shared.boundedEventuallyConst U (· % d) (d - 1)
    (Eventually.of_forall fun n => by have := Nat.mod_lt n hd; omega)
  have htarget : ∀ᶠ n : ℕ in U, (n : ZMod d) = r := hr.mono fun n hn => by
    rw [← hn, ZMod.natCast_mod]
  obtain ⟨n, hn6, hn, hnr⟩ := (h6.and (hnd.and hr)).exists
  have hr0 : 0 < r := by
    by_contra! h
    exact hn (Nat.dvd_of_mod_eq_zero (by omega))
  have hrd : r < d := hnr ▸ Nat.mod_lt n hd
  have hr6 : d.gcd 6 ∣ r := hnr ▸ (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 6)).mpr
    ((Nat.gcd_dvd_right d 6).trans hn6)
  have hC0 : 0 ≤ shortCeiling c d := by
    have hd' : (d : ℝ) < 12 := by exact_mod_cast hd12
    unfold shortCeiling shortCutoff
    rw [min_eq_right (by linarith)]
    split_ifs <;> linarith
  obtain ⟨u, z, hdata, hz⟩ := order_five_short_data hP htarget hC0 (by linarith) hC2c hC
  rw [he] at hdata
  rcases order_five_short_orders hdata hz hd4 hd12 hd6 hr0 hrd hr6 hl hu h10 with rfl | rfl
  · exact hC.mono hCc
  · exact (order_five_short_ten hP h6 (h10 le_rfl) hu ha he hC).elim

/-- The full positive-minimum alternative, including both joins. -/
theorem order_five_positive {c : ℝ} (hl : 3 / 8 < c) (hu : c < 17 / 36) :
    OrderFivePositive c := by
  rcases lt_trichotomy c (9 / 22) with hc | rfl | hc
  · exact order_five_short hl hc
  · exact order_five_nine
  rcases le_or_gt c (7 / 16) with hh | hh
  · exact order_five_middle hc hh
  intro U S P a hP hS _ he
  exact order_five_high hP hS hh hu he

/-- Stability for competitive prefixes throughout the increasing interval,
also when the cutoff moves. -/
theorem order_five_holes {M : ℕ → ℕ} {c : ℝ} (hl : 1 / 3 < c) (hu : c < 17 / 36)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) (K : ℕ) :
    ∀ᶠ n in atTop, 6 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      rampFiveCount (M n) n ≤ A.card →
      K * ((rampModelFive (M n) n \ A).card + 10) ≤ M n :=
  ramp_more_model hl hu (fun h => order_five_positive h hu) hM K

/-- The same comparison allows arbitrary integer endpoints whose
ratios converge to a point of the increasing interval. -/
theorem order_five_moving {M : ℕ → ℕ} {s : ℝ} (hl : 1 / 3 < s) (hu : s < 17 / 36)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 6 ∣ n → ¬ 5 ∣ n →
      intervalMaximumSize (M n) n = rampFiveMoreCount (M n) n + 1 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveMoreCount (M n) n :=
  ramp_five_more_of_positive hl hu (fun h => order_five_positive h hu) hM

/-- In either column the symmetric difference of the maximizing prefix
and the two progressions is sublinear in the prefix length. -/
theorem order_five_maximizers {M : ℕ → ℕ} {s : ℝ} (hl : 1 / 3 < s) (hu : s < 17 / 36)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 6 ∣ n → ¬ 5 ∣ n →
      let D := rampModelFive (M n) n
      let close := fun C : Finset ℕ => K * ((D \ C).card + (C \ D).card) ≤ M n
      (∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
        A.card = intervalMaximumSize (M n) n → close A) ∧
      (∀ A ⊆ Finset.Icc 1 (n - M n - 1), Avoids A n →
        A.card = intervalMaximumSize (n - M n - 1) n → close (A ∩ Finset.Icc 1 (M n))) := by
  filter_upwards [order_five_holes hl hu hM (2 * K), order_five_moving hl hu hM,
    ramp_more_margin hl hu hM] with n hh he hsize
  intro h6 h5
  let D := rampModelFive (M n) n
  have hd : D.card = rampFiveCount (M n) n := ramp_five_model_card h5
  obtain ⟨h₁, h₂⟩ := he h6 h5
  have hcount : rampFiveCount (M n) n ≤ rampFiveMoreCount (M n) n ∧
      rampFiveMoreCount (M n) n ≤ rampFiveCount (M n) n + 1 := by
    unfold rampFiveMoreCount
    split <;> omega
  have hclose (C : Finset ℕ) (hC : C ⊆ Finset.Icc 1 (M n)) (ha : Avoids C n)
      (hs : rampFiveCount (M n) n ≤ C.card) : K * ((D \ C).card + (C \ D).card) ≤ M n := by
    have ht := (le_intervalMaximumSize hC ha).trans_eq h₁
    have hb : (C \ D).card + D.card = (D \ C).card + C.card := by
      rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
    apply le_trans _ (hh h6 C hC ha hs)
    rw [mul_comm 2 K, mul_assoc]
    exact Nat.mul_le_mul_left K (show (D \ C).card + (C \ D).card ≤
      2 * ((D \ C).card + 10) by omega)
  constructor
  · intro A hA ha hs
    exact hclose A hA ha (by omega)
  · intro A hA ha hs
    have := outer_pairs (N := M n) (by omega) hA ha
    exact hclose _ Finset.inter_subset_right
      (fun B hb => ha B (Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hb).trans Finset.inter_subset_left))) (by omega)

/-- Both columns for every real cutoff outside the multiples of thirty. -/
theorem order_five_all {s : ℝ} (hl : 0 < s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  obtain ⟨b, hb, _, ht⟩ := order_five_exact
  rcases le_or_gt s b with hs | hs
  · exact ht s hl hu (Or.inl hs)
  rcases le_or_gt s (7 / 16) with h | h
  · exact order_five_of_positive (hb.trans hs) h (order_five_positive (hb.trans hs) (by linarith))
  · exact order_five_upper h hu

/-- Matching estimates in both columns on the same target classes. -/
theorem square_root_order_five {s : ℝ} (hl : 0 < s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun n => ¬ 30 ∣ n) ∧ SquareRootBound (1 - s) (fun n => ¬ 30 ∣ n) :=
  square_root_of_order_five hl hu (order_five_all hl hu)

/-- Select the column for the original cutoff, with the pairing count
when the interval contains the target. -/
noncomputable def directOffThirty (c : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ c then ⌊c * n⌋₊ - (n + 1) / 2
  else if c ≤ 1 / 2 then (orderFiveCounts c n).1
  else (orderFiveCounts (1 - c) n).2

/-- For every fixed positive real cutoff this arithmetic formula gives
the exact answer on all sufficiently large targets outside 30 ℕ. -/
theorem direct_off_thirty {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n → maximumSizeReal c n = directOffThirty c n := by
  rcases le_or_gt 1 c with h | h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    intro _
    rw [directOffThirty, ite_eq_left h, maximumSizeReal_eq_of_one_le_proved h hn]
  rcases le_or_gt c (1 / 2) with hs | hs
  · filter_upwards [order_five_all hc hs] with n he
    intro hd
    rw [directOffThirty, ite_eq_right h.not_ge, ite_eq_left hs, ← he hd]
  · filter_upwards [order_five_all (sub_pos.mpr h) (by linarith)] with n he
    intro hd
    rw [directOffThirty, ite_eq_right h.not_ge, ite_eq_right hs.not_ge, ← he hd, sub_sub_cancel]

theorem square_root_off_thirty {c : ℝ} (hc : 0 < c) :
    SquareRootBound c (fun n => ¬ 30 ∣ n) := by
  rcases le_or_gt 1 c with h | h
  · obtain ⟨C, hC⟩ := square_root_large h
    exact ⟨C, hC.mono fun _ he _ => he trivial⟩
  rcases le_or_gt c (1 / 2) with hs | hs
  · exact (square_root_order_five hc hs).1
  · simpa using (square_root_order_five (sub_pos.mpr h) (by linarith)).2

/-- Only the progression of multiples of thirty needs a separate estimate. -/
theorem square_root_of_thirty {c : ℝ} (hc : 0 < c) (h : SquareRootBound c (fun n => 30 ∣ n)) :
    SquareRootBound c (fun _ => True) := by
  obtain ⟨C, hC⟩ := square_root_off_thirty hc
  obtain ⟨D, hD⟩ := h
  refine ⟨max C D, ?_⟩
  filter_upwards [hC, hD] with n h₁ h₂
  intro _
  by_cases hd : 30 ∣ n
  · exact (h₂ hd).trans (le_max_right _ _)
  · exact (h₁ hd).trans (le_max_left _ _)

end Erdos361.Reciprocal
