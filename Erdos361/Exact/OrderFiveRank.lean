module

public import Erdos361.Exact.OrderFiveStrip
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.Certificates.Ranks.LargeRow10
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.Row10.RankProfile
import Erdos361.Exact.OrderFiveLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality in the rank bounds near the order-five transition -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row10

/-- Without the order-five conductor, the strict minimum bound
leaves slack in the rank estimate for each larger odd order. -/
private theorem order_five_pair_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n in U, 6 ∣ n)
    (hc : 9 / 22 ≤ c) (hc' : c ≤ 17 / 36) (ha : 2 / 25 < a)
    (ha' : a ≤ (2 * c - 1 / 4) / 5) (hmass : (2 * c - 1 / 4) / 5 ≤ P c)
    (hcut : 1 / 2 - a ≤ c) (h5 : ¬ HasConductor U S 5 c) :
    WindowPairCap P a := by
  intro u v hu hv hbudget
  by_contra! hfail
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : 0 < δ := sub_pos.mpr hfail
  have hperiod := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨e, b, C, θ, hodd, -, hb0, hC0, hCcard, hmiss, hθ, hb, htail⟩ := pairSaturation
    U S P a _ a u v δ hP (hn.mono fun _ h => (by decide : 2 ∣ 6).trans h) hperiod
    hu hv hbudget (by dsimp [δ]; ring) hδ
  have he : 0 < e := by omega
  let : NeZero e := ⟨he.ne'⟩
  have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 / 2 - a) := by
    apply labelTail_of_error hP.le_atTop hθ
    filter_upwards [htail] with n hn'
    exact fun z hz h => hn' z (hz ▸ hr) h.le
  by_cases hf : e = 5
  · subst e
    exact h5 ((hasConductor_of_labelTail (hlabels 0 hC0)).mono hcut)
  have he6 : ¬ e ∣ 6 := by
    intro hdiv
    obtain ⟨n, hn', hb'⟩ := (hn.and hb).exists
    exact hb0 (hb'.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hn')))
  have hodd' : e % 2 = 1 := Nat.odd_iff.mp hodd
  have he7 : 7 ≤ e := by
    by_contra! h
    have h' : e = 1 ∨ e = 3 := by omega
    rcases h' with rfl | rfl <;> exact he6 (by decide)
  obtain ⟨m, z, hm, hrank, hcost⟩ := saturated_rank_profile (c := c) hP hn
    (by linarith) (by linarith) (by linarith) (by linarith) hb C hC0 hCcard hmiss hlabels
  have hcap := Certificates.Ranks.row10_rank_bound he7 hodd' hm hc hc' (by linarith) hcost
  have hbad := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg e)
  nlinarith only [hrank, hcap, ha, hbad]

/-- A trim of the top cutoff and a vanishing bottom prefix leave only reversed pairs. -/
private theorem order_five_trim {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c δ : ℝ} (hP : StandingProfile l S P a) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hc' : c ≤ 1 / 2) (hcap : WindowPairCapUpTo P a c) (K : ℕ) (hδ : 0 ≤ δ)
    (hbottom : c - δ - (K : ℝ) * a ≤ a)
    (hbudget : 4 * (c - δ) - 1 ≤ (2 * (K : ℝ) - 1) * a) :
    P c ≤ (K : ℝ) * a / 4 + δ := by
  have htop : c - δ ≤ c := by linarith
  have hpair := reverseWindowsUpTo hP.toIsProfile ha hc hcap (c - δ) K htop
    (by linarith) hbudget
  rw [← windowTelescoping hP (c - δ) K hbottom] at hpair
  linarith [Shared.profile_sub_le hP.toIsProfile htop]

/-- Below the transition, six, five or four reverse windows give a
strict bound for minimum scales below the ramp. -/
private theorem order_five_strict {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile l S P a) (hc : 9 / 22 ≤ c)
    (hc' : c < 17 / 36) (ha : 2 / 25 ≤ a) (ha' : a < (2 * c - 1 / 4) / 5)
    (hcap : WindowPairCapUpTo P a c) : P c < (2 * c - 1 / 4) / 5 := by
  let R := (2 * c - 1 / 4) / 5
  let G := c - 1 / 4 - R
  have hK (K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hb : c - δ - (K : ℝ) * a ≤ a)
      (hB : 4 * (c - δ) - 1 ≤ (2 * (K : ℝ) - 1) * a) (hR : (K : ℝ) * a / 4 + δ < R) :
      P c < R :=
    (order_five_trim hP (by linarith) (by linarith) (by linarith) hcap K hδ hb hB).trans_lt hR
  by_cases h6 : a ≤ G
  · apply hK 6 (max 0 (c - 1 / 4 - 11 * a / 4)) (le_max_left _ _)
    all_goals dsimp [G, R] at *; simp only [max_def]; split_ifs <;> norm_num at * <;> linarith
  by_cases h5 : a < 4 * R / 5
  · apply hK 5 (max 0 (c - 1 / 4 - 9 * a / 4)) (le_max_left _ _)
    all_goals dsimp [G, R] at *; simp only [max_def]; split_ifs <;> norm_num at * <;> linarith
  · apply hK 4 (max 0 (c - 1 / 4 - 7 * a / 4)) (le_max_left _ _)
    all_goals dsimp [G, R] at *; simp only [max_def]; split_ifs <;> norm_num at * <;> linarith

/-- At minimum scale one ninth, the five windows through 17/36 and
the three through 15/36 pair across the two cutoffs. Their total is
at most 8/36, while reflection forces at least 9/36. -/
private theorem order_five_ninth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : StandingProfile U S P (1 / 9))
    (hm : 5 / 36 ≤ P (17 / 36)) (hc : WindowPairCap P (1 / 9)) : False := by
  have ht := T3.profile_sub_le_of_reflect (j := 1) (β := 17 / 36) hP
    (by norm_num : (0 : ℝ) < 15 / 36) (by norm_num) (by norm_num)
  have h₁ := windowTelescoping hP (17 / 36) 5 (by norm_num)
  have h₂ := windowTelescoping hP (15 / 36) 3 (by norm_num)
  have hp := hc (17 / 36) (1 / 36) (by norm_num) (by norm_num) (by norm_num)
  have hq := hc (13 / 36) (7 / 36) (by norm_num) (by norm_num) (by norm_num)
  have hr := hc (9 / 36) (11 / 36) (by norm_num) (by norm_num) (by norm_num)
  have hs := hc (5 / 36) (15 / 36) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at *
  linarith

private theorem order_five_join_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha : 2 / 25 < a) (ha' : a ≤ 1 / 9) (hm : 5 / 36 ≤ P (17 / 36))
    (hc : WindowPairCap P a) : False := by
  rcases ha'.eq_or_lt with rfl | h
  · exact order_five_ninth hP hm hc
  have hcap : WindowPairCapUpTo P a (17 / 36) := fun u v hu _ hv _ => hc u v hu hv
  have hb (K : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hl : 17 / 36 - δ - (K : ℝ) * a ≤ a)
      (hu : 4 * (17 / 36 - δ) - 1 ≤ (2 * (K : ℝ) - 1) * a)
      (hr : (K : ℝ) * a / 4 + δ < 5 / 36) : False :=
    hr.not_ge (hm.trans (order_five_trim hP (by linarith) (by norm_num) (by norm_num)
      hcap K hδ hl hu))
  by_cases h6 : a ≤ 1 / 12
  · apply hb 6 (max 0 (2 / 9 - 11 * a / 4)) (le_max_left _ _)
    all_goals simp only [max_def]; split_ifs <;> norm_num at * <;> linarith
  · apply hb 5 (max 0 (2 / 9 - 9 * a / 4)) (le_max_left _ _)
    all_goals simp only [max_def]; split_ifs <;> norm_num at * <;> linarith

/-- At the endpoint the two scale ranges meet at two twenty-fifths. -/
theorem order_five_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (ha : a ≤ 1 / 9) (hm : 5 / 36 ≤ P (17 / 36)) :
    HasConductor U S 5 (17 / 36) := by
  rcases le_or_gt a (2 / 25) with h | h
  · exact order_five_ordinary hP hS (by norm_num) le_rfl h (by norm_num) (by linarith)
  by_contra h5
  exact order_five_join_cap hP h ha hm (order_five_pair_cap hP (hS.mono fun _ h => h.1)
    (by norm_num) le_rfl h (by linarith) (by linarith) (by linarith) h5)

/-- On the upper open interval, equality with the ramp forces
the order-five conductor at the actual cutoff. -/
theorem order_five_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 7 / 16 < c) (hu : c < 17 / 36) (hm : P c = (2 * c - 1 / 4) / 5) :
    HasConductor U S 5 c := by
  rcases le_or_gt a (2 / 25) with h | h
  · exact order_five_ordinary hP hS (by linarith) hu.le h (by intro; linarith) hm.ge
  have hd := hS.mono fun _ h => h.1
  have ha := (order_five_large hP hd hl hu hm).trans_eq hm
  by_contra h5
  have hc := order_five_pair_cap hP hd (by linarith) hu.le h ha.le hm.ge (by linarith) h5
  exact hm.not_lt (order_five_strict hP (by linarith) hu h.le ha
    (fun u v hu _ hv _ => hc u v hu hv))

end Erdos361.Reciprocal
