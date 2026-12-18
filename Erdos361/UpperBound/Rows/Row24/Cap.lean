module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row24CapOrders.Cover
import Erdos361.Certificates.Row24CapRanks.Cover
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row24.CapRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The gap-4 pair cap of row 24

`capGap4` proves `CapGap4`, the gap-4 pair cap at the period `x_n`: on multiples of `420`,
under excess `(5s - 1)/11 < P(s)` at `s ∈ [61/140, 4/9]`, every pair of cutoffs within the
budget at one of the three cells `(C, a₀)` of `capCells` has `Z_a(u) + Z_a(v) ≤ a/2`.
`truncatedPairCap_of_saturatedWindowCeilings` reduces excess to a saturated pair of odd order
`e ∤ 420` with label tails from `min(C, 1/2 - a)`. At `e = 9, 11, 13` the certificate
`Row24CapOrders` bounds the label masses (`exists_capBranchRows`); at `e ≥ 17` the rank
certificate `Row24CapRanks` bounds the rank envelopes. `windowPairCap` is the full-budget
corollary at `a ≥ 3/100`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Erdos361.Row24

open Certificates.Row24CapOrders Certificates.Row24CapRanks

/-- The three cells `(C, a₀)` of tail ceiling and least scale of the gap-4 pair cap. -/
noncomputable def capCells : List (ℝ × ℝ) :=
  [(23 / 50, 1 / 400), (7 / 15, 3 / 400), (47 / 100, 9 / 500)]

/-- **The gap-4 pair cap**. On multiples of `420`, under excess at `s ∈ [61/140, 4/9]`, at
least scale `a ≥ a₀` of a cell `(C, a₀)`, a pair of cutoffs with `2(u + v) ≤ 1 + a` and
`u + v - 3a/2 ≤ C` has `Z_a(u) + Z_a(v) ≤ a/2`. -/
def CapGap4 : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s C a₀ : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 61 / 140 ≤ s → s ≤ 4 / 9 →
    (5 * s - 1) / 11 < P s → (C, a₀) ∈ capCells → a₀ ≤ a →
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a → u + v - 3 * a / 2 ≤ C →
      windowMass P a u + windowMass P a v ≤ a / 2

/-- An odd positive order missing a multiple of 420 is nine, eleven, thirteen, or at least
seventeen. -/
private theorem capOrders {e : ℕ} (he : 0 < e) (ho : Odd e) (hdiv : ¬ e ∣ 420) :
    e = 9 ∨ e = 11 ∨ e = 13 ∨ 17 ≤ e := by
  by_cases h : 17 ≤ e
  · exact Or.inr (Or.inr (Or.inr h))
  · have hlt := Nat.lt_of_not_ge h
    interval_cases e
    all_goals norm_num [Nat.odd_iff] at ho
    all_goals norm_num at hdiv
    all_goals norm_num

/-- A tail from a lower height is a tail from a higher one. -/
private theorem labelTail_raise {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {c : ZMod e} {C C' : ℝ} (hCC : C ≤ C') (h : LabelTail U S e c C) : LabelTail U S e c C' := by
  intro ε hε
  exact (h ε hε).mono fun n hn z hz hcut =>
    hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcut)

/-- **The gap-4 pair cap of row 24**. -/
theorem capGap4 : CapGap4 := by
  intro U S P a s C a₀ hP h420 hs₀ hs₁ hB hcell ha₀ u v hu hv hbud htot
  have hcell' : C = 23 / 50 ∧ a₀ = 1 / 400 ∨ C = 7 / 15 ∧ a₀ = 3 / 400 ∨
      C = 47 / 100 ∧ a₀ = 9 / 500 := by
    simpa only [capCells, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] using hcell
  have hnum : 0 < a₀ ∧ 0 ≤ C ∧ C ≤ 47 / 100 ∧ a₀ ≤ (1 - C) / 2 ∧ (1 - C) / 2 ≤ 61 / 140 := by
    rcases hcell' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  obtain ⟨ha₀₀, hC₀, hC₁, hbase, hcut⟩ := hnum
  have ha : 0 < a := ha₀₀.trans_le ha₀
  have has : a < s := by
    by_contra! h
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h
    linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := h420.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have hy := leastPositive_actualPeriod hP ha
  -- The tails of a saturated pair start below `C' = min(C, 1/2 - a)`.
  set C' := min C (1 / 2 - a) with hC'
  have hC'C : C' ≤ C := min_le_left _ _
  have hC'a : C' ≤ 1 / 2 - a := min_le_right _ _
  have hC'0 : 0 ≤ C' := le_min hC₀ (by linarith)
  have key {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (htot : u + v ≤ C' + 3 * a / 2) :
      windowMass P a u + windowMass P a v ≤ a / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings hP hEven hy (by linarith) hB _ hu huv htot
    intro x y e b A B L R _ _ _ he hOdd hb₀ hA₀ hAB hmiss hrank _ _ hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 420 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (h420.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
    rcases capOrders he hOdd hdiv with h9 | h11 | h13 | he₁₇
    -- The small orders: the certificate `Row24CapOrders`.
    all_goals try
      have hsmall : e ∈ ({9, 11, 13} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      obtain ⟨T, Q, μ, hT₀', hTc, hTd, hQd, hQ0, hμ, hrows, hsum⟩ :=
        exists_capBranchRows hP h420 hs₀ hs₁ hB has.le ha₀ hC'0 hC'C (by linarith) hsmall hb₀ hb
          (hsaturated.mono fun _ hn => hn.2.orderDvd) hT₀ hrank hmiss htail
      have hbound := smallOrders_bound e hsmall hs₀ hs₁ hcell' T Q μ hT₀' hTc hTd hQd hQ0 hμ hrows
      rwa [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr he.ne')] at hbound
    -- The orders `e ≥ 17`: the rank certificate `Row24CapRanks`.
    have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n := h420.mono fun _ => (by decide : 105 ∣ 420).trans
    have hmiss105 : ¬ e ∣ 105 := fun hd => hdiv (hd.trans (by decide))
    have htailC : ∀ c ∈ A + B, LabelTail U S e c C := fun c hc => labelTail_raise hC'C (htail c hc)
    by_cases h199 : e ≤ 199
    · obtain ⟨i, rfl, hq, hrep, hpair, hceil⟩ :=
        boundedRanks_bound he₁₇ h199 hOdd hmiss105 hs₀ hs₁ hcell'
      apply profile_le_of_halfSupport_boundedRankCaps hP (by linarith) (by linarith) ha₀
        (by linarith) hC₀ (by linarith) hb h105 (A + B) hT₀ hrank htailC i.arity hq hrep hpair
      intro ν hν
      unfold boundedRankReceiverEnvelope
      apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
      simpa only [mul_comm] using hceil ν hν
    · have he201 : 201 ≤ e := by
        obtain ⟨k, hk⟩ := hOdd
        omega
      exact profile_le_of_halfSupport_largeRankCap hP (by linarith) (by linarith) ha₀ hbase
        (by linarith) hC₀ (by linarith) (by decide) he201 (by decide) hOdd hb h105 (A + B) hT₀
        hrank htailC (largeRanks_bound hs₀ hs₁ hcell')
  have htot' : u + v ≤ C' + 3 * a / 2 := by
    have : u + v - 3 * a / 2 ≤ C' := le_min htot (by linarith)
    linarith
  rcases le_total u v with huv | hvu
  · exact key hu huv htot'
  · rw [add_comm]
    exact key hv hvu (by linarith)

/-- **The full-budget gap-4 pair cap.** At `a ≥ 3/100` the cell `(47/100, 9/500)` covers every
pair of cutoffs with `2(u + v) ≤ 1 + a`. -/
theorem windowPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s)
    (hs₁ : s ≤ 4 / 9) (hB : (5 * s - 1) / 11 < P s) (ha : 3 / 100 ≤ a) : WindowPairCap P a := by
  intro u v hu hv huv
  exact capGap4 U S P a s (47 / 100) (9 / 500) hP h420 hs₀ hs₁ hB (by simp [capCells])
    (by linarith) u v hu hv huv (by linarith)

end Erdos361.Row24
