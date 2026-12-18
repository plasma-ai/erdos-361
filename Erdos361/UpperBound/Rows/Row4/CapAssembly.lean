module

public import Erdos361.UpperBound.Rows.Row4.Windows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row4.HalfWord
import Erdos361.UpperBound.Rows.Row4.Receiver
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The truncated period cap from the rank bounds

At a pair of cutoffs within the budget, excess over half a period either encounters the
order-nine conductor, the order-thirteen receiver, or a rank bound at odd order from seventeen.
The first two cases are excluded by the physical rows. The rank bounds need the eight
tail classes of the checked small-scale windows.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row4

open Shared Certificates Certificates.T7Windows

/-- The rank bound for a saturated half support with tail height `c` and minimum scale `lo`. -/
def RankCapAt (c lo : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (e : ℕ)
    (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → lo ≤ a →
    17 ≤ e → Odd e → b ≠ 0 → 0 ∈ C → 2 * C.card + 1 = e →
    Tendsto (fun n => θ n / n) U (𝓝 0) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → c * n + θ n ≤ z → z ∈ S n) →
    P (23 / 60) ≤ 1 / 12

/-- The rank bounds at the eight tail heights and minimum scales of the window cells. -/
def RankCaps : Prop :=
  ∀ j < 8, RankCapAt (capCeiling j) (capScale j)

/-- Every possible odd order below seventeen is nine or thirteen. -/
private theorem saturatedOrders {e : ℕ} (he : Odd e) (hmiss : ¬ e ∣ 4620) :
    e = 9 ∨ e = 13 ∨ 17 ≤ e := by
  by_cases h : 17 ≤ e
  · exact Or.inr (Or.inr h)
  · have hlt := Nat.lt_of_not_ge h
    interval_cases e <;> norm_num [Nat.odd_iff] at *

/-- The eight window tail ceilings are no larger than the receiver's height. -/
private theorem capCeiling_le {j : ℕ} (hj : j < 8) : capCeiling j ≤ 37 / 80 := by
  interval_cases j <;> norm_num [capCeiling, T7Windows.Kernel.capCell, NQ.val, NQ.den]

/-- The rank bound at one height gives the truncated cap at that height for every actual period. -/
theorem truncatedPair_of_rankCapAt {c lo : ℝ} (hrank : RankCapAt c lo) (hc : c ≤ 37 / 80)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y u v : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (hl : lo ≤ a) (hy : IsActualPeriod U S y Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) (hC : u + v ≤ c + 3 * Y / 2) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hEven : ∀ᶠ n : ℕ in (U : Filter ℕ), Even n := h4620.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y)
      (hC : u + v ≤ c + 3 * Y / 2) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    by_contra! hgt
    have hv : v < 1 := by
      by_contra! h
      have href := pairCountLimit U S P hP.toIsProfile hP.omits 0 1
        le_rfl zero_le_one le_rfl
      have hzero := profile_of_nonpos hP.toIsProfile (z := 0) le_rfl
      simp only [sub_zero, sub_self, hzero] at href
      have hsite := profile_sub_le hP.toIsProfile h
      have hPu := profile_le_self hP.toIsProfile hu
      unfold windowMass at hgt
      linarith [profile_nonneg hP.toIsProfile (u - Y), profile_nonneg hP.toIsProfile (v - Y)]
    let δ := windowMass P Y u + windowMass P Y v - Y / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hmass : windowMass P Y u + windowMass P Y v = Y / 2 + δ := by dsimp [δ]; ring
    obtain ⟨e, b, A, B, L, R, θ, -, -, he, -, hb₀, hA, hAB, hmiss, -, hcard, hL, hR, hθ, hsat⟩ :=
      saturatedWindowPair_profile hP hEven hy hu huv hbud hmass hδ
    have hb := hsat.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hn, hbn⟩ := (h4620.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn)))
    have h0C : 0 ∈ A + B := by simpa using Finset.add_mem_add hA (hAB hA)
    have htail {c : ℝ} (hc : u + v - 3 * Y / 2 ≤ c) :
        ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ A + B → c * n + θ n ≤ z → z ∈ S n := by
      filter_upwards [hsat] with n hn z hz hz'
      exact hn.2.2 z hz (by linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n), hz'])
    rcases saturatedOrders he hdiv with rfl | rfl | he₁₇
    · exact not_nineSaturatedPair hP h420 hH hy hL hR hv hbud (hsat.mono fun _ hn => hn.2.1)
    · exact not_thirteenReceiver hP h420 hH hb hb₀ h0C hcard hmiss hθ
        (htail (by linarith))
    · exact hH.not_ge (hrank U S P a e b (A + B) θ hP h4620 hl he₁₇ he hb₀ h0C hcard hθ hb
        (htail (by linarith)))
  rcases le_total u v with huv | hvu
  · exact hpair hu huv hbud hC
  · rw [add_comm]
    exact hpair hv hvu (by linarith) (by linarith)

/-- The truncated pair cap at every actual period follows from the eight rank bounds. -/
theorem truncatedCap_of_ranks (hranks : RankCaps) : TruncatedCap := by
  intro U S P a hP h4620 hH y Y hy j u v hu hv hbud hj hl hC
  exact truncatedPair_of_rankCapAt (hranks j hj) (capCeiling_le hj) hP h4620 hH hl hy hu hv hbud hC

/-- The 93 window cells close the small scales once the rank bounds hold. -/
theorem small_of_ranks (hranks : RankCaps) :
    ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 285) (1 / 24) :=
  small_of_truncatedCap (truncatedCap_of_ranks hranks)

end Erdos361.Row4
