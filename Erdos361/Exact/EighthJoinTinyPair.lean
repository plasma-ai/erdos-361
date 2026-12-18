module

public import Erdos361.Exact.EighthJoinTinyPairLarge
public import Erdos361.Certificates.T7Windows.Rows
import Erdos361.Exact.EighthJoinLevThirteen
import all Erdos361.Exact.EighthRampPairSource
import all Erdos361.UpperBound.Rows.Row4.CapAssembly
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import all Erdos361.UpperBound.Rows.Row22.RampCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pair bounds at the order-five switch

A strict violation persists when one endpoint is shortened.
The resulting strict tail height excludes every order from
seventeen on. At orders nine and thirteen the zero-class
exclusions apply directly.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Row4Ranks Certificates.T7Windows

private theorem eighth_join_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v : ℝ} {y L R : ℕ → ℕ} {A B : Finset (ZMod 9)}
    (D : EighthJoinData U S P a) (hf : EighthJoinFree U S) (hy : IsActualPeriod U S y Y)
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 u))
    (hR : Tendsto (fun n => (R n : ℝ) / n) U (𝓝 v)) (hv : v < 1)
    (hbud : 2 * (u + v) ≤ 1 + Y)
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (L n) (R n) 9 A B) : False := by
  have hP := D.hP
  have hRn : ∀ᶠ n in U, R n ≤ n := by
    filter_upwards [hR.eventually (gt_mem_nhds hv), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn₀
    have h := (div_lt_one (Nat.cast_pos.mpr hn₀)).mp hn
    exact_mod_cast h.le
  obtain ⟨-, -, hlo, htail⟩ := orderNine_saturatedPair_bounds hP hy hL hR
    (D.hS.mono fun _ hn => (by decide : 3 ∣ 4620).trans hn.1) hRn hsat hbud
  apply hf.2.1
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hcut
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith [hy.pos]) (Nat.cast_nonneg n)).trans hcut)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The full-budget rate follows by excluding order nine. -/
theorem eighth_join_tiny_half_word (D : EighthJoinData U S P a) (hf : EighthJoinFree U S)
    (y : ℕ → ℕ) (Y : ℝ) (hy : IsActualPeriod U S y Y) (hY : Y < 1) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ 7 * Y / 13 := by
  have hP := D.hP
  have h4620 := D.hS.mono fun _ hn => hn.1
  have hEven : ∀ᶠ n : ℕ in (U : Filter ℕ), Even n := h4620.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ 7 * Y / 13 := by
    by_contra! hgt
    let δ := windowMass P Y u + windowMass P Y v - Y / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [hy.pos]
    have hmass : windowMass P Y u + windowMass P Y v = Y / 2 + δ := by dsimp [δ]; ring
    obtain ⟨e, b, A, B, L, R, θ, -, he, heOdd, heb, hb₀, -, -, -, -, -, hL, hR, -, hsat⟩ :=
      saturatedWindowPair_profile hP hEven hy hu huv hbud hmass hδ
    have hmiss : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hn, hbn, -⟩ := (h4620.and hsat).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn)))
    have he₁₃ : 13 ≤ e := by
      rcases Row4.saturatedOrders heOdd hmiss with rfl | rfl | h
      · exact False.elim (eighth_join_nine D hf hy hL hR (by linarith) hbud
          (hsat.mono fun _ hn => hn.2.1))
      · exact le_rfl
      · omega
    have he' : (13 : ℝ) ≤ e := by exact_mod_cast he₁₃
    have hδ' := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp heb
    have hmul := mul_le_mul_of_nonneg_right he' (show 0 ≤ 2 * δ by positivity)
    dsimp [δ] at hmul
    linarith only [hmul.trans hδ', hgt]
  rcases le_total u v with huv | hvu
  · exact hpair hu huv hbud
  · rw [add_comm]
    exact hpair hv hvu (by linarith)

private theorem eighth_join_tiny_at {lo C : NQ} (D : EighthJoinData U S P a)
    (hf : EighthJoinFree U S) (hm : (lo, C) ∈ rankClasses) (ha : lo.val ≤ a)
    {y : ℕ → ℕ} {Y u v : ℝ} (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 2 * (u + v) ≤ 1 + Y) (hc : u + v ≤ C.val + 3 * Y / 2) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! hgt
  have hstrict : ∃ w x : ℝ, 0 ≤ w ∧ w ≤ x ∧ 2 * (w + x) ≤ 1 + Y ∧
      w + x - 3 * Y / 2 < C.val ∧ Y / 2 < windowMass P Y w + windowMass P Y x := by
    rcases le_total u v with h | h
    · exact lower_pair D.hP hy.pos hu h hb (by linarith) hgt
    · exact lower_pair D.hP hy.pos hv h (by linarith) (by linarith) (by rwa [add_comm])
  obtain ⟨w, x, hw, hwx, hbudget, ht, hg⟩ := hstrict
  have heven : ∀ᶠ n : ℕ in U, Even n := D.hS.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hn.1)
  obtain ⟨e, b, A, B, L, R, θ, -, -, he, -, hb₀, hA, hAB, hmiss, -, hcard, hL, hR, hθ, hsat⟩ :=
    saturatedWindowPair_profile D.hP heven hy hw hwx hbudget
      (δ := windowMass P Y w + windowMass P Y x - Y / 2) (by ring) (by linarith)
  have hres := hsat.mono fun _ hn => hn.1
  have hdiv : ¬ e ∣ 4620 := by
    intro hd
    obtain ⟨n, hn, hbn⟩ := (D.hS.and hres).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn.1)))
  have h0C : 0 ∈ A + B := by simpa using Finset.add_mem_add hA (hAB hA)
  rcases Row4.saturatedOrders he hdiv with rfl | rfl | he₁₇
  · exact eighth_join_nine D hf hy hL hR (Row22.longCutoff_lt_one D.hP hy hw hbudget hg)
      hbudget (hsat.mono fun _ hn => hn.2.1)
  · apply eighth_join_tiny_thirteen D hf hres hb₀ h0C hcard hmiss hθ
    have hle := ht.le.trans (eighth_join_rank_class hm).2.2
    filter_upwards [hsat] with n hn z hz hz'
    exact hn.2.2 z hz ((add_le_add (mul_le_mul_of_nonneg_right hle
      (Nat.cast_nonneg n)) le_rfl).trans hz')
  · exact eighth_join_rank_false D hm ha he₁₇ hdiv he hres h0C hcard hθ ht
      (hsat.mono fun _ hn => hn.2.2)

/-- The eight truncated pair caps for the checked windows. -/
theorem eighth_join_tiny_pair (D : EighthJoinData U S P a) (hf : EighthJoinFree U S)
    (y : ℕ → ℕ) (Y : ℝ) (hy : IsActualPeriod U S y Y) (j : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 2 * (u + v) ≤ 1 + Y) (hj : j < 8)
    (hla : capScale j ≤ a) (hceil : u + v ≤ capCeiling j + 3 * Y / 2) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 :=
  eighth_join_tiny_at D hf (capCell_mem_rankClasses hj) hla hy hu hv hb hceil

/-- The adjacent-period argument uses the ninth class, at scale zero. -/
theorem eighth_join_tiny_adjacent (D : EighthJoinData U S P a) (hf : EighthJoinFree U S)
    (y : ℕ → ℕ) (Y : ℝ) (hy : IsActualPeriod U S y Y) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 2 * (u + v) ≤ 1 + Y)
    (hceil : u + v ≤ 21 / 50 + 3 * Y / 2) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  refine eighth_join_tiny_at D hf tiny_mem_rankClasses ?_ hy hu hv hb ?_
  · simpa [NQ.val, NQ.den] using D.ha
  · simpa [NQ.val, NQ.den] using hceil

end Erdos361.Reciprocal
