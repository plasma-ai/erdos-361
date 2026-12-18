module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows
import Erdos361.Certificates.T3PairRanks.Cover
import Erdos361.UpperBound.Rows.T1.RankProfile
import Erdos361.UpperBound.Rows.T3.PairRows
import Erdos361.UpperBound.Rows.T3.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A half-pair excess at intermediate scales forces a small saturated order -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

/-- At scales of at least 1/16 the saturated classes have tails
from 9/20. The rank bound then excludes every order from eleven. -/
theorem seven_mid_order {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u v : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hm : 1 / 8 ≤ P (11 / 24)) (hl : 1 / 16 ≤ a) (hu : a ≤ 5 / 42)
    (hu₀ : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + a)
    (hgt : a / 2 < windowMass P a u + windowMass P a v) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), (e = 7 ∨ e = 9) ∧
      0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ ∀ c ∈ C, LabelTail U S e c (11 / 24) := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨e, heZ, b, C, θ, _, ho, _, he30, _, hb, hc, hcard, hmiss, hθ, htail, _⟩ :=
    T3.pairExcess_rows (s := 11 / 24) (c₀ := 9 / 20) hP h30 (by norm_num) hx hu₀ huv hbud
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) hgt
  have hlabels (r : ZMod e) (hr : r ∈ C) : LabelTail U S e r (1 - 11 / 20) := by
    have hone : Tendsto (fun n : ℕ => ((9 / 20 : ℝ) * n) / n) U (𝓝 (9 / 20)) :=
      tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
    have hH : Tendsto (fun n : ℕ => ((9 / 20 : ℝ) * n + θ n) / n) U (𝓝 (9 / 20)) := by
      simpa [add_div] using hone.add hθ
    rw [show (1 : ℝ) - 11 / 20 = 9 / 20 by norm_num]
    exact T1.labelTail_of_scaled_threshold hP.le_atTop hH
      (htail.mono fun _ h z hz hcut => h z (hz ▸ hr) hcut)
  by_cases he : 11 ≤ e
  · obtain ⟨m, z, hsize, hcount, hcost⟩ := T1.saturated_rank_profile_of_tail
      (c := 11 / 24) (ℓ := 11 / 20) hP h30 (by linarith) (by linarith) (by norm_num)
      (by norm_num) (by norm_num) hb C hc hcard hmiss hlabels
    have hbound := Certificates.T3PairRanks.pairCap_rank_bound he (Nat.odd_iff.mp ho) he30
      hsize (by norm_num : (2 : ℝ) / 5 ≤ 11 / 24) le_rfl le_rfl hcost
    exfalso
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)]
  have hodd := Nat.odd_iff.mp ho
  have h7 := T3.seven_le_of_not_dvd_30 ho.pos he30 (by omega)
  refine ⟨e, b, C, by omega, hc, hcard, hmiss, hb, ?_⟩
  intro r hr ε hε
  filter_upwards [hlabels r hr ε hε] with n hn
  intro z hz hcut
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcut)

end Erdos361.Reciprocal
