module

public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.Certificates.Ranks.LargeRow10
import Erdos361.UpperBound.Rows.Row10.RankFive
import Erdos361.UpperBound.Rows.Row10.RankProfile
import Erdos361.UpperBound.Rows.Row10.RankWindows
import Mathlib.Tactic.Linarith

/-! # The U6 upper-cutoff rank range -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- A profile above the U6 ramp forces the half-period cap on every doubled pair
within its omission budget. -/
theorem Row10.rank_pair_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (hn : ∀ᶠ n in U, 6 ∣ n)
    (hc : 9 / 22 ≤ c) (hc' : c ≤ 17 / 36) (ha : 2 / 25 ≤ a)
    (ha' : a ≤ (2 * c - 1 / 4) / 5) (hexcess : (2 * c - 1 / 4) / 5 < P c) :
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
    exact hexcess.not_ge (Row10.profile_le_of_rank_five hP hc hc' ha ha' hb0 hb (hlabels 0 hC0))
  have he6 : ¬ e ∣ 6 := by
    intro hdiv
    obtain ⟨n, hn', hb'⟩ := (hn.and hb).exists
    exact hb0 (hb'.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hn')))
  have hodd' : e % 2 = 1 := Nat.odd_iff.mp hodd
  have he7 : 7 ≤ e := by
    by_contra! h
    have h' : e = 1 ∨ e = 3 := by omega
    rcases h' with rfl | rfl <;> exact he6 (by decide)
  obtain ⟨m, z, hm, hmass, hcost⟩ := Row10.saturated_rank_profile (c := c) hP hn (by linarith) (by linarith)
    (by linarith) (by linarith) hb C hC0 hCcard hmiss hlabels
  have hcap := Certificates.Ranks.row10_rank_bound he7 hodd' hm hc hc' (by linarith) hcost
  have hbad := mul_lt_mul_of_pos_left hexcess (Nat.cast_pos.mpr he)
  nlinarith only [hmass, hcap, ha, hbad]

/-- On the full upper cutoff strip, the U6 ramp bounds all minimum scales between
`2/25` and the ramp itself. -/
theorem row10_rank_scaled {c : ℝ} (hc : 9 / 22 ≤ c) (hc' : c ≤ 17 / 36) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) (2 / 25) ((2 * c - 1 / 4) / 5) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hfail
  have hcap := Row10.rank_pair_cap hP (hS.mono fun _ h => h.1) hc hc' ha ha' (by linarith)
  have hbound := Row10.profile_le_of_rank_pairCap hP hc hc' ha ha'
    (fun u v hu _ hv _ hbud => hcap u v hu hv hbud)
  linarith

end Erdos361
