module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.Rows.T7.Caps
import Erdos361.Exact.EighthRampEightNine
import all Erdos361.UpperBound.Rows.Row22.RampCap
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict tail heights for a pair exceeding the ramp bound

Lower the larger endpoint of a violating pair a little before
projecting. This keeps the excess and makes the tail budget strict.
Order nine contradicts its conductor ceiling immediately.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- **Order nine on the ramp.** A saturated order-nine pair forces a zero-label tail at
height at most one third, contradicting the ramp ceiling of 7/20. -/
theorem eighth_ramp_nine_false {Y u v : ℝ} {y T V : ℕ → ℕ} {A B : Finset (ZMod 9)}
    (D : EighthRampData U S P a s)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hgt : Y / 2 < windowMass P Y u + windowMass P Y v)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 u))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 v))
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (T n) (V n) 9 A B) : False := by
  have hv := Row22.longCutoff_lt_one D.hP hy hu hbudget hgt
  have hVn : ∀ᶠ n in U, V n ≤ n := by
    filter_upwards [hV.eventually (gt_mem_nhds hv), D.hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hle : (V n : ℝ) ≤ (n : ℝ) := by
      simpa only [one_mul] using ((div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le
    exact_mod_cast hle
  obtain ⟨-, -, hd, htail⟩ := orderNine_saturatedPair_bounds D.hP hy hT hV
    (D.hD.mono fun n hn => (by decide : 3 ∣ 420).trans hn) hVn hsat hbudget
  apply eighth_ramp_eight_nine D (Or.inr rfl)
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hbound
  have hd' : 2 * u - Y ≤ 7 / 20 := by linarith [hy.pos]
  exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add hd' le_rfl) (Nat.cast_nonneg n)).trans hbound)

private theorem lower_pair (hP : StandingProfile U S P a) {Y u v C : ℝ}
    (hY : 0 < Y) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (htail : u + v - 3 * Y / 2 ≤ C) (hgt : Y / 2 < windowMass P Y u + windowMass P Y v) :
    ∃ w x : ℝ, 0 ≤ w ∧ w ≤ x ∧ 2 * (w + x) ≤ 1 + Y ∧ w + x - 3 * Y / 2 < C ∧
      Y / 2 < windowMass P Y w + windowMass P Y x := by
  have hv : 0 < v := by
    by_contra! h
    unfold windowMass at hgt
    rw [profile_of_nonpos hP.toIsProfile (huv.trans h),
      profile_of_nonpos hP.toIsProfile h] at hgt
    linarith [profile_nonneg hP.toIsProfile (u - Y), profile_nonneg hP.toIsProfile (v - Y)]
  obtain ⟨d, hd, hsmall⟩ := exists_between
    (lt_min hv (sub_pos.mpr hgt))
  obtain ⟨hdv, hdgt⟩ := lt_min_iff.mp hsmall
  have hx : v - d ≤ v := sub_le_self _ hd.le
  have hgt' : Y / 2 < windowMass P Y u + windowMass P Y (v - d) := by
    unfold windowMass at hdgt ⊢
    linarith only [hdgt, profile_sub_le hP.toIsProfile hx,
      profile_monotone hP.toIsProfile (sub_le_sub hx (le_refl Y))]
  rcases le_total u (v - d) with h | h
  · exact ⟨u, v - d, hu, h, by linarith, by linarith, hgt'⟩
  · exact ⟨v - d, u, by linarith, h, by linarith, by linarith, by rwa [add_comm]⟩

/-- A violating pair supplies an odd-order half-sized support with
a common tail height strictly below the cell ceiling. -/
theorem eighth_ramp_pair_source (D : EighthRampData U S P a s)
    {C lo : ℝ} {y : ℕ → ℕ} {Y u v : ℝ}
    (hcell : (C, lo) ∈ T7.rampCells ∨ C = 5 / 12 ∧ lo = 0)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (htail : u + v - 3 * Y / 2 ≤ C)
    (hgt : Y / 2 < windowMass P Y u + windowMass P Y v) :
    ∃ (e : ℕ) (b : ZMod e) (T : Finset (ZMod e)) (H : ℝ) (θ : ℕ → ℝ),
      Odd e ∧ ((e = 11 ∨ e = 13) ∨ 17 ≤ e) ∧ b ≠ 0 ∧ (0 : ZMod e) ∈ T ∧
      2 * T.card + 1 = e ∧ b ∉ T + T ∧ s ≤ H ∧ H < C ∧
      Tendsto (fun n => θ n / n) U (𝓝 0) ∧ (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ T → H * n + θ n ≤ z → z ∈ S n := by
  classical
  have hstrict : ∃ w x : ℝ, 0 ≤ w ∧ w ≤ x ∧ 2 * (w + x) ≤ 1 + Y ∧
      w + x - 3 * Y / 2 < C ∧ Y / 2 < windowMass P Y w + windowMass P Y x := by
    rcases le_total u v with h | h
    · exact lower_pair D.hP hy.pos hu h hbudget htail hgt
    · exact lower_pair D.hP hy.pos hv h (by linarith) (by linarith) (by rwa [add_comm])
  obtain ⟨w, x, hw, hwx, hb, ht, hg⟩ := hstrict
  have heven : ∀ᶠ n : ℕ in U, Even n := D.hD.mono fun n hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  obtain ⟨e, b, A, B, T, V, θ, -, he₀, heodd, -, hb₀, hzero, hsub, hbC, -, hcard, hT, hV,
    hθ, hsat⟩ := saturatedWindowPair_profile D.hP heven hy hw hwx hb
      (δ := windowMass P Y w + windowMass P Y x - Y / 2) (by ring) (by linarith)
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hres := hsat.mono fun _ h => h.1
  have he105 : ¬ e ∣ 105 := by
    intro h
    obtain ⟨n, hn, hbn⟩ := (D.hD.and hres).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr
      (h.trans ((by decide : 105 ∣ 420).trans hn))))
  have hzero' : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add hzero (hsub hzero)
  have hcl : 27 / 70 < C := by
    rcases hcell with h | ⟨rfl, rfl⟩
    · simp only [T7.rampCells, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · norm_num
  refine ⟨e, b, A + B, max s (w + x - 3 * Y / 2), θ, heodd, ?_, hb₀, hzero', hcard, hbC,
    le_max_left _ _, max_lt (D.hu.trans_lt hcl) ht, hθ, hres, ?_⟩
  · rcases lt_or_ge e 17 with hlt | hge
    · have hsmall : ∀ d < 17, d % 2 = 1 → ¬ d ∣ 105 → d = 9 ∨ d = 11 ∨ d = 13 := by decide
      rcases hsmall e hlt (Nat.odd_iff.mp heodd) he105 with rfl | hprime
      · exact (eighth_ramp_nine_false D hy hw hb hg hT hV (hsat.mono fun _ hn => hn.2.1)).elim
      · exact Or.inl hprime
    · exact Or.inr hge
  · filter_upwards [hsat] with n hn z hz hz'
    exact hn.2.2 z hz ((add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg n)) le_rfl).trans hz')

end Erdos361.Reciprocal
