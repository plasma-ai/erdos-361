module

public import Erdos361.UpperBound.Rows.Row22.RampRankCap
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row22.Ceilings
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Saturated pairs at actual periods on the row 22 ramp -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row22

open Shared

/-- The common receiver at orders eleven and thirteen, with the tail height weakened to 15/32. -/
def RampPrimeCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ)
    (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ),
    StandingProfile U S P a → 91 / 240 ≤ s → s ≤ 27 / 70 →
    0 ≤ a → (4 * s - 3 / 5) / 11 < P s → (e = 11 ∨ e = 13) →
    b ≠ 0 → (0 : ZMod e) ∈ C → 2 * C.card + 1 = e → b ∉ C + C →
    Tendsto (fun n => θ n / n) U (𝓝 0) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → (15 / 32 : ℝ) * n + θ n ≤ z → z ∈ S n) →
    P s ≤ (4 * s - 3 / 5) / 11

/-- With the long cutoff at or above one, reflection through the omitted target and the site
bound rule out a pair excess. -/
private theorem longCutoff_lt_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hgt : Y / 2 < windowMass P Y u + windowMass P Y v) : v < 1 := by
  by_contra! hv
  have ⟨homit, hlim⟩ := omittedPeriodMultiple hP hy 0
  have hlim' : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 (2 * (1 / 2 : ℝ))) := by
    convert hlim using 1 <;> norm_num
  have homit' : ∀ᶠ n : ℕ in U, ¬ MemInt (S n) (n : ℤ) := by simpa using homit
  have hreflection := pairCountOmittedLimit hP.toIsProfile (μ := fun n => (n : ℤ)) (c := 1 / 2) homit'
    (by simpa only [Int.cast_natCast] using hlim') (α := 0) (β := 1) (by norm_num) (by norm_num)
  have hzero : P 0 = 0 := profile_of_nonpos hP.toIsProfile le_rfl
  norm_num at hreflection
  have hu' := profile_sub_le hP.toIsProfile hu
  have hv' := profile_sub_le hP.toIsProfile hv
  unfold windowMass at hgt
  linarith [profile_nonneg hP.toIsProfile (u - Y), profile_nonneg hP.toIsProfile (v - Y)]

/-- **Order nine on the ramp.** A saturated order-nine pair forces a zero-label tail at
height at most one third, contradicting the ramp ceiling of 7/20. -/
theorem orderNine_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s Y u v : ℝ} {y T V : ℕ → ℕ} {A B : Finset (ZMod 9)}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 0 ≤ a) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hgt : Y / 2 < windowMass P Y u + windowMass P Y v)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 u))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 v))
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (y n) (T n) (V n) 9 A B) : False := by
  have hv := longCutoff_lt_one hP hy hu hbudget hgt
  have hVn : ∀ᶠ n in U, V n ≤ n := by
    filter_upwards [hV.eventually (gt_mem_nhds hv), hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hle : (V n : ℝ) ≤ (n : ℝ) := by
      simpa only [one_mul] using ((div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le
    exact_mod_cast hle
  obtain ⟨-, -, hd, htail⟩ := orderNine_saturatedPair_bounds hP hy hT hV
    (h420.mono fun n hn => (by decide : 3 ∣ 420).trans hn) hVn hsat hbudget
  apply not_labelTail_eight_nine (Or.inr rfl) hP h420 hs₁ hs₂ ha hex
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hbound
  have hd' : 2 * u - Y ≤ 7 / 20 := by linarith [hy.pos]
  exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add hd' le_rfl) (Nat.cast_nonneg n)).trans hbound)

private theorem cell_bounds {c a : ℝ}
    (h : (c, a) ∈ T7.rampCells ∨ (c = 5 / 12 ∧ a = 0)) : c ≤ 15 / 32 ∧ 0 ≤ a := by
  rcases h with h | ⟨rfl, rfl⟩
  · simp only [T7.rampCells, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · norm_num

private theorem capRamp_sorted (hprime : RampPrimeCap) (hrank : RampRankCap)
    (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s c a₀ : ℝ)
    (y : ℕ → ℕ) (Y u v : ℝ)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hcell : (c, a₀) ∈ T7.rampCells ∨ (c = 5 / 12 ∧ a₀ = 0)) (ha : a₀ ≤ a)
    (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (htail : u + v - 3 * Y / 2 ≤ c) : windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  classical
  by_contra! hgt
  have h420 := hclass.mono fun _ hn => hn.1
  have heven : ∀ᶠ n : ℕ in U, Even n := h420.mono fun n hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  obtain ⟨e, b, A, B, T, V, θ, -, he₀, heodd, -, hb₀, hzero, hsub, hbC, -, hcard, hT, hV, hθ, hsat⟩ :=
    saturatedWindowPair_profile hP heven hy hu huv hbudget (δ := windowMass P Y u + windowMass P Y v - Y / 2)
      (by ring) (by linarith)
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hb := hsat.mono fun _ h => h.1
  have he105 : ¬ e ∣ 105 := by
    intro h
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans ((by decide : 105 ∣ 420).trans hn))))
  have hzero' : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add hzero (hsub hzero)
  have htail' {d : ℝ} (hd : u + v - 3 * Y / 2 ≤ d) :
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ A + B → d * n + θ n ≤ z → z ∈ S n := by
    filter_upwards [hsat] with n hn z hz hz'
    exact hn.2.2 z hz ((add_le_add (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) le_rfl).trans hz')
  rcases lt_or_ge e 17 with hlt | hge
  · have hsmall : ∀ d < 17, d % 2 = 1 → ¬ d ∣ 105 → d = 9 ∨ d = 11 ∨ d = 13 := by decide
    rcases hsmall e hlt (Nat.odd_iff.mp heodd) he105 with rfl | hprimeOrder
    · exact orderNine_false hP h420 hs₁ hs₂ ((cell_bounds hcell).2.trans ha) hex hy hu hbudget hgt
        hT hV (hsat.mono fun _ hn => hn.2.1)
    · exact hex.not_ge (hprime U S P a s e b (A + B) θ hP hs₁ hs₂ ((cell_bounds hcell).2.trans ha)
        hex hprimeOrder hb₀ hzero' hcard hbC hθ hb (htail' (htail.trans (cell_bounds hcell).1)))
  · exact hex.not_ge (hrank U S P a s c a₀ e b (A + B) θ hP hclass hs₁ hs₂ hcell ha heodd hge
      hb₀ hzero' hcard hbC hθ hb (htail' htail))

/-- The prime receiver and large-order rank bounds give the actual-period ramp cap. -/
theorem capRamp_of_receivers (hprime : RampPrimeCap) (hrank : RampRankCap) : T7.CapRamp := by
  intro U S P a s c a₀ y Y hP hclass hs₁ hs₂ hex hcell ha hy u v hu hv hbudget htail
  rcases le_total u v with huv | hvu
  · exact capRamp_sorted hprime hrank U S P a s c a₀ y Y u v hP hclass hs₁ hs₂ hex hcell ha hy hu huv
      hbudget htail
  · rw [add_comm (windowMass P Y u)]
    exact capRamp_sorted hprime hrank U S P a s c a₀ y Y v u hP hclass hs₁ hs₂ hex hcell ha hy hv hvu
      (by linarith) (by linarith)

end Erdos361.Row22
