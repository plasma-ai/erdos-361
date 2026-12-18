module

public import Erdos361.UpperBound.Anchors.A10.P8HighCount
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Windows
import Erdos361.Certificates.A10.P8High.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The clipped top window in the high P8 range -/

@[expose] public section

open Filter Topology

namespace Erdos361.A10

open Shared

private theorem topRank_cap {e k₀ k₁ : ℕ} {a : ℝ} (he : 7 ≤ e) (h60 : ¬ e ∣ 60)
    (hk₁ : 1 ≤ k₁) (hord : k₁ ≤ k₀) (hrank : 3 * k₀ + k₁ ≤ e + 2)
    (ha₀ : 3 / 28 ≤ a) (ha₁ : a ≤ 1 / 8) :
    a * k₁ + (1 / 7 - a) * (k₀ - k₁) ≤ (e : ℝ) / 28 := by
  by_cases hsmall : e < 15
  · exact Certificates.A10.P8High.rank_sound Certificates.A10.P8High.rankData_ok
      he hsmall h60 hk₁ hord hrank ha₀ ha₁
  have he' : (15 : ℝ) ≤ e := by exact_mod_cast le_of_not_gt hsmall
  have horder : (k₁ : ℝ) ≤ k₀ := by exact_mod_cast hord
  have hr : 3 * (k₀ : ℝ) + k₁ ≤ (e : ℝ) + 2 := by exact_mod_cast hrank
  let δ : ℝ := 1 / 7 - a
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ' : 0 ≤ a - 4 * δ / 3 := by dsimp [δ]; linarith
  have hfirst : (k₀ : ℝ) - k₁ ≤ ((e : ℝ) + 2 - 4 * k₁) / 3 := by linarith
  have hsecond : (k₁ : ℝ) ≤ ((e : ℝ) + 2) / 4 := by linarith
  change a * k₁ + δ * ((k₀ : ℝ) - k₁) ≤ _
  calc
    _ ≤ δ * ((e : ℝ) + 2) / 3 + (a - 4 * δ / 3) * k₁ := by
      have := mul_le_mul_of_nonneg_left hfirst hδ
      linarith
    _ ≤ a * ((e : ℝ) + 2) / 4 := by
      have := mul_le_mul_of_nonneg_left hsecond hδ'
      linarith
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right ha₁ (by positivity : 0 ≤ ((e : ℝ) + 2))
      linarith

/-- The top window through two sevenths contributes at most one twenty-eighth. -/
theorem p8_topWindow_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 3 / 28 ≤ a) (ha₁ : a ≤ 1 / 8) : windowMass P a (2 / 7) ≤ 1 / 28 := by
  let x := fun n => leastPositive (S n)
  let s : ℝ := 2 / 7
  let t : ℝ := 1 / 7 + a
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hts : t ≤ s := by dsimp [t, s]; linarith
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨V, T, hTV, _, hV, hT, hbud, hVm, hTm⟩ :=
    exists_mixedFourCutoffs hP hx ht hts (by dsimp [s, t]; linarith)
  obtain ⟨e, he⟩ := exists_mixedFourProfile hP hx hbud
  rcases mixed_const_or_tendsto U e with ⟨d, hd⟩ | heInfinity
  · have hD : ∀ᶠ n in U, MixedFourRanks (S n) n (x n) (T n) (V n) d := by
      filter_upwards [he, hd] with n he hn
      rwa [← hn]
    obtain ⟨n₀, hn₀, hdata⟩ := (hS.and hD).exists
    obtain ⟨_, hnd, hd₀, _, _, _, _⟩ := hdata
    have h60 : ¬ d ∣ 60 := fun h => hnd (h.trans hn₀.1)
    have h7 := seven_le_of_not_dvd_sixty hd₀ h60
    let : NeZero d := ⟨hd₀.ne'⟩
    let K₀ := fun n => (mixedLabels (S n) (x n) (V n) d).card
    let K₁ := fun n => (mixedLabels (S n) (x n) (T n) d).card
    have hbound (F : ℕ → ℕ) : ∀ᶠ n in U, (mixedLabels (S n) (x n) (F n) d).card ≤ d :=
      Eventually.of_forall fun n => by
        simpa [ZMod.card] using Finset.card_le_univ (mixedLabels (S n) (x n) (F n) d)
    obtain ⟨k₀, _, hk₀⟩ := Shared.boundedEventuallyConst U K₀ d (hbound V)
    obtain ⟨k₁, _, hk₁⟩ := Shared.boundedEventuallyConst U K₁ d (hbound T)
    have hkcond : ∀ᶠ _ : ℕ in (U : Filter ℕ), 1 ≤ k₁ ∧ k₁ ≤ k₀ ∧ 3 * k₀ + k₁ ≤ d + 2 := by
      filter_upwards [hD, hk₀, hk₁] with n hn hn₀ hn₁
      have hsub := Finset.card_le_card (mixedLabels_mono (S n) (x n) d (hTV n))
      change K₁ n ≤ K₀ n at hsub
      exact ⟨hn₁ ▸ hn.2.2.2.1, hn₀ ▸ hn₁ ▸ hsub, hn₀ ▸ hn₁ ▸ hn.2.2.2.2.1⟩
    obtain ⟨_, hr₁, hsub, hrank⟩ := hkcond.exists
    have hlim₁ := hVm.mul (tendsto_const_nhds (x := (d : ℝ)))
    have hlim₂ := (hx.tendsto.mul (tendsto_const_nhds (x := (k₁ : ℝ)))).add
      ((hV.sub hT).mul (tendsto_const_nhds (x := ((k₀ : ℝ) - k₁))))
    have herror :=
      (tendsto_const_div_atTop_nhds_zero_nat ((d : ℝ) * k₀)).mono_left hP.le_atTop
    have hlim : windowMass P a s * d ≤ a * k₁ + (s - t) * (k₀ - k₁) + 0 := by
      apply le_of_tendsto_of_tendsto hlim₁ (hlim₂.add herror)
      filter_upwards [hS, hx.mem, hD, hk₀, hk₁, hP.le_atTop (eventually_gt_atTop 0)]
        with n hSn hxSn hDn hn₀ hn₁ hn
      have hp := mixed_top_card hxSn hSn.2 hd₀ hDn.1 (hTV n)
      change ((rowResidues (S n) (x n) (V n)).card : ℝ) * d ≤
        x n * K₁ n + (V n - T n : ℝ) * (K₀ n - K₁ n) + d * K₀ n at hp
      rw [hn₀, hn₁] at hp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hscaled := div_le_div_of_nonneg_right hp hn'.le
      convert hscaled using 1 <;> ring
    have hcap := topRank_cap h7 h60 hr₁ hsub hrank ha₀ ha₁
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
    dsimp [s, t] at hlim ⊢
    apply le_of_mul_le_mul_right _ hd'
    linarith
  · have hmix := mixed_diverging_le hx.tendsto hVm hTm heInfinity he
    obtain ⟨_, hdiff, _⟩ := Shared.windowMassBounds U S P x a hP.toIsProfile hx
    have hwindow := hdiff t s hts
    dsimp [s, t] at hmix hwindow
    linarith

end Erdos361.A10
