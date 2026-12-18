module

public import Erdos361.Exact.FifthStableFinite
public import Erdos361.Exact.FifthStable
import Erdos361.Exact.CoreProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Competitive fifth-band prefixes and their limiting densities -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

open Shared

/-- The classification of standing profiles at a fixed real cutoff. -/
def FifthClassification (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    FifthProfileData U S P a s → FifthProfileShape U S P s

/-- The eighths rate follows from the two interval rates. -/
private structure FifthRates (U : Ultrafilter ℕ) (s m : ℝ) : Prop where
  hm : 1 / 42 ≤ m
  hi : s - 1 / 6 ≤ m
  h11 : (∀ᶠ n : ℕ in U, ¬ 11 ∣ n) → (2 * s - 1 / 10) / 11 ≤ m
  h13 : (∀ᶠ n : ℕ in U, ¬ 13 ∣ n) → (3 * s - 1 / 4) / 13 ≤ m

private theorem fifth_rates {U : Ultrafilter ℕ} {N k : ℕ → ℕ} {s m : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop)
    (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s))
    (hk : Tendsto (fun n => (k n : ℝ) / n) U (𝓝 m))
    (hc : ∀ᶠ n in U, 420 ∣ n ∧ FifthCompetitive (k n) (N n) n) :
    FifthRates U s m := by
  have hpos : ∀ᶠ n : ℕ in U, (0 : ℝ) < n := by
    filter_upwards [hU (eventually_gt_atTop 0)] with n hn
    exact Nat.cast_pos.mpr hn
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).mono_left hU
  have hplus := hk.add herr
  rw [add_zero] at hplus
  constructor
  · refine ge_of_tendsto hk ?_
    filter_upwards [hc, hpos] with n h hn
    have hd := h.1
    have hm := h.2.1
    have h₀ : (n : ℝ) ≤ 42 * k n := by exact_mod_cast (show n ≤ 42 * k n by omega)
    rw [le_div_iff₀ hn]
    linarith
  · refine le_of_tendsto_of_tendsto (hN.sub_const (1 / 6)) hk ?_
    filter_upwards [hc, hpos] with n h hn
    have hi := h.2.2.1
    have h₀ : 6 * (N n : ℝ) ≤ 6 * k n + n := by
      exact_mod_cast (show 6 * N n ≤ 6 * k n + n by omega)
    change (N n : ℝ) / n - 1 / 6 ≤ (k n : ℝ) / n
    field_simp
    linarith
  · intro h11
    refine le_of_tendsto_of_tendsto (((hN.const_mul 2).sub_const (1 / 10)).div_const 11) hplus ?_
    filter_upwards [hc, hpos, h11] with n h hn hp
    have hr := h.2.2.2.1 hp
    unfold fifthEleven at hr
    have h₀ : 20 * (N n : ℝ) ≤ 110 * (k n + 3 : ℝ) + n := by
      exact_mod_cast (show 20 * N n ≤ 110 * (k n + 3) + n by omega)
    change (2 * ((N n : ℝ) / n) - 1 / 10) / 11 ≤ (k n : ℝ) / n + 3 / n
    field_simp
    linarith
  · intro h13
    refine le_of_tendsto_of_tendsto (((hN.const_mul 3).sub_const (1 / 4)).div_const 13) hplus ?_
    filter_upwards [hc, hpos, h13] with n h hn hp
    have hr := h.2.2.2.2 hp
    unfold fifthThirteen at hr
    have h₀ : 12 * (N n : ℝ) ≤ 52 * (k n + 3 : ℝ) + n := by
      exact_mod_cast (show 12 * N n ≤ 52 * (k n + 3) + n by omega)
    change (3 * ((N n : ℝ) / n) - 1 / 4) / 13 ≤ (k n : ℝ) / n + 3 / n
    field_simp
    linarith

private theorem fifth_shape_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s m : ℝ} (hr : FifthRates U s m) (h : FifthProfileShape U S P s) : P s ≤ m := by
  rcases h with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, hp, -⟩ | ⟨he, hp, -⟩ | ⟨-, he, -⟩
  · exact he.trans_le hr.hi
  · exact he.trans_le hr.hm
  · linarith [hr.hm, hr.hi]
  · exact he.trans_le (hr.h11 hp)
  · exact he.trans_le (hr.h13 hp)
  · exact he.trans_le hr.hm

/-- If the monoid comparison gives a listed shape, the retained
core has full limiting mass. The same argument handles both floors. -/
theorem fifth_moving {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5)
    (hc : FifthClassification s) {N J : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s))
    (hJ : s = 4 / 21 → ∀ n : ℕ, 420 ∣ n → N n = J n)
    (hcut : 4 / 21 ≤ s → ∀ n : ℕ, 4 * n ≤ 21 * (N n + 1)) :
    ∀ᶠ n in atTop, 420 ∣ n → ∀ A ⊆ Icc 1 (N n), Avoids A n →
      FifthCompetitive A.card (N n) n → FifthShape A (N n) n (J n) := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧ ∃ A ⊆ Icc 1 (N n), Avoids A n ∧
    FifthCompetitive A.card (N n) n ∧ ¬ FifthShape A (N n) n (J n)}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hlim := hN.mono_left hU
  have hgood : ∀ᶠ n in U, N n ≤ n ∧ A n ⊆ Icc 1 (N n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (show s < 1 by linarith))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  obtain ⟨m, -, -, hm⟩ := boundedTendsto U (fun n => ((A n).card : ℝ) / n) 0 1 (by
    filter_upwards [hgood, hpos] with n hg hn
    have hk := card_le_card hg.2.1
    rw [Nat.card_Icc] at hk
    exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn)).mpr
      (by exact_mod_cast (show (A n).card ≤ n by have := hg.1; omega))⟩)
  have hr := fifth_rates (k := fun n => (A n).card) hU hlim hm
    (hG.mono fun n h => ⟨h.1, hs n h⟩)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith [hr.hm]) hm
      (Eventually.of_forall fun _ => le_rfl)
  have hsa : a ≤ s := by
    by_contra! h
    linarith [profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h.le, hr.hm]
  have hj : 1 / 42 ≤ P (4 / 21) := by
    rcases le_total s (4 / 21) with h | h
    · exact hr.hm.trans (hlo.trans (profile_monotone hP.toIsProfile h))
    · linarith [profile_sub_le hP.toIsProfile h, hr.hi]
  have D : FifthProfileData U S P a s :=
    ⟨hP, hG.mono fun _ h => h.1, hx, hl, hu, ha, hsa, hr.hm.trans hlo, hr.hi.trans hlo, hj,
      fun h => (hr.h11 h).trans hlo, fun h => (hr.h13 h).trans hlo⟩
  have hshape := hc D
  have he := le_antisymm hlo (fifth_shape_mass hr hshape)
  rw [he] at hm
  have H : FifthStableData U S P a s N J A B (fun n => ((A n).card : ℝ) / n) :=
    ⟨D, hlim, fun h => D.hd.mono (hJ h), fun h => Eventually.of_forall (hcut h),
      hm, Eventually.of_forall fun _ => le_rfl, hG.mono hA, hB, hloss⟩
  obtain ⟨n, hg, hs⟩ := (hG.and (fifth_stable H hshape)).exists
  exact hbad n hg hs

/-- The integer join is exact on multiples of 420. The reflected
prefix loses precisely one site there. -/
theorem fifth_control_of_classification {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5)
    (hc : FifthClassification s) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      FifthLowControl ⌊s * n⌋₊ n ∧ FifthHighControl (n - ⌊(1 - s) * n⌋₊ - 1) n := by
  let N (n : ℕ) := ⌊s * n⌋₊
  let M (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) :=
    tendsto_div_of_abs_sub_le le_rfl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) := by
    apply tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using
      abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  have hj : s = 4 / 21 → ∀ n : ℕ, 420 ∣ n → N n = 8 * (n / 42) := by
    rintro hs _ ⟨t, rfl⟩
    unfold N
    rw [hs, show (4 / 21 : ℝ) * ((420 * t : ℕ) : ℝ) = ((80 * t : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
    omega
  have hk : s = 4 / 21 → ∀ n : ℕ, 420 ∣ n → M n = 8 * (n / 42) - 1 := by
    rintro hs _ ⟨t, rfl⟩
    unfold M
    rw [hs, show (1 - 4 / 21 : ℝ) * ((420 * t : ℕ) : ℝ) = ((340 * t : ℕ) : ℝ) by
      push_cast; ring, Nat.floor_natCast]
    omega
  have hn (h : 4 / 21 ≤ s) (n : ℕ) : 4 * n ≤ 21 * (N n + 1) := by
    have h₁ : (4 / 21 : ℝ) * n ≤ s * n := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)
    have h₂ : s * n < (N n : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show 4 * (n : ℝ) ≤ 21 * ((N n : ℝ) + 1) by linarith)
  have hm (h : 4 / 21 ≤ s) (n : ℕ) : 4 * n ≤ 21 * (M n + 1) := by
    have h₁ : (4 / 21 : ℝ) * n ≤ s * n := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)
    have h₂ := Nat.floor_le (mul_nonneg (show 0 ≤ 1 - s by linarith) (Nat.cast_nonneg n))
    have h₃ : 21 * ⌊(1 - s) * n⌋₊ ≤ 17 * n := by
      exact_mod_cast (show (21 : ℝ) * ⌊(1 - s) * n⌋₊ ≤ 17 * n by linarith)
    unfold M
    omega
  filter_upwards [fifth_real_room hl hu, fifth_moving hl hu hc (J := fun n => 8 * (n / 42))
    hN hj hn, fifth_moving hl hu hc (J := fun n => 8 * (n / 42) - 1) hM hk hm]
    with n hroom hlow hhigh
  intro hd
  obtain ⟨hl₁, hu₁⟩ := hroom.2.2 _ (Or.inl rfl)
  obtain ⟨hl₂, hu₂⟩ := hroom.2.2 _ (Or.inr rfl)
  exact ⟨fifth_low_prefix hd hroom.1 hl₁ hu₁ (hlow hd),
    fifth_high_prefix hd hroom.1 hl₂ hu₂ (hhigh hd)⟩

end Erdos361.Reciprocal
