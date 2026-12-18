module

public import Erdos361.UpperBound.Rows.Row24.SixfoldStepsThreeFour
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row24.SixfoldEvenHole
import Erdos361.UpperBound.Rows.Row24.SixfoldWindows
import Erdos361.UpperBound.Rows.Row6.W33
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: step two in the sixfold region

The reflected double bounds the top window. The sixfold block caps
the donor span, and the fourfold block bounds the tail. In the
half-density case, the sixfold block also excludes even tail members.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

private theorem sixfold_step_two_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s q ε v b : ℝ} {y γ : ℕ → ℕ} {ρ : ZMod 2}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (hs : a < s)
    (G : SixfoldDonorGates a s q ε v)
    (hfloor : sixfoldDonorFloor a s < P (s - 2 * a))
    (hlight : P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v)
    (htop : P s ≤ a / 2 + windowMass P a s / 2 + P (s - 2 * a))
    (hab : a ≤ b) (hbq : b ≤ q) (hspan₀ : 2 * P q ≤ b - a)
    (hspan₁ : 3 * (b - a) + 6 * P q ≤ 2 * (a + 3 * ε))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hγ : Tendsto (fun n => ((2 * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 4 * P q)))
    (hmem : ∀ᶠ n in U, y n ∈ S n)
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = h * ρ →
      h * leastPositive (S n) + 2 * γ n ≤ z → z + 2 * γ n ≤ h * y n → z ∈ S n) :
    P s ≤ (5 * s - 1) / 11 := by
  let t := s - 2 * a
  let τ := P t - P q
  let tmax := sixfoldTailCap a s q v
  let p₀ := sixfoldDonorFloor a s
  let pm := p₀ - tmax
  have hqt : q ≤ t := G.cutoff_le
  have hq : 0 ≤ q := by linarith only [G.cutoff_gt, ha]
  have hp₀ : p₀ < P q + τ := by dsimp only [p₀, τ, t]; linarith only [hfloor]
  have hp : pm < P q := by dsimp only [pm, p₀, tmax]; linarith only [hfloor, hlight]
  have hpos : 0 < P q := by
    have h := G.rank
    change 2 * (q - a) ≤ 9 * pm at h
    linarith only [G.cutoff_gt, h, hp]
  have hw : b - a < 4 * P q := by
    have h := G.freiman
    change a + 3 * ε ≤ 9 * pm at h
    linarith only [hspan₁, h, hp]
  let L (h n : ℕ) := h * leastPositive (S n) + 2 * γ n
  let H (h n : ℕ) : ℝ := ((h * y n : ℕ) : ℝ) - ((2 * γ n : ℕ) : ℝ)
  let ℓ (h : ℕ) := h * a + (2 * (b - a) - 4 * P q)
  let r (h : ℕ) := h * b - (2 * (b - a) - 4 * P q)
  have hL (h : ℕ) : Tendsto (fun n => (L h n : ℝ) / n) U (𝓝 (ℓ h)) := by
    refine ((hP.scale.const_mul (h : ℝ)).add hγ).congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_mul]
    ring
  have hH (h : ℕ) : Tendsto (fun n => H h n / n) U (𝓝 (r h)) := by
    refine ((hy.const_mul (h : ℝ)).sub hγ).congr fun n => ?_
    simp only [H, Nat.cast_mul]
    ring
  have hblock (h : ℕ) (hh : 2 ≤ h) : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = h * ρ →
      L h n ≤ z → (z : ℝ) ≤ H h n → z ∈ S n := by
    filter_upwards [hfill h hh] with n hn z hz hlo hhi
    have hz' : ((z + 2 * γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      dsimp only [H] at hhi
      linarith only [hhi]
    exact hn z hz hlo (by exact_mod_cast hz')
  have hEven : ∀ᶠ n in U, 2 ∣ n := h420.mono fun _ hn => (by decide : 2 ∣ 420).trans hn
  have hρ (h : ℕ) (he : 2 ∣ h) : (h : ZMod 2) * ρ = 0 := by
    rw [(ZMod.natCast_eq_zero_iff h 2).mpr he, zero_mul]
  have hn6 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = (6 : ℕ) * ρ := hEven.mono fun n hn => by
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr hn, hρ 6 (by decide)]
  have hL6 : ℓ 6 < 6 * a + (q - a) := by
    dsimp only [ℓ]
    norm_num only [Nat.cast_ofNat]
    linarith only [hw, hbq]
  have hrealBlock : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = (6 : ℕ) * ρ →
      (L 6 n : ℝ) ≤ z → (z : ℝ) ≤ H 6 n → z ∈ S n :=
    (hblock 6 (by decide)).mono fun _ hn z hz hlo hhi => hn z hz (by exact_mod_cast hlo) hhi
  have hU6 := (one_le_or_le_one_of_block hP hn6 (hL 6) (hH 6) hrealBlock).resolve_left
    (not_le.mpr (hL6.trans G.blockSixLeft))
  have hU6' : 6 * a + 4 * (b - a) + 4 * P q ≤ 1 := by
    dsimp only [r] at hU6
    norm_num only [Nat.cast_ofNat] at hU6
    linarith only [hU6]
  have hhole := sixfold_even_hole_le hP h420 ha hs G hbq hspan₀ hU6' hy hγ hmem (hfill 2 (by decide))
  have hmass : P s ≤ 3 * a / 4 + (b - a) / 4 + τ := by
    dsimp only [τ, t]
    linarith only [htop, hhole]
  have hcompare {p τmax : ℝ} (hpmin : p ≤ P q) (hτmax : τ ≤ τmax)
      (hcap : SixfoldEvenComparison a s ε p τmax) : P s ≤ (5 * s - 1) / 11 := by
    have hw' : b - a ≤ min (2 * (a / 3 + ε - p)) (1 / 4 - 3 * a / 2 - p) :=
      le_min (by linarith only [hspan₁, hpmin]) (by linarith only [hU6', hpmin])
    unfold SixfoldEvenComparison at hcap
    linarith only [hmass, hw', hτmax, hcap]
  rcases G.even.tail with ⟨hqeq, hcmp⟩ | ⟨h4, htail⟩
  · have hτ : τ = 0 := by dsimp only [τ, t]; rw [hqeq, sub_self]
    exact hcompare (p := p₀) (τmax := 0) (by linarith only [hp₀, hτ]) hτ.le hcmp
  rcases htail with ⟨hhi, hlo, hcmp⟩ | htail
  · have hτ : τ ≤ (t - q) / 2 := by
      have h := profile_mul_sub_le_of_reflected_class hP (d := 2) (by decide) (c := 0) (r₀ := (6 : ℕ) * ρ)
        (hL 6) (hH 6) (by simpa only [sub_zero] using hn6) (hblock 6 (by decide))
        hq hqt (by dsimp only [r]; norm_num only [Nat.cast_ofNat]; linarith only [hp, hhi, hspan₀])
        (by dsimp only [t, ℓ] at hL6 ⊢; linarith only [hL6, hlo])
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h]
    exact hcompare (p := p₀ - (t - q) / 2) (τmax := (t - q) / 2)
      (by linarith only [hp₀, hτ]) hτ hcmp
  rcases htail with hcmp | ⟨hzero, hcmp⟩
  · exact hcompare (p := pm) (τmax := tmax) hp.le hlight hcmp
  -- If the remaining full-density tail is nonempty, reflection of the fourfold
  -- block gives a mass bound incompatible with the floor.
  let lo := (1 - r 4) / 2
  let hi := (1 - ℓ 4) / 2
  have hlo : 0 ≤ lo := by dsimp only [lo, r]; linarith only [hU6', ha, hab]
  have hlohi : lo < hi := by dsimp only [lo, hi, r, ℓ]; linarith only [hpos, hspan₀]
  have hthi : t < hi := by dsimp only [hi, ℓ, t]; linarith only [h4, hw, hbq]
  have hone := tendsto_natCast_div_self hP.le_atTop
  have hA : Tendsto (fun n : ℕ => (((n : ℝ) - H 4 n) / 2) / n) U (𝓝 lo) :=
    (((hone.sub (hH 4)).div_const 2)).congr fun n => by ring
  have hZ : Tendsto (fun n : ℕ => (((n : ℝ) - L 4 n) / 2) / n) U (𝓝 hi) :=
    (((hone.sub (hL 4)).div_const 2)).congr fun n => by ring
  have hav : ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 1) = 0 →
      ((n : ℝ) - H 4 n) / 2 ≤ z → (z : ℝ) ≤ ((n : ℝ) - L 4 n) / 2 → False := by
    filter_upwards [hblock 4 (by decide), hEven, hP.omits] with n hn hev hnot z hz _ hz₀ hz₁
    have hzn : 2 * z + L 4 n ≤ n := by
      exact_mod_cast (show 2 * (z : ℝ) + L 4 n ≤ n by linarith only [hz₁])
    have hnz : 2 * z ≤ n := by omega
    have hmem' := hn (n - 2 * z) (by
        rw [Nat.cast_sub hnz, (ZMod.natCast_eq_zero_iff n 2).mpr hev, hρ 4 (by decide),
          (ZMod.natCast_eq_zero_iff (2 * z) 2).mpr (dvd_mul_right 2 z), sub_zero])
      (by omega) (by rw [Nat.cast_sub hnz]; push_cast; linarith only [hz₀])
    have hsum := (S n).add_mem ((S n).add_mem hz hz) hmem'
    rw [show z + z + (n - 2 * z) = n by omega] at hsum
    exact hnot hsum
  have hle (u w : ℝ) (hu : lo < u) (hw' : w < hi) (huw : u ≤ w) : P w ≤ P u := by
    have h := Row6.mul_sub_le_of_avoid hP.toIsProfile (d := 1) one_pos (c := 0)
      (hlo.trans hu.le) huw hA hZ hu hw' hav
    have hsub : P w - P u ≤ (0 : ℝ) := by
      simpa only [Nat.cast_one, one_mul, sub_self, zero_mul] using h
    linarith only [hsub]
  have hflat (u w : ℝ) (hu₀ : lo < u) (hu₁ : u < hi) (hw₀ : lo < w) (hw₁ : w < hi) :
      P u = P w := by
    rcases le_total u w with h | h
    · exact le_antisymm (profile_monotone hP.toIsProfile h) (hle u w hu₀ hw₁ h)
    · exact le_antisymm (hle w u hw₀ hu₁ h) (profile_monotone hP.toIsProfile h)
  have hPt : P t ≤ P lo := by
    rcases le_total lo t with h | h
    · have h' := A5.profile_le_of_flat hP.toIsProfile hlohi hflat h
      rwa [max_eq_left (by linarith only [hthi]), add_zero] at h'
    · exact profile_monotone hP.toIsProfile h
  have hτ : τ ≤ max 0 (lo - q) := by
    dsimp only [τ]
    rcases le_total lo q with h | h
    · linarith only [hPt, profile_monotone hP.toIsProfile h, le_max_left 0 (lo - q)]
    · linarith only [hPt, profile_sub_le hP.toIsProfile h, le_max_right 0 (lo - q)]
  have hτ' := hτ.trans (max_le_max le_rfl (show lo - q ≤ 1 / 2 - 2 * a - q - 4 * P q by
    dsimp only [lo, r]; linarith only [hspan₀]))
  have hτ₀ : τ ≤ 0 := by
    by_contra! hposτ
    have hpos' : 0 < 1 / 2 - 2 * a - q - 4 * P q := by
      by_contra! hn
      rw [max_eq_left hn] at hτ'
      linarith only [hτ', hposτ]
    rw [max_eq_right hpos'.le] at hτ'
    change 1 / 2 - 2 * a - q ≤ 3 * pm + p₀ at hzero
    linarith only [hτ', hp₀, hp, hzero]
  exact hcompare (p := p₀) (τmax := 0) (by linarith only [hp₀, hτ₀]) hτ₀ hcmp

/-- The upper sixfold piece of Z4 on multiples of 420. -/
theorem profile_le_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 2468 / 5575)
    (ha₀ : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha₁ : a ≤ 17 / 133) :
    P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  obtain ⟨q, ε, v, G, hlight, y, γ, b, ρ, hab, hbq, hspan₀, hspan₁, hy, hγ, hmem, hfill⟩ :=
    exists_sixfold_donor_step_two hP h420 hs₀ hs₁ ha₀ ha₁ hex
  obtain ⟨hfloor, htop⟩ := sixfold_windows_of_excess hP h420 hs₀ hs₁ ha₀ ha₁ hex
  exact hex.not_ge (sixfold_step_two_le hP h420 (by linarith) (by linarith) G hfloor hlight htop
    hab hbq hspan₀ hspan₁ hy hγ (hmem.mono fun _ hn => hn.1) hfill)

end Erdos361.Row24
