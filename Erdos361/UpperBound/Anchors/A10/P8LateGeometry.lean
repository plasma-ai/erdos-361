module

public import Erdos361.UpperBound.General.Windows
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith

/-! # Reflection of two bands about the reduced target -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A10

open Shared

/-- Count members of a finite centered host when its reflection target is omitted. -/
private theorem card_le_radius {S : AddSubmonoid ℕ} {μ : ℤ} (hμ : ¬ MemInt S μ)
    (Z : Finset ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hZ : ∀ z ∈ Z, z ∈ S ∧ (μ : ℝ) / 2 - r ≤ z ∧ (z : ℝ) ≤ (μ : ℝ) / 2 + r) :
    (Z.card : ℝ) ≤ r + 1 / 2 := by
  classical
  let c : ℝ := (μ : ℝ) / 2
  let A : ℤ := ⌈c - r⌉
  let B : ℤ := ⌊c + r⌋
  let I := Finset.Icc A B
  have hsites : (I.card : ℝ) ≤ 2 * r + 1 := by
    by_cases hab : A ≤ B + 1
    · have hc := Int.card_Icc_of_le A B hab
      have hc' : (I.card : ℝ) = (B : ℝ) + 1 - A := by exact_mod_cast hc
      rw [hc']
      have hA : c - r ≤ (A : ℝ) := Int.le_ceil _
      have hB : (B : ℝ) ≤ c + r := Int.floor_le _
      linarith
    · have hI : I = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hI, Finset.card_empty, Nat.cast_zero]
      linarith
  have hleft : Z.card ≤ (I.filter (MemInt S)).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ => (z : ℤ))
    · intro z hz
      obtain ⟨hm, hlo, hhi⟩ := hZ z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, z, hm, rfl⟩
      · apply Int.ceil_le.mpr
        change c - r ≤ ((z : ℤ) : ℝ)
        push_cast
        exact hlo
      · apply Int.le_floor.mpr
        change ((z : ℤ) : ℝ) ≤ c + r
        push_cast
        exact hhi
    · intro x _ y _ h
      change (x : ℤ) = (y : ℤ) at h
      exact_mod_cast h
  have hright : Z.card ≤ (I.filter (fun z => MemInt S (μ - z))).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ => μ - (z : ℤ))
    · intro z hz
      obtain ⟨hm, hlo, hhi⟩ := hZ z hz
      have hz' : MemInt S (μ - (μ - (z : ℤ))) := ⟨z, hm, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hz'⟩
      · apply Int.ceil_le.mpr
        change c - r ≤ ((μ - (z : ℤ) : ℤ) : ℝ)
        push_cast
        dsimp [c]
        linarith
      · apply Int.le_floor.mpr
        change ((μ - (z : ℤ) : ℤ) : ℝ) ≤ c + r
        push_cast
        dsimp [c]
        linarith
    · intro x _ y _ h
      change μ - (x : ℤ) = μ - (y : ℤ) at h
      omega
  have hcard : 2 * Z.card ≤ I.card := by
    have := pairCount_int hμ I
    omega
  have hcard' : (2 : ℝ) * Z.card ≤ I.card := by exact_mod_cast hcard
  linarith

/-- The positive members through a closed upper cutoff and above a lower cutoff. -/
private noncomputable def bandSites (S : AddSubmonoid ℕ) (n : ℕ) (lo hi : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊lo * n⌋₊ ⌊hi * n⌋₊).filter (· ∈ S)

private theorem bandSites_mem {S : AddSubmonoid ℕ} {n z : ℕ} {lo hi : ℝ}
    (h : z ∈ bandSites S n lo hi) : z ∈ S ∧ lo * n ≤ z ∧ (z : ℝ) ≤ hi * n := by
  classical
  obtain ⟨hz, hmem⟩ := Finset.mem_filter.mp h
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hz
  have hpos : z ≠ 0 := by omega
  have hlo' : ((⌊lo * n⌋₊ + 1 : ℕ) : ℝ) ≤ z := by
    exact_mod_cast (show ⌊lo * n⌋₊ + 1 ≤ z by omega)
  exact ⟨hmem, (Nat.lt_floor_add_one (lo * n)).le.trans (by simpa using hlo'),
    (Nat.le_floor_iff' hpos).mp hhi⟩

private theorem bandSites_limit {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {lo hi : ℝ} (hlo : lo ≤ hi) :
    Tendsto (fun n => ((bandSites (S n) n lo hi).card : ℝ) / n) l (𝓝 (P hi - P lo)) := by
  classical
  apply ((hP.tendsto hi).sub (hP.tendsto lo)).congr
  intro n
  have hn : ⌊lo * n⌋₊ ≤ ⌊hi * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg n))
  unfold prefixDensity
  change _ = ((bandSites (S n) n lo hi).card : ℝ) / n
  rw [semigroupPrefixCard_eq_add (S n) hn]
  unfold bandSites
  push_cast
  rw [add_div, add_sub_cancel_left]

/-- If both bands carry mass, their summed width is bounded by the larger radius of the sum
host about the reduced target. -/
theorem bandPair_le_radius {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a lo₁ hi₁ lo₂ hi₂ : ℝ} (hP : StandingProfile l S P a) (ha : 0 < a)
    (h₁ : P lo₁ < P hi₁) (h₂ : P lo₂ < P hi₂) :
    (P hi₁ - P lo₁) + (P hi₂ - P lo₂) ≤
      max ((1 - a) / 2 - (lo₁ + lo₂)) (hi₁ + hi₂ - (1 - a) / 2) := by
  let A := fun n => bandSites (S n) n lo₁ hi₁
  let B := fun n => bandSites (S n) n lo₂ hi₂
  let x := fun n => leastPositive (S n)
  let τ (n : ℕ) : ℤ := (n : ℤ) - (x n : ℤ)
  have hlim₁ := bandSites_limit hP.toIsProfile
    (le_of_not_ge fun h => h₁.not_ge (profile_monotone hP.toIsProfile h))
  have hlim₂ := bandSites_limit hP.toIsProfile
    (le_of_not_ge fun h => h₂.not_ge (profile_monotone hP.toIsProfile h))
  have ht := omittedPeriodMultiple hP (leastPositive_actualPeriod hP ha) 1
  have hτlim : Tendsto (fun n => (τ n : ℝ) / n) l (𝓝 (1 - a)) := by
    simpa [τ, x] using ht.2
  have hτomit : ∀ᶠ n in l, ¬ MemInt (S n) (τ n) := by simpa [τ, x] using ht.1
  let R (n : ℕ) := max ((τ n : ℝ) / n / 2 - (lo₁ + lo₂))
    (hi₁ + hi₂ - (τ n : ℝ) / n / 2)
  have hR := ((hτlim.div_const 2).sub_const (lo₁ + lo₂)).max
    (tendsto_const_nhds.sub (hτlim.div_const 2) : Tendsto _ l (𝓝 (hi₁ + hi₂ - (1 - a) / 2)))
  have herror := (tendsto_const_div_atTop_nhds_zero_nat (3 / 2 : ℝ)).mono_left hP.le_atTop
  have hupper : Tendsto (fun n => R n + (3 / 2 : ℝ) / n) l
      (𝓝 (max ((1 - a) / 2 - (lo₁ + lo₂)) (hi₁ + hi₂ - (1 - a) / 2))) := by
    simpa [R] using hR.add herror
  apply le_of_tendsto_of_tendsto (hlim₁.add hlim₂) hupper
  filter_upwards [hτomit, hP.le_atTop (eventually_gt_atTop 0),
    hlim₁.eventually (lt_mem_nhds (sub_pos.mpr h₁)),
    hlim₂.eventually (lt_mem_nhds (sub_pos.mpr h₂))] with n hn hpos hA hB
  change 0 < (A n).card / (n : ℝ) at hA
  change 0 < (B n).card / (n : ℝ) at hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have hcA : (0 : ℝ) < (A n).card := by simpa using (lt_div_iff₀ hn').mp hA
  have hcB : (0 : ℝ) < (B n).card := by simpa using (lt_div_iff₀ hn').mp hB
  have hneA : (A n).Nonempty := Finset.card_pos.mp (by exact_mod_cast hcA)
  have hneB : (B n).Nonempty := Finset.card_pos.mp (by exact_mod_cast hcB)
  have hg := cauchy_davenport_add_of_linearOrder_isCancelAdd hneA hneB
  have hr₀ : (τ n : ℝ) / 2 - (lo₁ + lo₂) * n ≤ R n * n := by
    have h := mul_le_mul_of_nonneg_right (le_max_left
      ((τ n : ℝ) / n / 2 - (lo₁ + lo₂)) (hi₁ + hi₂ - (τ n : ℝ) / n / 2)) hn'.le
    rwa [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hn'.ne'] at h
  have hr₁ : (hi₁ + hi₂) * n - (τ n : ℝ) / 2 ≤ R n * n := by
    have h := mul_le_mul_of_nonneg_right (le_max_right
      ((τ n : ℝ) / n / 2 - (lo₁ + lo₂)) (hi₁ + hi₂ - (τ n : ℝ) / n / 2)) hn'.le
    rwa [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hn'.ne'] at h
  have hR₀ : 0 ≤ R n * n := by
    have hlo := profile_monotone hP.toIsProfile
    have h₁' : lo₁ ≤ hi₁ := le_of_not_ge fun hz => h₁.not_ge (hlo hz)
    have h₂' : lo₂ ≤ hi₂ := le_of_not_ge fun hz => h₂.not_ge (hlo hz)
    have hspan := mul_le_mul_of_nonneg_right (add_le_add h₁' h₂') hn'.le
    linarith
  have hcount := card_le_radius hn (A n + B n) hR₀ (by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨huS, hul, huu⟩ := bandSites_mem hu
    obtain ⟨hvS, hvl, hvu⟩ := bandSites_mem hv
    exact ⟨(S n).add_mem huS hvS, by push_cast; nlinarith, by push_cast; nlinarith⟩)
  have hg' : ((A n).card : ℝ) + (B n).card ≤ ((A n + B n).card : ℝ) + 1 := by
    exact_mod_cast (show (A n).card + (B n).card ≤ (A n + B n).card + 1 by omega)
  change ((A n).card : ℝ) / n + (B n).card / n ≤ _
  rw [← add_div]
  calc
    _ ≤ (R n * n + (3 / 2 : ℝ)) / n :=
      (div_le_div_iff_of_pos_right hn').mpr (by linarith)
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hn'.ne']

end Erdos361.A10
