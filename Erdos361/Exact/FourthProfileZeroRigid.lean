module

public import Erdos361.Exact.FourthProfileZeroData
public import Erdos361.Exact.FourthProfileZeroRigidTwo
public import Erdos361.Exact.FourthProfileZeroRigidCosts
public import Erdos361.UpperBound.Rows.Row0.Rigid
import Erdos361.UpperBound.Rows.Row0.DoubledCap
import Erdos361.UpperBound.Rows.Row0.HallPath
import Erdos361.UpperBound.Rows.Row0.HallLevInterval
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Bool.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid

/-! # Rigidity at equality on the central scales -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row0

set_option maxHeartbeats 2000000

private theorem ray_ceiling_table {d : ℕ}
    (hd : d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ)) :
    Certificates.SmallScale.conductor d = some (Certificates.Row0Planes.rayCeiling d).val := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- The holes of the zero line satisfy the host, scale and ceiling rows because
the limiting profile has no tail from a tabulated conductor. -/
private theorem fourth_zero_level {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D₀ : FourthZeroData U S P a) {A : ℕ → Finset ℕ} {x : ℕ → ℕ} {u D K : ℝ}
    (hA : ∀ᶠ n in U, 0 ∈ A n ∧ x n ∈ A n ∧ 0 < x n ∧
      ∀ z ∈ A n, z ∈ S n ∧ z ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ (z = 0 ∨ x n ≤ z))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hu : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 u))
    (hD : Tendsto (fun n => ((A n + A n).card : ℝ) / n) U (𝓝 D))
    (hK : 7 / 30 ≤ (K + 1) * a) :
    ((∀ᶠ n in U, 3 * (A n).card ≤ (A n + A n).card + 3) ∧ u ≤ D - 2 * u) ∨
      ∃ g : ℝ, 0 ≤ g ∧ g ≤ D - 2 * u ∧
        ((∃ d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ),
            u + g ≤ 7 / (30 * d) ∧ 7 / (30 * ((K + 1) * d)) ≤ g ∧
            ((Certificates.Row0Planes.rayCeiling d).val : ℝ) / (2 * d) ≤ g) ∨
          (u + g ≤ 7 / (30 * 32) ∧ u ≤ K * g)) := by
  classical
  have hP := D₀.hP
  have hdiv := D₀.hd
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  have hEle (n : ℕ) : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  have hE2 (n : ℕ) : 2 * ⌊(7 / 30 : ℝ) * n⌋₊ ≤ n := by
    have : ((2 * ⌊(7 / 30 : ℝ) * n⌋₊ : ℕ) : ℝ) ≤ n := by push_cast; linarith [hEle n]
    exact_mod_cast this
  have ha : 0 ≤ a := ge_of_tendsto hx (Eventually.of_forall fun n => by positivity)
  have hu₀ : 0 ≤ u := ge_of_tendsto hu (Eventually.of_forall fun n => by positivity)
  have hK₁ : 0 < K + 1 := by
    by_contra h
    push Not at h
    nlinarith
  by_cases hlarge : ∀ᶠ n in U, 3 * (A n).card ≤ (A n + A n).card + 3
  · refine Or.inl ⟨hlarge, ?_⟩
    have hle : 3 * u ≤ D + 3 * 0 := by
      have h₁ : Tendsto (fun n => ((3 * (A n).card : ℕ) : ℝ) / n) U (𝓝 (3 * u)) :=
        (hu.const_mul 3).congr fun n => by push_cast; ring
      have h₂ : Tendsto (fun n => (((A n + A n).card + 3 : ℕ) : ℝ) / n) U (𝓝 (D + 3 * 0)) :=
        (hD.add (hinv.const_mul 3)).congr fun n => by push_cast; ring
      refine le_of_tendsto_of_tendsto h₁ h₂ ?_
      filter_upwards [hlarge] with n hn
      have hcast : ((3 * (A n).card : ℕ) : ℝ) ≤ ((A n + A n).card + 3 : ℕ) := by exact_mod_cast hn
      exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
    linarith
  right
  have hsmall : ∀ᶠ n in U, (A n + A n).card + 4 ≤ 3 * (A n).card :=
    (Ultrafilter.eventually_not.mpr hlarge).mono fun n h => by omega
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℕ, dd = fun n => (A n).gcd id := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : ℕ → ℕ, LL = fun n => (A n).sup id / dd n := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = fun n => LL n + 1 - (A n).card := ⟨_, rfl⟩
  have hfacts : ∀ᶠ n in U, 0 < dd n ∧ dd n * LL n ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧
      G n + (A n).card = LL n + 1 ∧ G n ≤ LL n ∧ G n + 2 * (A n).card ≤ (A n + A n).card + 1 ∧
      (∀ t, dd n ∣ t → 2 * dd n * G n ≤ t → t ∈ S n) ∧ x n ≤ dd n * (G n + 1) := by
    filter_upwards [hA, hsmall] with n ⟨h0, hxA, hxpos, hmem⟩ hn
    obtain ⟨hd, -, htop, hcard, hvac, hray, hgap⟩ := zeroLine_ray h0 hxA hxpos hn
    have hone : 1 ≤ (A n).card := Finset.card_pos.mpr ⟨0, h0⟩
    subst hG hLL hdd
    dsimp only
    exact ⟨hd, (hmem _ htop).2.1, by omega, by omega, by omega,
      hray (S n) fun z hz => (hmem z hz).1, hgap fun z hz => (hmem z hz).2.2⟩
  obtain ⟨g, hg₀, -, hg⟩ := Shared.boundedTendsto U (fun n => (G n : ℝ) / n) 0 2 (by
    filter_upwards [hfacts, hpos] with n ⟨hd, htop, _, hGL, _⟩ hn
    have hLd : LL n ≤ dd n * LL n := Nat.le_mul_of_pos_left _ hd
    have hGn : ((G n : ℕ) : ℝ) ≤ 2 * n := by
      have : G n ≤ 2 * n := by have := hE2 n; omega
      exact_mod_cast this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_iff₀ hn').mpr hGn⟩)
  have hvac : g + 2 * u ≤ D + 0 := by
    have h₁ : Tendsto (fun n => ((G n + 2 * (A n).card : ℕ) : ℝ) / n) U (𝓝 (g + 2 * u)) :=
      (hg.add (hu.const_mul 2)).congr fun n => by push_cast; ring
    have h₂ : Tendsto (fun n => (((A n + A n).card + 1 : ℕ) : ℝ) / n) U (𝓝 (D + 0)) :=
      (hD.add hinv).congr fun n => by push_cast; ring
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [hfacts] with n ⟨_, _, _, _, hv, _⟩
    have hcast : ((G n + 2 * (A n).card : ℕ) : ℝ) ≤ ((A n + A n).card + 1 : ℕ) := by
      exact_mod_cast hv
    exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
  refine ⟨g, hg₀, by linarith, ?_⟩
  by_cases hbd : ∃ N, ∀ᶠ n in U, dd n ≤ N
  · obtain ⟨N, hN⟩ := hbd
    obtain ⟨d, -, hdc⟩ := Shared.boundedEventuallyConst U dd N hN
    have hfd : ∀ᶠ n in U, 0 < d ∧ d * LL n ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧
        G n + (A n).card = LL n + 1 ∧ G n ≤ LL n ∧
        (∀ t, d ∣ t → 2 * d * G n ≤ t → t ∈ S n) ∧ x n ≤ d * (G n + 1) := by
      filter_upwards [hfacts, hdc] with n ⟨h1, h2, h3, h4, _, h6, h7⟩ hn
      rw [hn] at h1 h2 h6 h7
      exact ⟨h1, h2, h3, h4, h6, h7⟩
    obtain ⟨n₀, hd₀, -⟩ := hfd.exists
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
    have hhost : (d : ℝ) * (u + g) ≤ 7 / 30 + d * 0 := by
      have h₁ : Tendsto (fun n => (d : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n)) U
          (𝓝 (d * (u + g))) := (hu.add hg).const_mul (d : ℝ)
      refine le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.add (hinv.const_mul (d : ℝ))) ?_
      filter_upwards [hfd] with n ⟨_, htop, hGeq, _⟩
      have hcast : ((d * ((A n).card + G n) : ℕ) : ℝ) ≤ ((⌊(7 / 30 : ℝ) * n⌋₊ + d : ℕ) : ℝ) := by
        have : d * ((A n).card + G n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ + d := by
          rw [Nat.add_comm, hGeq, Nat.mul_add, Nat.mul_one]
          omega
        exact_mod_cast this
      push_cast at hcast
      have hEn : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n ≤ 7 / 30 :=
        div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith [hEle n])
      calc
        (d : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n) = (d * ((A n).card + G n)) / n := by ring
        _ ≤ (⌊(7 / 30 : ℝ) * n⌋₊ + d) / n := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
        _ = (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n + d * (1 / n) := by ring
        _ ≤ 7 / 30 + d * (1 / n) := by linarith
    have hgap : a ≤ d * g + d * 0 := by
      refine le_of_tendsto_of_tendsto hx
        (((hg.const_mul (d : ℝ)).add (hinv.const_mul (d : ℝ)))) ?_
      filter_upwards [hfd] with n ⟨_, _, _, _, _, hxd⟩
      have hcast : ((x n : ℕ) : ℝ) ≤ ((d * (G n + 1) : ℕ) : ℝ) := by exact_mod_cast hxd
      push_cast at hcast
      calc
        (x n : ℝ) / n ≤ (d * (G n + 1)) / n := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
        _ = d * ((G n : ℝ) / n) + d * (1 / n) := by ring
    have hhost' : u + g ≤ 7 / (30 * d) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hnd : ¬ d ∣ 60060 := by
      intro hdv
      obtain ⟨n, ⟨-, htop, -, hGL, hray, -⟩, h60, hom⟩ := (hfd.and (hdiv.and hP.omits)).exists
      apply hom
      refine hray n (hdv.trans h60) ?_
      have h1 : d * G n ≤ d * LL n := Nat.mul_le_mul_left d hGL
      have h2 := hE2 n
      calc
        2 * d * G n = 2 * (d * G n) := by ring
        _ ≤ n := by omega
    rcases lt_or_ge d 32 with hd32 | hd32
    · have hmem : d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ) := by
        have key : ∀ d < 32, 0 < d → ¬ d ∣ 60060 →
            d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ) := by
          decide
        exact key d hd32 hd₀ hnd
      refine Or.inl ⟨d, hmem, hhost', ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hgap hK₁.le]
      · by_contra hlt
        push Not at hlt
        have hδ : 2 * d * g ≤ ((Certificates.Row0Planes.rayCeiling d).val : ℝ) := by
          rw [lt_div_iff₀ (by positivity)] at hlt
          linarith
        apply D₀.hno (ray_ceiling_table hmem)
        intro ε hε
        have hlim := hg.const_mul (2 * (d : ℝ))
        filter_upwards [hfd, hpos, hlim.eventually (gt_mem_nhds
          (show 2 * (d : ℝ) * g < ((Certificates.Row0Planes.rayCeiling d).val : ℝ) + ε by
            linarith))] with n ⟨_, _, _, _, hray, _⟩ hn hl z hz hle
        refine hray z ((ZMod.natCast_eq_zero_iff _ _).mp hz) ?_
        change 2 * (d : ℝ) * ((G n : ℝ) / n) <
          ((Certificates.Row0Planes.rayCeiling d).val : ℝ) + ε at hl
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < n)] at hl
        have : ((2 * d * G n : ℕ) : ℝ) ≤ z := by push_cast; exact hl.le.trans hle
        exact_mod_cast this
    · refine Or.inr ⟨hhost'.trans ?_, ?_⟩
      · have : (32 : ℝ) ≤ d := by exact_mod_cast hd32
        gcongr
      · have h1 : (d : ℝ) * (u + g) ≤ d * ((K + 1) * g) := by
          nlinarith [mul_le_mul_of_nonneg_left hgap hK₁.le]
        have h2 := le_of_mul_le_mul_left h1 hdR
        linarith
  · push Not at hbd
    have hgrow (N : ℕ) : ∀ᶠ n in U, N < dd n := hbd N
    have hzero : u + g ≤ 0 := by
      by_contra hug
      push Not at hug
      obtain ⟨N, hN⟩ := exists_nat_gt (7 / 30 / (u + g))
      have hlim : (N : ℝ) * (u + g) ≤ 7 / 30 + N * 0 := by
        have h₁ : Tendsto (fun n => (N : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n)) U
            (𝓝 (N * (u + g))) := (hu.add hg).const_mul (N : ℝ)
        refine le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.add (hinv.const_mul (N : ℝ))) ?_
        filter_upwards [hfacts, hgrow N] with n ⟨_, htop, hGeq, _⟩ hNd
        have hcast : ((N * ((A n).card + G n) : ℕ) : ℝ) ≤ ((⌊(7 / 30 : ℝ) * n⌋₊ + N : ℕ) : ℝ) := by
          have h1 : N * LL n ≤ dd n * LL n := Nat.mul_le_mul_right _ hNd.le
          have : N * ((A n).card + G n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ + N := by
            rw [Nat.add_comm, hGeq, Nat.mul_add, Nat.mul_one]
            omega
          exact_mod_cast this
        push_cast at hcast
        have hEn : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n ≤ 7 / 30 :=
          div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith [hEle n])
        calc
          (N : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n) = (N * ((A n).card + G n)) / n := by
            ring
          _ ≤ (⌊(7 / 30 : ℝ) * n⌋₊ + N) / n := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
          _ = (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n + N * (1 / n) := by ring
          _ ≤ 7 / 30 + N * (1 / n) := by linarith
      rw [div_lt_iff₀ hug] at hN
      linarith
    have hu0 : u = 0 := by linarith
    have hg0 : g = 0 := by linarith
    subst hu0 hg0
    exact Or.inr ⟨by norm_num, by simp⟩

open Certificates.Row0Planes

/-- A nonconstant model with at most five lines violates a strict planar bound
or the direct two-line estimate. -/
private theorem fourth_rigid_planar {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D₀ : FourthZeroData U S P a) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    {B : ℕ → Finset ℕ} {x : ℕ → ℕ} {m D : ℝ}
    (hB : ∀ᶠ n in U, ∀ y, y ∈ B n ↔ y ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ y ∈ S n)
    (hx : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ ∀ y ∈ S n, 0 < y → x n ≤ y)
    (hxa : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hm : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 m)) (hexcess : 1 / 30 ≤ m)
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) U (𝓝 D)) (hcap : D ≤ 56 / 459)
    {q z : ℕ} (hq₂ : 2 ≤ q) (hq₅ : q ≤ 5) (hz : 2 * z < q) {w H : ℕ → ℕ → ℚ}
    (hmodel : ∀ᶠ n in U, FreimanFunctionOn (B n) (w n) ∧ StrictMono (H n) ∧
      (∀ y ∈ B n, ∃ i < q, w n y = H n i) ∧ (∀ i < q, ∃ y ∈ B n, w n y = H n i) ∧
      w n 0 = H n z ∧ w n (x n) = H n z) : False := by
  classical
  have hP := D₀.hP
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → ℕ, E = fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊ := ⟨_, rfl⟩
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := by
    rw [hEdef]
    exact Nat.floor_le (by positivity)
  have hEge (n : ℕ) : 7 / 30 * (n : ℝ) - 1 ≤ E n := by
    have := Nat.lt_floor_add_one ((7 / 30 : ℝ) * n)
    rw [hEdef]
    linarith
  replace hB : ∀ᶠ n in U, ∀ y, y ∈ B n ↔ y ≤ E n ∧ y ∈ S n := by rw [hEdef]; exact hB
  -- The scale index `K = ⌊E / x⌋`.
  have hxlow : ∀ᶠ n : ℕ in U, (n : ℝ) < 100 * x n := by
    have h := hxa.eventually (lt_mem_nhds (show (1 / 100 : ℝ) < a by linarith))
    filter_upwards [h, hpos] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn'] at h
    linarith
  obtain ⟨K, -, hK⟩ := Shared.boundedEventuallyConst U (fun n => E n / x n) 24 (by
    filter_upwards [hxlow] with n h
    apply Nat.div_le_of_le_mul
    have : (E n : ℝ) ≤ x n * 24 := by linarith [hEle n]
    exact_mod_cast this)
  have hKx : ∀ᶠ n in U, K * x n ≤ E n ∧ E n < (K + 1) * x n := by
    filter_upwards [hK, hx] with n hn ⟨hx0, _⟩
    have h₁ := Nat.div_mul_le_self (E n) (x n)
    have h₂ := Nat.lt_div_mul_add (a := E n) hx0
    rw [hn] at h₁ h₂
    exact ⟨h₁, by rw [Nat.add_mul, Nat.one_mul]; exact h₂⟩
  have hK₁ : (K : ℝ) * a ≤ 7 / 30 := by
    refine le_of_tendsto_of_tendsto (hxa.const_mul (K : ℝ)) tendsto_const_nhds ?_
    filter_upwards [hKx, hpos] with n ⟨h, _⟩ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : ((K * x n : ℕ) : ℝ) ≤ E n := by exact_mod_cast h
    push_cast at hc
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith [hEle n]
  have hK₂ : 7 / 30 ≤ ((K : ℝ) + 1) * a := by
    have hlim : Tendsto (fun n : ℕ => 7 / 30 - 1 / (n : ℝ)) U (𝓝 (7 / 30 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hlim
    refine le_of_tendsto_of_tendsto hlim (hxa.const_mul ((K : ℝ) + 1)) ?_
    filter_upwards [hKx, hpos] with n ⟨_, h⟩ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : (E n : ℝ) ≤ ((K + 1) * x n : ℕ) := by exact_mod_cast h.le
    push_cast at hc
    have h3 : 7 / 30 - 1 / (n : ℝ) = (7 / 30 * n - 1) / n := by field_simp
    rw [h3, show ((K : ℝ) + 1) * (x n / n) = ((K + 1) * x n) / n by ring]
    exact div_le_div_of_nonneg_right (by linarith [hEge n]) hn'.le
  have hK₅ : 5 ≤ K := by
    by_contra h
    have : (K : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp h)
    nlinarith
  have hK₂₁ : K ≤ 21 := by
    by_contra h
    have : (22 : ℝ) ≤ K := by exact_mod_cast not_le.mp h
    nlinarith
  -- Lines, their masses and their defects with the zero line.
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → Finset ℕ, F = fun n i => (B n).filter (w n · = H n i) :=
    ⟨_, rfl⟩
  have hFmem {n i y : ℕ} : y ∈ F n i ↔ y ∈ B n ∧ w n y = H n i := by
    rw [hFdef]
    exact Finset.mem_filter
  have hBcard : ∀ᶠ n in U, (B n).card ≤ 2 * n ∧ ∀ s ∈ B n + B n, s ≤ 2 * n := by
    filter_upwards [hB, hpos] with n hBn hn
    have hE : E n ≤ n := by
      have : (E n : ℝ) ≤ n := by linarith [hEle n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact_mod_cast this
    refine ⟨?_, fun s hs => ?_⟩
    · have hsub : B n ⊆ Finset.range (E n + 1) := fun y hy =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((hBn y).mp hy).1)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
      have := ((hBn y).mp hy).1
      have := ((hBn y').mp hy').1
      omega
  have hsumcard {n i j : ℕ} (h : (B n).card ≤ 2 * n ∧ ∀ s ∈ B n + B n, s ≤ 2 * n) :
      (F n i + F n j).card ≤ 2 * n + 1 := by
    have hsub : F n i + F n j ⊆ Finset.range (2 * n + 1) := by
      intro s hs
      obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.2 _ (Finset.add_mem_add
        (hFmem.mp hy).1 (hFmem.mp hy').1)))
    simpa using Finset.card_le_card hsub
  have hlinecard {n i : ℕ} : (F n i).card ≤ (B n).card := by
    apply Finset.card_le_card
    intro y hy
    exact (hFmem.mp hy).1
  choose u hu₀ hu₂ hu using fun i => Shared.boundedTendsto U
    (fun n => ((F n i).card : ℝ) / n) 0 2 (by
      filter_upwards [hBcard, hpos] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hc : ((F n i).card : ℝ) ≤ 2 * n := by exact_mod_cast hlinecard.trans h.1
      exact ⟨by positivity, (div_le_iff₀ hn').mpr hc⟩)
  choose δ hδlo hδhi hδ using fun i => Shared.boundedTendsto U
    (fun n => ((F n z + F n i).card : ℝ) / n - ((F n z).card : ℝ) / n - ((F n i).card : ℝ) / n)
      (-4) 4 (by
      filter_upwards [hBcard, hpos] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h₁ : ((F n z + F n i).card : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hsumcard h
      have h₂ : ((F n z).card : ℝ) ≤ 2 * n := by exact_mod_cast hlinecard.trans h.1
      have h₃ : ((F n i).card : ℝ) ≤ 2 * n := by exact_mod_cast hlinecard.trans h.1
      have e : ((F n z + F n i).card : ℝ) / n - ((F n z).card : ℝ) / n - ((F n i).card : ℝ) / n
          = (((F n z + F n i).card : ℝ) - (F n z).card - (F n i).card) / n := by ring
      rw [e, le_div_iff₀ hn', div_le_iff₀ hn']
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (F n z + F n i).card,
        Nat.cast_nonneg (α := ℝ) (F n z).card, Nat.cast_nonneg (α := ℝ) (F n i).card])
  have hocc' : ∀ᶠ n in U, ∀ i < q, (F n i).Nonempty := by
    filter_upwards [hmodel] with n ⟨_, _, _, hocc, _⟩ i hi
    obtain ⟨y, hy, hyi⟩ := hocc i hi
    exact ⟨y, hFmem.mpr ⟨hy, hyi⟩⟩
  have hzq : z < q := by omega
  have hδ₀ (i : ℕ) (hi : i < q) : 0 ≤ δ i := by
    have hneg : Tendsto (fun n : ℕ => -(1 / (n : ℝ))) U (𝓝 0) := by simpa using hinv.neg
    refine le_of_tendsto_of_tendsto hneg (hδ i) ?_
    filter_upwards [hocc'] with n hne
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne z hzq) (hne i hi)
    have hc : ((F n z).card : ℝ) + (F n i).card ≤ (F n z + F n i).card + 1 := by
      exact_mod_cast (by omega : (F n z).card + (F n i).card ≤ (F n z + F n i).card + 1)
    have e : ((F n z + F n i).card : ℝ) / n - ((F n z).card : ℝ) / n - ((F n i).card : ℝ) / n
        = (((F n z + F n i).card : ℝ) - (F n z).card - (F n i).card) / n := by ring
    rw [e, show -(1 / (n : ℝ)) = (-1) / n by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  -- The lines partition the prefix, so their masses add to `m`.
  have hmass : ∑ i ∈ Finset.range q, u i = m := by
    have hsum := tendsto_finsetSum (Finset.range q) fun i _ => hu i
    refine tendsto_nhds_unique (hsum.congr' ?_) hm
    filter_upwards [hmodel] with n ⟨_, hH, hcov, _⟩
    rw [← Finset.sum_div]
    congr 1
    have hBU : B n = (Finset.range q).biUnion (F n) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_range, hFmem]
      constructor
      · intro hy
        obtain ⟨i, hi, hyi⟩ := hcov y hy
        exact ⟨i, hi, hy, hyi⟩
      · rintro ⟨i, -, hy, -⟩
        exact hy
    rw [hBU, Finset.card_biUnion]
    · push_cast
      rfl
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro y hyi hyj
      exact hij (hH.injective ((hFmem.mp hyi).2.symm.trans (hFmem.mp hyj).2))
  -- The zero line.
  have hDz : Tendsto (fun n => ((F n z + F n z).card : ℝ) / n) U (𝓝 (2 * u z + δ z)) := by
    have h := (hδ z).add ((hu z).const_mul 2)
    rw [show δ z + 2 * u z = 2 * u z + δ z by ring] at h
    exact h.congr fun n => by ring
  have hEn (n : ℕ) : E n = ⌊(7 / 30 : ℝ) * n⌋₊ := by rw [hEdef]
  have hzl := fourth_zero_level D₀ (A := fun n => F n z) (x := x) (K := (K : ℝ))
    (by
      filter_upwards [hB, hx, hmodel, hKx] with n hBn ⟨hx0, hxS, hxmin⟩ ⟨_, _, _, _, hw0, hwx⟩
        ⟨hKxE, _⟩
      have hxE : x n ≤ E n := (Nat.le_mul_of_pos_left _ (by omega)).trans hKxE
      refine ⟨hFmem.mpr ⟨(hBn 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩, hw0⟩,
        hFmem.mpr ⟨(hBn _).mpr ⟨hxE, hxS⟩, hwx⟩, hx0, fun y hy => ?_⟩
      obtain ⟨hyE, hyS⟩ := (hBn y).mp (hFmem.mp hy).1
      refine ⟨hyS, hEn n ▸ hyE, ?_⟩
      rcases Nat.eq_zero_or_pos y with h | h
      · exact Or.inl h
      · exact Or.inr (hxmin y hyS h))
    hxa (hu z) hDz hK₂
  -- The monotone path rows.
  have hpathval (steps : List Bool) (hlen : steps.length = 2 * q - 2)
      (hcnt : steps.count true = q - 1) :
      ((cells 0 0 steps).map fun c => u c.1 + u c.2 +
        (if c.1 = z then δ c.2 else if c.2 = z then δ c.1 else 0)).sum ≤ 56 / 459 := by
    have hfalse : steps.count false = q - 1 := by
      have := List.count_false_add_count_true steps
      omega
    have hin (c : ℕ × ℕ) (hc : c ∈ cells 0 0 steps) : c.1 < q ∧ c.2 < q := by
      have := cells_le hc
      omega
    let ℓ : ℕ × ℕ → ℕ → ℝ := fun c n =>
      if c.1 = z then ((F n z + F n c.2).card : ℝ) / n
      else if c.2 = z then ((F n z + F n c.1).card : ℝ) / n
      else ((F n c.1).card : ℝ) / n + ((F n c.2).card : ℝ) / n - 1 / n
    have hℓ (c : ℕ × ℕ) (_ : c ∈ cells 0 0 steps) : Tendsto (ℓ c) U
        (𝓝 (u c.1 + u c.2 + (if c.1 = z then δ c.2 else if c.2 = z then δ c.1 else 0))) := by
      by_cases h₁ : c.1 = z
      · simp only [ℓ, h₁, ite_true]
        have h := ((hδ c.2).add (hu z)).add (hu c.2)
        rw [show δ c.2 + u z + u c.2 = u z + u c.2 + δ c.2 by ring] at h
        exact h.congr fun n => by ring
      · by_cases h₂ : c.2 = z
        · simp only [ℓ, h₁, h₂, ite_true, ite_false]
          have h := ((hδ c.1).add (hu z)).add (hu c.1)
          rw [show δ c.1 + u z + u c.1 = u c.1 + u z + δ c.1 by ring] at h
          exact h.congr fun n => by ring
        · simp only [ℓ, h₁, h₂, ite_false]
          have h := ((hu c.1).add (hu c.2)).sub hinv
          rw [sub_zero, ← add_zero (u c.1 + u c.2)] at h
          exact h
    refine le_trans ?_ hcap
    refine le_of_tendsto_of_tendsto (tendsto_list_sum _ hℓ) hD ?_
    filter_upwards [hmodel, hocc'] with n ⟨hw, hH, _⟩ hne
    have hcell : ∀ c ∈ cells 0 0 steps, ℓ c n ≤ ((F n c.1 + F n c.2).card : ℝ) / n := by
      intro c hc
      by_cases h₁ : c.1 = z
      · simp only [ℓ, h₁, ite_true, le_refl]
      · by_cases h₂ : c.2 = z
        · simp only [ℓ, h₁, h₂, ite_true, ite_false, add_comm (F n z), le_refl]
        · simp only [ℓ, h₁, h₂, ite_false]
          have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne c.1 (hin c hc).1)
            (hne c.2 (hin c hc).2)
          have hc' : ((F n c.1).card : ℝ) + (F n c.2).card - 1 ≤ (F n c.1 + F n c.2).card := by
            have : (F n c.1).card + (F n c.2).card ≤ (F n c.1 + F n c.2).card + 1 := by omega
            have : ((F n c.1).card : ℝ) + (F n c.2).card ≤ (F n c.1 + F n c.2).card + 1 := by
              exact_mod_cast this
            linarith
          rw [← add_div, ← sub_div]
          exact div_le_div_of_nonneg_right hc' (Nat.cast_nonneg n)
    calc
      ((cells 0 0 steps).map fun c => ℓ c n).sum
          ≤ ((cells 0 0 steps).map fun c => ((F n c.1 + F n c.2).card : ℝ) / n).sum :=
        List.sum_le_sum hcell
      _ = (((cells 0 0 steps).map fun c => (F n c.1 + F n c.2).card).sum : ℝ) / n :=
        list_sum_div_cast _ _ n
      _ ≤ ((B n + B n).card : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        have h₁ := path_card_le_sumsAbove hw hH (F := F n) (fun i y hy => hFmem.mp hy) steps 0 0
        have h₂ := sumsAbove_card_le (B n) (w n) (H n 0 + H n 0)
        exact_mod_cast h₁.trans h₂
  -- The extent rows.
  have hext (i : ℕ) (hi : i < q) (hiz : i ≠ z) :
      (K : ℝ) * u i ≤ (Certificates.Row0Planes.multiplicity q z K i : ℝ) * (u z + δ i) := by
    set v := if z < i then q - i else i + 1 with hv
    have hmul : Certificates.Row0Planes.multiplicity q z K i = ((K + 1) * v + v) / (v + 1) := by
      by_cases h : z < i
      · have hb : Nat.blt z i = true := Nat.blt_eq.mpr h
        simp only [Certificates.Row0Planes.multiplicity, hb, Bool.cond_true, hv, h, ite_true]
      · have hb : Nat.blt z i = false := by
          cases hb : Nat.blt z i
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) h
        simp only [Certificates.Row0Planes.multiplicity, hb, Bool.cond_false, hv, h, ite_false]
    have hfin : ∀ᶠ n in U, K * (F n i).card ≤
        Certificates.Row0Planes.multiplicity q z K i * ((F n z + F n i).card - (F n i).card) := by
      filter_upwards [hB, hx, hmodel, hKx] with n hBn ⟨hx0, hxS, _⟩ ⟨hw, hH, hcov, _, hw0, hwx⟩
        ⟨hKxE, hEK⟩
      have h0B : 0 ∈ B n := (hBn 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩
      have hclosed : ∀ s ∈ B n, ∀ t ∈ B n, s + t ≤ E n → s + t ∈ B n := fun s hs t ht hst =>
        (hBn _).mpr ⟨hst, (S n).add_mem ((hBn s).mp hs).2 ((hBn t).mp ht).2⟩
      have hA : ∀ y ∈ F n i, E n < (v + 1) * y ∧ y ≤ E n := by
        intro y hy
        obtain ⟨hyB, hyH⟩ := hFmem.mp hy
        refine ⟨?_, ((hBn y).mp hyB).1⟩
        by_contra hle
        push Not at hle
        by_cases h : z < i
        · have hup : w n 0 < w n y := by rw [hw0, hyH]; exact hH h
          have hcount := lines_above_of_le hw h0B hclosed hyB hup hle
          have hsub : ((B n).image (w n)).filter (w n y ≤ ·) ⊆
              (Finset.Ico i q).image (H n) := by
            intro r hr
            obtain ⟨hr, hyr⟩ := Finset.mem_filter.mp hr
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨j, hj, hjH⟩ := hcov y' hy'
            rw [hyH, hjH] at hyr
            exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hH.le_iff_le.mp hyr, hj⟩, hjH.symm⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Nat.card_Ico] at this
          simp only [hv, h, ite_true] at hcount
          omega
        · have hiz' : i < z := by omega
          have hup : -w n 0 < -w n y := by rw [hw0, hyH]; exact neg_lt_neg (hH hiz')
          have hcount := lines_above_of_le hw.neg h0B hclosed hyB hup hle
          have hsub : ((B n).image fun y => -w n y).filter (-w n y ≤ ·) ⊆
              (Finset.range (i + 1)).image fun j => -H n j := by
            intro r hr
            obtain ⟨hr, hyr⟩ := Finset.mem_filter.mp hr
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨j, hj, hjH⟩ := hcov y' hy'
            rw [hyH, hjH, neg_le_neg_iff] at hyr
            exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
              (Nat.lt_succ_of_le (hH.le_iff_le.mp hyr)), by rw [hjH]⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_range] at this
          simp only [hv, h, ite_false] at hcount
          omega
      have hZ : ∀ j ≤ K, j * x n ∈ F n z := by
        intro j hj
        have hchain : ∀ j' ≤ j, j' * x n ∈ B n := fun j' hj' =>
          (hBn _).mpr ⟨(Nat.mul_le_mul_right _ (hj'.trans hj)).trans hKxE,
            by simpa [smul_eq_mul] using (S n).nsmul_mem hxS j'⟩
        refine hFmem.mpr ⟨hchain j le_rfl, ?_⟩
        rw [freiman_multiple hw hchain, hwx, hw0, sub_self, mul_zero, add_zero]
      rw [hmul]
      exact extent_card hx0 hA hEK hZ
    have hHpos : (0 : ℝ) < Certificates.Row0Planes.multiplicity q z K i := by
      rw [hmul]
      have hv1 : 1 ≤ v := by rw [hv]; split_ifs <;> omega
      have : 1 ≤ ((K + 1) * v + v) / (v + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos v)]
        nlinarith
      exact_mod_cast this
    have hlim : Tendsto (fun n => ((F n z + F n i).card : ℝ) / n - ((F n i).card : ℝ) / n) U
        (𝓝 (u z + δ i)) := by
      have h := (hδ i).add (hu z)
      rw [add_comm] at h
      exact h.congr fun n => by ring
    refine le_of_tendsto_of_tendsto ((hu i).const_mul (K : ℝ))
      (hlim.const_mul (Certificates.Row0Planes.multiplicity q z K i : ℝ)) ?_
    filter_upwards [hfin, hocc'] with n h hne
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne z hzq) (hne i hi)
    have hz1 : 1 ≤ (F n z).card := Finset.card_pos.mpr (hne z hzq)
    have hle : (F n i).card ≤ (F n z + F n i).card := by omega
    have hc : ((K * (F n i).card : ℕ) : ℝ) ≤
        ((Certificates.Row0Planes.multiplicity q z K i *
          ((F n z + F n i).card - (F n i).card) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [hle] at hc
    rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
  -- The variables of the planar system and its rows.
  have hq₀ : 0 < q := by omega
  let X : ℝ → ℕ → ℝ := fun g j => if j < q then u j else if j < 2 * q then δ (j - q) else g
  have hXu (g : ℝ) {j : ℕ} (hj : j < q) : X g j = u j := by simp [X, hj]
  have hXδ (g : ℝ) {i : ℕ} (hi : i < q) : X g (q + i) = δ i := by
    simp [X, show ¬q + i < q by omega, show q + i < 2 * q by omega]
  have hXg (g : ℝ) : X g (2 * q) = g := by simp [X, show ¬2 * q < q by omega]
  have hRows (g : ℝ) (d : ℕ) (hlarge : d = 0 → u z ≤ δ z) (hvac : d ≠ 0 → g ≤ δ z)
      (hhost : d ≠ 0 → u z + g ≤ 7 / (30 * d)) (hgrowth : d = 32 → u z ≤ K * g)
      (hscale : d ≠ 0 → d ≠ 32 → 7 / (30 * ((K + 1) * d)) ≤ g)
      (hceil : d ≠ 0 → d ≠ 32 → ((rayCeiling d).val : ℝ) / (2 * d) ≤ g) :
      RowsHold q z K d (X g) := by
    have h56 : ((⟨56, 458⟩ : Certificates.NQ).val : ℝ) = 56 / 459 := by
      norm_num [Certificates.NQ.val, Certificates.NQ.den]
    have hofNat (k : ℕ) : ((Certificates.NQ.ofNat k).val : ℝ) = k := by
      rw [Certificates.NQ.val_ofNat]
      push_cast
      rfl
    have hofFrac (a b : ℕ) (hb : 0 < b) : ((Certificates.NQ.ofFrac a b).val : ℝ) = a / b := by
      rw [Certificates.NQ.val_ofFrac a hb]
      push_cast
      rfl
    have hform (ts : List (ℕ × Certificates.NQ)) (t : ℕ × Certificates.NQ) (y : ℕ → ℝ) :
        form (t :: ts) y = (t.2.val : ℝ) * y t.1 + form ts y := by
      simp [form]
    have hnil (y : ℕ → ℝ) : form [] y = 0 := by simp [form]
    have hbf {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun e => by
      subst e
      have := Nat.beq_refl a
      rw [h] at this
      exact Bool.false_ne_true this
    intro sp hok
    cases sp with
    | path bs =>
      simp only [Spec.ok, Bool.and_eq_true, Nat.beq_eq] at hok
      simp only [Spec.row, LinRow.Holds, form_flatMap, form_cellTerms, h56, hofNat,
        Nat.cast_zero, hnil, sub_zero]
      have hfalse : bs.count false = q - 1 := by
        have := List.count_false_add_count_true bs
        omega
      refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun c hc => ?_))
        (hpathval bs hok.1 hok.2)
      have := cells_le hc
      simp only [zero_add] at this
      have h₁ : c.1 < q := by omega
      have h₂ : c.2 < q := by omega
      rw [hXu g h₁, hXu g h₂]
      split_ifs <;> simp [hXδ g h₁, hXδ g h₂]
    | extent i =>
      simp [Spec.ok] at hok
      have hm := multiplicity_pos (z := z) (k := K) hok.1
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, hofFrac K _ hm, Nat.cast_one,
        Nat.cast_zero, one_mul, add_zero, sub_self]
      rw [hXu g hok.1, hXu g hzq, hXδ g hok.1]
      have hmR : (0 : ℝ) < multiplicity q z K i := by exact_mod_cast hm
      have := hext i hok.1 (hbf hok.2)
      rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ hmR]
      linarith
    | large =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_self]
      rw [hXu g hzq, hXδ g hzq]
      linarith [hlarge hok]
    | vacancy =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_self]
      rw [hXg, hXδ g hzq]
      linarith [hvac (hbf hok)]
    | host =>
      simp [Spec.ok] at hok
      have hd0 := hbf hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_zero, hofFrac 7 (30 * d) (by omega)]
      rw [hXu g hzq, hXg]
      push_cast
      linarith [hhost hd0]
    | growth =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_self]
      rw [hXu g hzq, hXg]
      linarith [hgrowth hok]
    | scale =>
      simp [Spec.ok] at hok
      have hd0 := hbf hok.1
      have hpos : 0 < 30 * ((K + 1) * d) := by positivity
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, zero_sub, hofFrac 7 _ hpos]
      rw [hXg]
      push_cast
      linarith [hscale hd0 (hbf hok.2)]
    | ceiling =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, zero_sub, Certificates.NQ.val_divNat]
      rw [hXg]
      push_cast
      linarith [hceil (hbf hok.1) (hbf hok.2)]
  -- The kernel-checked duals bound the mass strictly below `1/30`.
  have hfinal (g : ℝ) (d : ℕ) (hg : 0 ≤ g) (hd : d ∈ steps) (htwo : q = 2 → d ≠ 0)
      (hrows : RowsHold q z K d (X g)) : False := by
    have hnonneg : ∀ j < 2 * q + 1, 0 ≤ X g j := by
      intro j hj
      by_cases h₁ : j < q
      · rw [hXu g h₁]
        exact hu₀ j
      · by_cases h₂ : j < 2 * q
        · have h := hXδ g (show j - q < q by omega)
          rw [show q + (j - q) = j by omega] at h
          rw [h]
          exact hδ₀ _ (by omega)
        · rw [show j = 2 * q by omega, hXg]
          exact hg
    have h := fourth_rigid_planes hq₂ hq₅ hz hd htwo hK₅ hK₂₁ hnonneg hrows
    rw [Finset.sum_congr rfl fun j hj => hXu g (Finset.mem_range.mp hj), hmass] at h
    linarith
  rcases hzl with ⟨hlarge, hL⟩ | ⟨g, hg₀, hgD, ⟨d, hd, hhost, hscale, hceil⟩ | ⟨hhost, hgrowth⟩⟩
  · by_cases hq2 : q = 2
    · subst hq2
      obtain rfl : z = 0 := by omega
      refine fourth_two_lines D₀ (A := fun n => F n 0) (V := fun n => F n 1) (x := x)
        (by rw [hEdef] at hB; exact hB) hm hexcess hD hcap hK₅ ?_ hlarge
      filter_upwards [hB, hx, hmodel, hKx, hocc'] with n hBn ⟨hx0, hxS, _⟩
        ⟨hw, hH, hcov, _, hw0, hwx⟩ ⟨hKxE, _⟩ hne
      have h0B : 0 ∈ B n := (hBn 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩
      have hclosed : ∀ s ∈ B n, ∀ t ∈ B n, s + t ≤ E n → s + t ∈ B n := fun s hs t ht hst =>
        (hBn _).mpr ⟨hst, (S n).add_mem ((hBn s).mp hs).2 ((hBn t).mp ht).2⟩
      have hxB : x n ∈ B n :=
        (hBn _).mpr ⟨(Nat.le_mul_of_pos_left _ (by omega)).trans hKxE, hxS⟩
      rw [← hEn n]
      refine ⟨?_, ?_, ?_, hx0, hxS, fun j hj => ?_, hne 1 (by norm_num),
        fun y hy => ⟨?_, fun hyx => ?_⟩⟩
      · rw [Finset.disjoint_left]
        intro y hy₀ hy₁
        exact absurd (hH.injective ((hFmem.mp hy₀).2.symm.trans (hFmem.mp hy₁).2)) (by norm_num)
      · ext y
        simp only [Finset.mem_union, hFmem]
        constructor
        · rintro (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
        · intro hy
          obtain ⟨i, hi, hyi⟩ := hcov y hy
          interval_cases i
          · exact Or.inl ⟨hy, hyi⟩
          · exact Or.inr ⟨hy, hyi⟩
      · show (F n 0 + F n 0).card + (F n 0 + F n 1).card + (F n 1 + F n 1).card ≤ (B n + B n).card
        have h₁ := path_card_le_sumsAbove hw hH (F := F n) (fun i y hy => hFmem.mp hy)
          [true, false] 0 0
        have h₂ := sumsAbove_card_le (B n) (w n) (H n 0 + H n 0)
        have hc : (F n 1 + F n 0).card = (F n 0 + F n 1).card := by rw [add_comm]
        simp [Certificates.Row0Planes.cells] at h₁
        omega
      · have hchain : ∀ j' ≤ j, j' * x n ∈ B n := fun j' hj' =>
          (hBn _).mpr ⟨(Nat.mul_le_mul_right _ (hj'.trans hj)).trans hKxE,
            by simpa [smul_eq_mul] using (S n).nsmul_mem hxS j'⟩
        refine hFmem.mpr ⟨hchain j le_rfl, ?_⟩
        rw [freiman_multiple hw hchain, hwx, hw0, sub_self, mul_zero, add_zero]
      · obtain ⟨hyB, hyH⟩ := hFmem.mp hy
        by_contra hle
        push Not at hle
        have hup : w n 0 < w n y := by rw [hw0, hyH]; exact hH (by norm_num)
        have hcount := lines_above_of_le (v := 1) hw h0B hclosed hyB hup (by omega)
        have hsub : ((B n).image (w n)).filter (w n y ≤ ·) ⊆ {H n 1} := by
          intro r hr
          obtain ⟨hr, hyr⟩ := Finset.mem_filter.mp hr
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨j, hj, hjH⟩ := hcov y' hy'
          rw [hyH, hjH] at hyr
          rw [hjH, Finset.mem_singleton]
          interval_cases j
          · exact absurd (hH.le_iff_le.mp hyr) (by norm_num)
          · rfl
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      · obtain ⟨hyB, hyH⟩ := hFmem.mp hy
        refine hFmem.mpr ⟨hclosed _ hyB _ hxB hyx, ?_⟩
        have := hw (hclosed _ hyB _ hxB hyx) h0B hyB hxB (add_zero _)
        rw [hwx, hw0, hyH] at this
        linarith
    · exact hfinal 0 0 le_rfl (by decide) (fun h => absurd h hq2) (hRows 0 0
        (fun _ => by linarith) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd h (by norm_num)) (fun h => absurd rfl h) (fun h => absurd rfl h))
  · have key : ∀ d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ),
        d ∈ steps ∧ d ≠ 0 ∧ d ≠ 32 := by decide
    obtain ⟨hds, hd0, hd32⟩ := key d hd
    exact hfinal g d hg₀ hds (fun _ => hd0) (hRows g d (fun h => absurd h hd0)
      (fun _ => by linarith) (fun _ => hhost) (fun h => absurd h hd32) (fun _ _ => hscale)
      (fun _ _ => hceil))
  · exact hfinal g 32 hg₀ (by decide) (fun _ => by norm_num) (hRows g 32
      (fun h => absurd h (by norm_num)) (fun _ => by linarith) (fun _ => by push_cast; exact hhost)
      (fun _ => hgrowth) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h))

private theorem fourth_no_six_level_models {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {B : ℕ → Finset ℕ} {m D : ℝ} {e : ℕ}
    (hB : Tendsto (fun n => ((B n).card : ℝ) / n) l (𝓝 m))
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) l (𝓝 D))
    (hexcess : 1 / 30 ≤ m) (hcap : D ≤ 56 / 459)
    (hmodels : ∀ᶠ n in l, ∃ f : ℕ → ℚ, FreimanFunctionOn (B n) f ∧
      6 ≤ ((B n).image f).card ∧ ((B n).image f).card ≤ e) : False := by
  have he := (tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hl
  have hlim : 11 * m ≤ 3 * (D + 0) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hB)
      (tendsto_const_nhds.mul (hD.add he))
    filter_upwards [hmodels, hl (eventually_gt_atTop 0)] with n hmodel hn
    obtain ⟨f, hf, hsix, hfE⟩ := hmodel
    have hcard := doubled_card_of_six_levels hf hsix
    have hN : 11 * (B n).card ≤ 3 * ((B n + B n).card + 2 * e) := by omega
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hN) hpos.le
  linarith

/-- The exclusion of models with two through five levels completes rigidity at fixed order.
The six-or-more case uses the doubled cap and the fixed bound on the number of levels. -/
private theorem fourth_rigid_of_small_levels_excluded (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {B : ℕ → Finset ℕ} {m D : ℝ} {e : ℕ} [NeZero e]
    (hB : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 m))
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) U (𝓝 D))
    (hexcess : 1 / 30 ≤ m) (hcap : D ≤ 56 / 459) (hzero : ∀ᶠ n in U, 0 ∈ B n)
    (hsmall : ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      2 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card →
      6 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card) :
    ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (B n).image (fun z : ℕ => (z : ZMod e)), f r = f 0 := by
  classical
  by_contra h
  have hbad := Ultrafilter.eventually_not.mpr h
  apply fourth_no_six_level_models (l := U) hU hB hD hexcess hcap (e := e)
  filter_upwards [hbad, hzero, hsmall] with n hbad hnzero hnsmall
  push Not at hbad
  obtain ⟨f, hf, r, hr, hrne⟩ := hbad
  have htwo := level_count_ge_two hnzero ⟨r, hr, hrne⟩
  exact ⟨fun z => f (z : ZMod e), freimanFunctionOn_lift hf,
    hnsmall f hf htwo, level_count_le_order f⟩

/-- On the central scales every rational Freiman function on the prefix residues
is constant if a multiple of the minimum in the prefix returns to zero. -/
theorem fourth_zero_rigid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D₀ : FourthZeroData U S P a) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45) {e g : ℕ}
    [NeZero e] (hg : 0 < g)
    (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊) :
    ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image
        (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image (fun z : ℕ => (z : ZMod e)),
        f r = f 0 := by
  classical
  have hP := D₀.hP
  have hdiv := D₀.hd
  have hexcess := D₀.hm.ge
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Finset ℕ, B = fun n : ℕ => fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊ :=
    ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, x = fun n => leastPositive (S n) := ⟨_, rfl⟩
  suffices h : ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (B n).image (fun z : ℕ => (z : ZMod e)), f r = f 0 by
    rw [hBdef] at h
    exact h
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  -- Membership in the prefix, the minimum, the mass and the doubled mass.
  have hBmem (n y : ℕ) : y ∈ B n ↔ y ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ y ∈ S n := by
    rw [hBdef]
    simp only [fullPrefix, Finset.mem_insert, mem_positivePrefix]
    constructor
    · rintro (rfl | ⟨-, hyE, hyS⟩)
      · exact ⟨Nat.zero_le _, (S n).zero_mem⟩
      · exact ⟨hyE, hyS⟩
    · rintro ⟨hyE, hyS⟩
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hyE, hyS⟩
  have h0 (n : ℕ) : 0 ∈ B n := (hBmem n 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩
  have hm : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 (P (7 / 30))) := by
    have h := (hP.tendsto (7 / 30)).add hinv
    rw [add_zero] at h
    refine h.congr fun n => ?_
    have hcard : (B n).card = semigroupPrefixCard (S n) ⌊(7 / 30 : ℝ) * n⌋₊ + 1 := by
      rw [hBdef]
      simp only [fullPrefix]
      rw [Finset.card_insert_of_notMem (by simp [mem_positivePrefix])]
      rfl
    rw [hcard, prefixDensity]
    push_cast
    ring
  have hx : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ ∀ y ∈ S n, 0 < y → x n ≤ y := by
    filter_upwards [D₀.hS] with n ⟨_, hx₀⟩
    have hne : {y | 0 < y ∧ y ∈ S n}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [leastPositive, h] at hx₀
    have hmem := Nat.sInf_mem hne
    simp only [hxdef, leastPositive]
    exact ⟨hmem.1, hmem.2, fun y hyS hy => Nat.sInf_le ⟨hy, hyS⟩⟩
  have hxa : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := by rw [hxdef]; exact hP.scale
  obtain ⟨D, -, -, hD⟩ := Shared.boundedTendsto U (fun n => ((B n + B n).card : ℝ) / n) 0 3 (by
    filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hE : ⌊(7 / 30 : ℝ) * n⌋₊ ≤ n := by
      have : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) ≤ n := by
        linarith [Nat.floor_le (show (0 : ℝ) ≤ 7 / 30 * n by positivity)]
      exact_mod_cast this
    have hsub : B n + B n ⊆ Finset.range (2 * ⌊(7 / 30 : ℝ) * n⌋₊ + 1) := by
      intro s hs
      obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
      have := ((hBmem n y).mp hy).1
      have := ((hBmem n y').mp hy').1
      exact Finset.mem_range.mpr (by omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have h3 : (B n + B n).card ≤ 3 * n := by omega
    exact ⟨by positivity, (div_le_iff₀ hn').mpr (by exact_mod_cast h3)⟩)
  have hcap : D ≤ 56 / 459 :=
    (doubled_prefix_le hP (by subst hBdef; exact hD)).trans (doubled_cap hP hdiv (by linarith) ha₂)
  -- Two to five levels are excluded by the planar systems.
  have hsmall : ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      2 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card →
      6 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card := by
    by_contra hns
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → (ZMod e → ℚ) → Prop, Q = fun n f =>
        FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f ∧
        2 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card ∧
        ((B n).image (fun z : ℕ => f (z : ZMod e))).card ≤ 5 := ⟨_, rfl⟩
    have hbad : ∀ᶠ n in U, ∃ f, Q n f := by
      filter_upwards [Ultrafilter.eventually_not.mpr hns] with n h
      push Not at h
      obtain ⟨f, hf, h2, h6⟩ := h
      exact ⟨f, hQ ▸ ⟨hf, h2, by omega⟩⟩
    have hch (n : ℕ) : ∃ f, (∃ f', Q n f') → Q n f := by
      by_cases h : ∃ f', Q n f'
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using hch
    have hfQ : ∀ᶠ n in U, Q n (f n) := hbad.mono fun n h => hf n h
    rw [hQ] at hfQ
    let w : ℕ → ℕ → ℚ := fun n y => f n (y : ZMod e)
    obtain ⟨q, hq5, hq⟩ := Shared.boundedEventuallyConst U (fun n => ((B n).image (w n)).card) 5
      (hfQ.mono fun _ h => h.2.2)
    have hq2 : 2 ≤ q := by
      obtain ⟨n, h, hn⟩ := (hfQ.and hq).exists
      rw [← hn]
      exact h.2.1
    have hwx : ∀ᶠ n in U, w n (x n) = w n 0 := by
      filter_upwards [hfQ, hgx, hx] with n ⟨hfn, _⟩ ⟨hdvd, hgE⟩ ⟨_, hxS, _⟩
      have hxn : x n = leastPositive (S n) := by rw [hxdef]
      rw [← hxn] at hdvd hgE
      have hchain : ∀ j ≤ g, j * x n ∈ B n := fun j hj =>
        (hBmem n _).mpr ⟨(Nat.mul_le_mul_right _ hj).trans hgE,
          by simpa [smul_eq_mul] using (S n).nsmul_mem hxS j⟩
      simpa [w] using minimum_height_eq_zero hfn hg hdvd hchain
    -- A planar model with its zero line in the lower half is impossible.
    have key (v : ℕ → ℕ → ℚ) (hv : ∀ᶠ n in U, FreimanFunctionOn (B n) (v n) ∧
        ((B n).image (v n)).card = q ∧ v n (x n) = v n 0 ∧
        2 * (((B n).image (v n)).filter (· < v n 0)).card < q) : False := by
      obtain ⟨z, -, hz⟩ := Shared.boundedEventuallyConst U
        (fun n => (((B n).image (v n)).filter (· < v n 0)).card) q
        (hv.mono fun _ h => by omega)
      have hz2 : 2 * z < q := by
        obtain ⟨n, h, hn⟩ := (hv.and hz).exists
        rw [← hn]
        exact h.2.2.2
      have hH (n : ℕ) : ∃ H : ℕ → ℚ, ((B n).image (v n)).card = q → StrictMono H ∧
          (∀ r ∈ (B n).image (v n), ∃ i < q, H i = r) ∧
          (∀ i < q, H i ∈ (B n).image (v n)) ∧
          ∀ i < q, (((B n).image (v n)).filter (· < H i)).card = i := by
        by_cases h : ((B n).image (v n)).card = q
        · obtain ⟨H, hH⟩ := exists_level_enum _ h (by omega)
          exact ⟨H, fun _ => hH⟩
        · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
      choose H hHspec using hH
      refine fourth_rigid_planar D₀ ha₁ ha₂ (B := B) (x := x)
        (Eventually.of_forall hBmem) hx hxa hm hexcess hD hcap (q := q) (z := z) hq2 hq5 hz2
        (w := v) (H := H) ?_
      filter_upwards [hv, hz] with n ⟨hvF, hcard, hvx, _⟩ hzn
      obtain ⟨hmono, hcov, hocc, hidx⟩ := hHspec n hcard
      have hz0 : H n z = v n 0 := by
        obtain ⟨i, hi, hHi⟩ := hcov (v n 0) (Finset.mem_image_of_mem _ (h0 n))
        have hiz := hidx i hi
        rw [hHi, hzn] at hiz
        rw [hiz]
        exact hHi
      refine ⟨hvF, hmono, fun y hy => ?_, fun i hi => ?_, hz0.symm, hvx.trans hz0.symm⟩
      · obtain ⟨i, hi, hHi⟩ := hcov (v n y) (Finset.mem_image_of_mem _ hy)
        exact ⟨i, hi, hHi.symm⟩
      · obtain ⟨y, hy, hyH⟩ := Finset.mem_image.mp (hocc i hi)
        exact ⟨y, hy, hyH⟩
    by_cases hlow : ∀ᶠ n in U, 2 * (((B n).image (w n)).filter (· < w n 0)).card < q
    · refine key w ?_
      filter_upwards [hfQ, hq, hwx, hlow] with n ⟨hfn, _⟩ hqn hwxn hlown
      exact ⟨freimanFunctionOn_lift hfn, hqn, hwxn, hlown⟩
    · refine key (fun n y => -w n y) ?_
      filter_upwards [hfQ, hq, hwx, Ultrafilter.eventually_not.mpr hlow] with n ⟨hfn, _⟩ hqn hwxn
        hnot
      have himage : (B n).image (fun y => -w n y) = ((B n).image (w n)).image fun t => -t := by
        rw [Finset.image_image]
        rfl
      refine ⟨(freimanFunctionOn_lift hfn).neg, ?_, by simp only [hwxn], ?_⟩
      · rw [himage, Finset.card_image_of_injective _ neg_injective]
        exact hqn
      · rw [himage]
        rcases lower_half_or_reflect ((B n).image (w n)) (Finset.mem_image_of_mem _ (h0 n)) with
          h | h
        · exact absurd (hqn ▸ h) hnot
        · rw [← hqn]
          exact h
  exact fourth_rigid_of_small_levels_excluded U hP.le_atTop hm hD hexcess hcap
    (Eventually.of_forall h0) hsmall

end Erdos361.Reciprocal
