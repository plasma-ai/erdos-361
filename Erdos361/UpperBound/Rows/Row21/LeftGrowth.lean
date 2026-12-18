module

public import Erdos361.UpperBound.Rows.Row21.LeftShells
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The growth comparison for Row 21 -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row21

open Shared

/-- The short-prefix comparison after unbounded doubling in the bridge. -/
def BridgePrefix : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) →
    3 / 10 ≤ s → s ≤ 7 / 23 → (6 * s - 1) / 15 ≤ a → a ≤ s / 5 →
    bound s < P s → 7 * a / 8 + P (s - 4 * a) ≤ bound s

private theorem firstThree_profile {P : ℝ → ℝ} {a s c : ℝ} (hs₀ : 3 / 10 ≤ s) (hsc : s ≤ c)
    (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ 8 / 125) (hd : WindowPairCapUpTo P a c) :
    windowMass P a (s - a) ≤ a / 4 ∧
      P s ≤ a / 2 + windowMass P a (s - a) + P (s - 3 * a) := by
  have h02 := hd s (s - 2 * a) (by linarith) hsc (by linarith) (by linarith) (by linarith)
  have h11 := hd (s - a) (s - a) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨by linarith only [h11], ?_⟩
  unfold windowMass at h02 ⊢
  rw [show s - 2 * a - a = s - 3 * a by ring] at h02
  rw [show s - a - a = s - 2 * a by ring]
  linarith only [h02]

private theorem bridge_small_orders {e : ℕ} (he : 0 < e) (he₁₆ : e < 16) (heD : ¬ e ∣ 420) :
    e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13 := by
  interval_cases e <;> first | decide | (norm_num at heD)

private theorem bridge_composite_rank {U : Ultrafilter ℕ} {e : ℕ} {B : Finset (ZMod e)}
    (he : e = 8 ∨ e = 9) (hD : ∀ᶠ n in U, 420 ∣ n) (hB₀ : 0 ∈ B)
    (hmiss₂ : ∀ᶠ n : ℕ in U, (n : ZMod e) ∉ B + B)
    (hmiss₆ : ∀ᶠ n : ℕ in U, (n : ZMod e) ∉ 6 • B) : B.card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun r hr t ht => ?_
  have hz (u : ZMod e) (hu : u ∈ B) : u = 0 := by
    by_contra! hu₀
    obtain ⟨n, hn, hn₂, hn₆⟩ := (hD.and (hmiss₂.and hmiss₆)).exists
    have hsub : ({0, u} : Finset (ZMod e)) ⊆ B := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hB₀, hu⟩
    apply hn₆
    apply Finset.nsmul_subset_nsmul_left hsub
    rcases he with rfl | rfl
    · have h2 : ((2 * n : ℕ) : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        ((by decide : 8 ∣ 2 * 420).trans (mul_dvd_mul_left 2 hn))
      push_cast at h2
      exact Row3.eight_six u _ hu₀ h2 (fun h => hn₂ (Finset.add_subset_add hsub hsub h))
    · have h3 : ((3 * n : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
        ((by decide : 9 ∣ 3 * 420).trans (mul_dvd_mul_left 3 hn))
      push_cast at h3
      exact A1.nine u _ hu₀ h3
  exact (hz r hr).trans (hz t ht).symm

private theorem bridge_prime_rank {e : ℕ} [Fact (Nat.Prime e)] {B : Finset (ZMod e)}
    (he : e ≤ 13) (hB₀ : 0 ∈ B) {b : ZMod e} (hmiss : b ∉ 7 • B) : B.card ≤ 2 := by
  classical
  let _ : NeZero e := ⟨(Fact.out : Nat.Prime e).ne_zero⟩
  have hcd := cauchyDavenportMulti e 7 (fun _ => B) (by decide) fun _ => ⟨0, hB₀⟩
  rw [A1.sumFinset_const] at hcd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcd
  have hproper : 7 • B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => by
    apply hmiss
    rw [h]
    exact Finset.mem_univ b
  have hcard := Finset.card_lt_card hproper
  rw [Finset.card_univ, ZMod.card] at hcard
  omega

private theorem bridge_finite {e j : ℕ} {s a X Y p : ℝ} (hs₀ : 3 / 10 ≤ s)
    (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ s / 5) (he : 0 < e) (hj : 1 ≤ j)
    (horders : 16 ≤ e ∨ ((e = 8 ∨ e = 9) ∧ j ≤ 1) ∨ ((e = 11 ∨ e = 13) ∧ j ≤ 2))
    (hX : X ≤ a / 4) (hXY : X + Y ≤ a / 2)
    (hY : ((2 * j - 1 : ℕ) : ℝ) * a ≤ e * Y) (hp : p * e ≤ j * (s - 4 * a)) :
    a / 2 + X + p ≤ bound s := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hY' : (2 * (j : ℝ) - 1) * a ≤ e * Y := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hY
  have hw : 0 ≤ s - 4 * a := by linarith
  have hw' : 0 ≤ 2 * a - (s - 4 * a) := by linarith
  have hb : (2 / 11) * s ≤ bound s := by unfold bound; linarith
  rcases horders with hlarge | ⟨hsmall, hj'⟩ | ⟨hsmall, hj'⟩
  · let ρ := (j : ℝ) / e
    let η := (1 : ℝ) / e
    have hη : η ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hlarge)
    have hp' : p ≤ ρ * (s - 4 * a) := by
      rw [show ρ * (s - 4 * a) = (j * (s - 4 * a)) / e by dsimp [ρ]; ring]
      exact (le_div_iff₀ heR).mpr hp
    have hY'' : (2 * ρ - η) * a ≤ Y := by
      apply (mul_le_mul_iff_of_pos_right heR).mp
      dsimp [ρ, η]
      calc
        (2 * ((j : ℝ) / e) - 1 / e) * a * e = (2 * (j : ℝ) - 1) * a := by
          field_simp [heR.ne']
        _ ≤ _ := by simpa only [mul_comm Y] using hY'
    rcases le_total (2 * ρ - η) (1 / 4) with hside | hside
    · have hprod := mul_le_mul_of_nonneg_right (show ρ ≤ 5 / 32 by linarith) hw
      linarith only [hprod, hp', hX, ha₁, hs₀, hb]
    · have hprod := mul_le_mul_of_nonneg_right
        (show (1 / 4 + η) / 2 ≤ ρ by linarith) hw'
      have hηprod := mul_le_mul_of_nonneg_right hη hw
      nlinarith only [hprod, hηprod, hp', hXY, hY'', ha₁, hs₀, hb]
  · have hj' : j = 1 := by omega
    rcases hsmall with rfl | rfl <;> subst j <;> norm_num at hp <;>
      linarith only [hp, hX, ha₁, hs₀, hb]
  · rcases hsmall with rfl | rfl
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> norm_num at hp hY' <;>
        linarith only [hp, hX, hXY, hY', ha₁, hs₀, hb]
    · have hprod := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ 2 by exact_mod_cast hj') hw
      norm_num at hp
      linarith only [hp, hprod, hX, ha₁, hs₀, hb]

/-- The bridge uses the finite doubled quotients and the prefix bound in the growth branch. -/
theorem bridge_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a c : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 3 / 10 ≤ s)
    (hs₁ : s ≤ 43 / 140) (hsc : s ≤ c) (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ s / 5)
    (hd : WindowPairCapUpTo P a c) (hp : 7 * a / 8 + P (s - 4 * a) ≤ bound s) :
    P s ≤ bound s := by
  by_contra! hex
  have ha : 0 < a := by linarith
  obtain ⟨hX, hscore⟩ := firstThree_profile hs₀ hsc ha₀ (by linarith) hd
  let q := s - 3 * a
  have hqa : a ≤ q := by dsimp [q]; linarith
  have hqa₂ : a ≤ 2 * q := by dsimp [q]; linarith
  have hXY := hd (s - a) (2 * q) (by linarith) (by linarith) (by linarith)
    (by dsimp [q]; linarith) (by dsimp [q]; linarith)
  rcases Row3.doubled_dichotomy (q := q) hP ha hD (by linarith) (by dsimp [q]; linarith) with hgrow |
    ⟨e, B, he, heD, hB₀, hY, hPq, hmiss, htail, _, hrep⟩
  · have hq : windowMass P a q = P (s - 3 * a) - P (s - 4 * a) := by
      unfold windowMass
      dsimp [q]
      rw [show s - 3 * a - a = s - 4 * a by ring]
    linarith only [hX, hscore, hXY, hgrow, hq, hp, hex]
  have horders : 16 ≤ e ∨ ((e = 8 ∨ e = 9) ∧ B.card ≤ 1) ∨ ((e = 11 ∨ e = 13) ∧ B.card ≤ 2) := by
    rcases le_or_gt 16 e with h | h
    · exact Or.inl h
    rcases (bridge_small_orders he h heD) with h₈ | h₉ | h₁₁ | h₁₃
    · refine Or.inr (Or.inl ⟨Or.inl h₈, bridge_composite_rank (Or.inl h₈) hD hB₀ hmiss ?_⟩)
      have ht := Row3.nsmul_tail ha.le hqa₂ htail hrep 4 1 (by norm_num; dsimp [q]; linarith)
      filter_upwards [hP.omits, ht] with n hn ht hnB
      exact hn (ht n hnB (by simp))
    · refine Or.inr (Or.inl ⟨Or.inr h₉, bridge_composite_rank (Or.inr h₉) hD hB₀ hmiss ?_⟩)
      have ht := Row3.nsmul_tail ha.le hqa₂ htail hrep 4 1 (by norm_num; dsimp [q]; linarith)
      filter_upwards [hP.omits, ht] with n hn ht hnB
      exact hn (ht n hnB (by simp))
    · refine Or.inr (Or.inr ⟨Or.inl h₁₁, ?_⟩)
      subst e
      let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
      have ht := Row3.nsmul_tail ha.le hqa₂ htail hrep 5 1 (by norm_num; dsimp [q]; linarith)
      obtain ⟨n, hn, ht⟩ := (hP.omits.and ht).exists
      exact bridge_prime_rank (by decide) hB₀ fun h => hn (ht n h (by simp))
    · refine Or.inr (Or.inr ⟨Or.inr h₁₃, ?_⟩)
      subst e
      let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
      have ht := Row3.nsmul_tail ha.le hqa₂ htail hrep 5 1 (by norm_num; dsimp [q]; linarith)
      obtain ⟨n, hn, ht⟩ := (hP.omits.and ht).exists
      exact bridge_prime_rank (by decide) hB₀ fun h => hn (ht n h (by simp))
  have hPq := hPq q hqa le_rfl
  have hspan : q - a = s - 4 * a := by dsimp [q]; ring
  rw [hspan] at hPq
  exact hex.not_ge (hscore.trans (bridge_finite hs₀ ha₀ ha₁ he
    (Finset.card_pos.mpr ⟨0, hB₀⟩) horders hX hXY hY hPq))

/-- The bridge for the left side of Row 21. -/
theorem bridge (hdouble : DoubledGate (11 / 500)) (hprefix : BridgePrefix) {s : ℝ}
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 420 s (bound s) ((6 * s - 1) / 15) (s / 5) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ h => h.1
  have hd := hdouble U S P a s hP hclass (by linarith) (by linarith) hs₀ hs₁ hex
  have hp := hprefix U S P a s hP hD hs₀ hs₁ ha₀ ha₁ hex
  exact hex.not_ge (bridge_profile hP hD hs₀ (by linarith) hs₁ ha₀ ha₁ hd hp)

private theorem growth_rank_small : ∀ (e : Fin 44) (j : Fin 7),
    ¬ e.val ∣ 420 → e.val ≠ 13 → 8 * j.val ≤ e.val + 4 → 36 * j.val ≤ 5 * e.val := by
  decide +kernel

private theorem growth_rank {e j : ℕ} (heD : ¬ e ∣ 420) (he₁₃ : e ≠ 13) (hj : 8 * j ≤ e + 4) :
    36 * j ≤ 5 * e := by
  rcases lt_or_ge e 44 with he | he
  · exact growth_rank_small ⟨e, he⟩ ⟨j, by omega⟩ heD he₁₃ hj
  · omega

private theorem thirteen_growth_floor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a q : ℝ} {r : ZMod 13} (hP : StandingProfile U S P a) (hr : r ≠ 0)
    (hq : 0 ≤ q) (ha : 0 < a)
    (hmiss : ∀ᶠ n : ℕ in U, (n : ZMod 13) ∉ ({0, r} : Finset (ZMod 13)) + {0, r})
    (htail : ∀ H, 2 * q - a < H → ∀ᶠ n : ℕ in U, ∀ y : ℕ,
      (y : ZMod 13) ∈ ({0, r} : Finset (ZMod 13)) + {0, r} → H * n ≤ y → y ∈ S n) :
    ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 13) = r → ((1 - 2 * q) / 10) * n ≤ z := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hru : IsUnit r := isUnit_iff_ne_zero.mpr hr
  have hrr : r⁻¹ * r = 1 := ZMod.inv_mul_of_unit _ hru
  have ht := htail (2 * q) (by linarith)
  filter_upwards [hP.omits, hmiss, ht] with n hn hm ht z hz hzr
  by_contra! hlt
  let g := ((n : ZMod 13) * r⁻¹).val
  have hg : (g : ZMod 13) * r = n := by
    dsimp [g]
    rw [ZMod.natCast_zmod_val, mul_assoc, hrr, mul_one]
  have hg₀ : 3 ≤ g := by
    by_contra! hg₀
    rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with h | h | h
    · apply hm
      refine Finset.mem_add.mpr ⟨0, by simp, 0, by simp, ?_⟩
      rw [h] at hg
      simpa using hg
    · apply hm
      refine Finset.mem_add.mpr ⟨0, by simp, r, by simp, ?_⟩
      rw [h] at hg
      simpa using hg
    · apply hm
      refine Finset.mem_add.mpr ⟨r, by simp, r, by simp, ?_⟩
      rw [h] at hg
      simpa [two_mul] using hg
  have hg₁ : g < 13 := ZMod.val_lt _
  let k := g - 2
  have hk : k ≤ 10 := by dsimp [k]; omega
  have hk₀ : k + 2 = g := by dsimp [k]; omega
  have hrk : ((k * z : ℕ) : ZMod 13) + (r + r) = n := by
    calc
      _ = ((k : ZMod 13) + 2) * r := by push_cast; rw [hzr]; ring
      _ = _ := by
        have hk' : ((k + 2 : ℕ) : ZMod 13) = (k : ZMod 13) + 2 := by
          push_cast
          rfl
        rw [← hk', hk₀]
        exact hg
  have hR : ((k * z : ℕ) : ℝ) ≤ (1 - 2 * q) * n := by
    push_cast
    have hkR : (k : ℝ) ≤ 10 := by exact_mod_cast hk
    have hle := mul_le_mul_of_nonneg_right hkR (Nat.cast_nonneg (α := ℝ) z)
    linarith only [hle, hlt]
  have hkn : k * z ≤ n := by
    exact_mod_cast (hR.trans (by nlinarith only [mul_nonneg hq (Nat.cast_nonneg (α := ℝ) n)] :
      (1 - 2 * q) * n ≤ n))
  have hcmp := ht (n - k * z) (by
    rw [Nat.cast_sub hkn, ← hrk, add_sub_cancel_left]
    exact Finset.mem_add.mpr ⟨r, by simp, r, by simp, rfl⟩) (by rw [Nat.cast_sub hkn]; linarith only [hR])
  have hkz : k * z ∈ S n := by simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem hz k
  exact hn (by simpa only [Nat.sub_add_cancel hkn] using (S n).add_mem hcmp hkz)

private theorem thirteen_growth_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a q : ℝ} {r : ZMod 13} (hP : StandingProfile U S P a) (hr : r ≠ 0)
    (hqa : a ≤ q) (hq : 0 ≤ q)
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ℝ) ≤ q * n → (z : ZMod 13) ∈ ({0, r} : Finset (ZMod 13)))
    (hfloor : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 13) = r → ((1 - 2 * q) / 10) * n ≤ z) :
    P q * 13 ≤ q - a + max 0 (q - (1 - 2 * q) / 10) := by
  classical
  have h := A1.prefix_le_of_labels hP (fun n => ⌊q * n⌋₊)
    (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hq)))
    ({0, r} : Finset (ZMod 13)) (by
      filter_upwards [hlab] with n hn z hz _ hzT
      exact hn z hz ((Nat.cast_le.mpr hzT).trans (Nat.floor_le (by positivity))))
    (fun u n => if u = r then ((1 - 2 * q) / 10) * n else (leastPositive (S n) : ℝ))
    (fun u => if u = r then (1 - 2 * q) / 10 else a)
    (fun u => by
      by_cases hu : u = r
      · simp only [hu, ↓reduceIte]
        exact tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
      · simpa only [hu, ↓reduceIte] using hP.scale)
    (fun u => by
      by_cases hu : u = r
      · subst u
        filter_upwards [hfloor] with n hn z hz _ hzr
        simpa using hn z hz hzr
      · exact Eventually.of_forall fun n z hz hz₁ _ => by
          rw [ite_eq_right hu]
          exact_mod_cast (Nat.sInf_le ⟨hz₁, hz⟩ : leastPositive (S n) ≤ z))
  simpa [Finset.sum_insert, hr, Ne.symm hr, max_eq_right (sub_nonneg.mpr hqa)] using h

/-- In the growth strip the fourth window is the entire remaining prefix. -/
theorem growthStrip_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s c : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hsc : s ≤ c) (ha₀ : s / 5 ≤ a) (ha₈ : a ≤ 8 / 125)
    (ha₇ : a ≤ 8 * bound s / 7) (hd : WindowPairCapUpTo P a c) : P s ≤ bound s := by
  by_contra! hex
  have ha : 0 < a := by linarith
  obtain ⟨hX, hscore⟩ := firstThree_profile hs₀ hsc (by linarith) ha₈ hd
  let q := s - 3 * a
  have hqa : a ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := ha.le.trans hqa
  have hq₂ : 2 * q ≤ s - a := by dsimp [q]; linarith
  have hm := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)).1 hq₂
  have hz : windowMass P a q = P q := by
    have hz' := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (q - a)
      (by dsimp [q]; linarith)
    simp only [windowMass, hz', sub_zero]
  rcases Row3.doubled_dichotomy (q := q) hP ha hD hq (by dsimp [q]; linarith) with hgrow |
    ⟨e, B, he, heD, hB₀, hY, hPq, hmiss, htail, hlab, _⟩
  · rw [hz] at hgrow
    change P s ≤ a / 2 + windowMass P a (s - a) + P q at hscore
    linarith only [hscore, hX, hm, hgrow, ha₇, hex]
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hY' : (2 * (B.card : ℝ) - 1) * a ≤ e * windowMass P a (2 * q) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ 2 * B.card), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hY
  have hjR : (8 : ℝ) * B.card ≤ e + 4 := by
    apply (mul_le_mul_iff_of_pos_right ha).mp
    nlinarith only [hY', mul_le_mul_of_nonneg_left (hm.trans hX) heR.le]
  have hj' : 8 * B.card ≤ e + 4 := by exact_mod_cast hjR
  have hp := hPq q hqa le_rfl
  have hb : (3 / 4) * a + (5 / 36) * (s - 4 * a) ≤ bound s := by unfold bound; linarith
  have hspan : q - a = s - 4 * a := by dsimp [q]; ring
  have hwidth : 0 ≤ s - 4 * a := by linarith
  rw [hspan] at hp
  change P s ≤ a / 2 + windowMass P a (s - a) + P q at hscore
  by_cases he₁₃ : e = 13
  · subst e
    rcases (show B.card = 1 ∨ B.card = 2 by omega) with hj₁ | hj₂
    · rw [hj₁] at hp
      norm_num at hp
      unfold bound at hex
      linarith only [hscore, hp, hX, hwidth, hspan, hs₀, ha₈, hex]
    · obtain ⟨r, hr, rfl⟩ : ∃ r, r ≠ 0 ∧ B = {0, r} := by
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hj₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB₀
        rcases hB₀ with rfl | rfl
        · exact ⟨v, huv.symm, rfl⟩
        · exact ⟨u, huv, Finset.pair_comm _ _⟩
      have hf := thirteen_growth_floor hP hr hq ha hmiss htail
      have hp' := thirteen_growth_prefix hP hr hqa hq hlab hf
      rw [hspan] at hp'
      rcases le_total (q - (1 - 2 * q) / 10) 0 with h | h
      · rw [max_eq_left h] at hp'
        unfold bound at hex
        linarith only [hscore, hp', hX, hwidth, hspan, hs₀, ha₈, hex]
      · rw [max_eq_right h] at hp'
        unfold bound at hex
        dsimp [q] at hscore hp'
        linarith only [hscore, hp', hX, hs₀, ha₈, hex]
  · have hj'' : (36 : ℝ) * B.card ≤ 5 * e := by exact_mod_cast growth_rank heD he₁₃ hj'
    have hprod := mul_le_mul_of_nonneg_right hj'' hwidth
    have hp' : P q ≤ (5 / 36) * (s - 4 * a) :=
      (mul_le_mul_iff_of_pos_right heR).mp (by nlinarith only [hprod, hp])
    linarith only [hscore, hp', hX, hb, hex]

/-- The growth strip below the shifted donor range on the left. -/
theorem growthStrip (hdouble : DoubledGate (11 / 500)) {s : ℝ} (hs₀ : 3 / 10 ≤ s)
    (hs₁ : s ≤ 7 / 23) : ScaledPrefixBound 420 s (bound s) (s / 5)
      (min (8 / 125) (8 * bound s / 7)) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have ha₈ : a ≤ 8 / 125 := ha₁.trans (min_le_left _ _)
  have ha₇ : a ≤ 8 * bound s / 7 := ha₁.trans (min_le_right _ _)
  have hd := hdouble U S P a s hP hclass (by linarith) (by linarith) hs₀ hs₁ hex
  exact hex.not_ge (growthStrip_profile hP (hclass.mono fun _ h => h.1) hs₀ hs₁ ha₀ ha₈ ha₇ hd)

/-- Left of `7/23`, the middle scales are covered by the two shells, bridge, and high strips. -/
theorem middle (hdouble : DoubledGate (11 / 500)) (hprefix : BridgePrefix) {s : ℝ}
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 420 s (bound s) (33 / 800) (327 / 5000) := by
  refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
  rcases le_total a (1 / 23) with h | h
  · exact ⟨_, _, ha₀, h, mixedShell hdouble hs₀ hs₁⟩
  rcases le_total a ((6 * s - 1) / 15) with h' | h'
  · exact ⟨_, _, h, h', fourWindowShell hdouble hs₀ hs₁⟩
  rcases le_total a (s / 5) with h | h
  · exact ⟨_, _, h', h, bridge hdouble hprefix hs₀ hs₁⟩
  rcases le_total a (min (8 / 125) (8 * bound s / 7)) with h' | h'
  · exact ⟨_, _, h, h', growthStrip hdouble hs₀ hs₁⟩
  · exact ⟨_, _, h', ha₁, shiftedStrip hdouble hs₀ hs₁⟩

end Erdos361.Row21
