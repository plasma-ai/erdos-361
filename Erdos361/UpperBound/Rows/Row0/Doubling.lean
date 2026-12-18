module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.General.SaturatedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Rev

/-! # The doubled prefix and minimum-window saturation at the row-zero cutoff -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- A pair exceeding half a minimum period fills a half-support by the doubled cutoff. -/
theorem doubled_saturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 60060 ∣ n) (ha : 0 < a) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + a) (hcutoff : u + v ≤ 7 / 15 + 3 * a / 2)
    (hexcess : a / 2 < windowMass P a u + windowMass P a v) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ),
      0 < e ∧ Odd e ∧ b ≠ 0 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      Tendsto (fun n => θ n / n) U (𝓝 0) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ e ∣ leastPositive (S n) ∧
        ∀ z : ℕ, (z : ZMod e) ∈ C → (7 / 15 : ℝ) * n + θ n ≤ z → z ∈ S n := by
  let δ := windowMass P a u + windowMass P a v - a / 2
  have hδ : 0 < δ := sub_pos.mpr hexcess
  have heven : ∀ᶠ n : ℕ in U, Even n := hclass.mono fun _ hn =>
    even_iff_two_dvd.mpr ((show 2 ∣ 60060 by decide).trans hn)
  obtain ⟨e, b, A, B, _, _, θ, _, he, hodd, _, hb, hzero, hsub, hmiss, _, hcard,
    _, _, hθ, htail⟩ := saturatedWindowPair_profile hP heven (leastPositive_actualPeriod hP ha)
      hu huv hbudget (δ := δ) (by dsimp [δ]; ring) hδ
  refine ⟨e, b, A + B, θ, he, hodd, hb, ?_, hcard, hmiss, hθ, ?_⟩
  · simpa using Finset.add_mem_add hzero (hsub hzero)
  filter_upwards [htail] with n hn
  refine ⟨hn.1, hn.2.1.orderDvd, fun z hz hZ => hn.2.2 z hz ?_⟩
  have hcoef : u + v - 3 * a / 2 ≤ 7 / 15 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- The cap on the doubled cutoff when all eligible reversed windows obey the pair bound. -/
theorem doubled_unsaturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (ha' : a ≤ 2 / 45)
    (hpair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a →
      u + v ≤ 7 / 15 + 3 * a / 2 → windowMass P a u + windowMass P a v ≤ a / 2) :
    P (7 / 15) ≤ 4 / 33 := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 7 / 15 := ⟨_, rfl⟩
  rw [← ht]
  rw [← ht] at hpair
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊t / a⌋₊ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = t - K * a := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = max 0 (max ((r - a / 2) / 2) ((t + a / 2 + r - 1 / 2) / 2)) :=
    ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := by rw [ht]; norm_num
  have hKa : (K : ℝ) * a ≤ t := by
    apply (le_div_iff₀ ha).mp
    rw [hK]
    exact Nat.floor_le (div_nonneg ht₀ ha.le)
  have hKap : t < ((K : ℝ) + 1) * a := by
    apply (div_lt_iff₀ ha).mp
    rw [hK]
    exact Nat.lt_floor_add_one _
  have hr₀ : 0 ≤ r := by rw [hr]; linarith
  have hra : r ≤ a := by rw [hr]; linarith
  have hK₁₀ : 10 ≤ K := by
    rw [hK]
    apply (Nat.le_floor_iff (div_nonneg ht₀ ha.le)).mpr
    rw [le_div_iff₀ ha, ht]
    push_cast
    linarith
  have hd₀ : 0 ≤ d := hd ▸ le_max_left ..
  have hd₁ : (r - a / 2) / 2 ≤ d := hd ▸ (le_max_left ..).trans (le_max_right ..)
  have hd₂ : (t + a / 2 + r - 1 / 2) / 2 ≤ d := hd ▸ (le_max_right ..).trans (le_max_right ..)
  have hda : d ≤ r + a := by
    rw [hd]
    exact max_le (by linarith) (max_le (by linarith) (by rw [ht]; linarith))
  obtain ⟨T, hTdef⟩ : ∃ T : Fin K → ℝ, ∀ i, T i = t - d - (i.val : ℝ) * a := ⟨_, fun _ => rfl⟩
  have hT (i : Fin K) : 0 ≤ T i := by
    have hi : (i.val : ℝ) + 1 ≤ K := by
      exact_mod_cast (show i.val + 1 ≤ K by omega)
    have hmul := mul_le_mul_of_nonneg_right hi ha.le
    rw [add_mul, one_mul] at hmul
    rw [hTdef]
    linarith
  have hTsum (i : Fin K) : T i + T i.rev = t + r + a - 2 * d := by
    have hi : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = K := by
      exact_mod_cast (show i.rev.val + i.val + 1 = K by simp [Fin.rev]; omega)
    have hi' := congrArg (fun x : ℝ => x * a) hi
    simp only [add_mul, one_mul] at hi'
    rw [hTdef, hTdef, hr]
    linarith
  have hpairs (i : Fin K) : windowMass P a (T i) + windowMass P a (T i.rev) ≤ a / 2 := by
    have hs := hTsum i
    exact hpair _ _ (hT i) (hT i.rev) (by linarith) (by linarith)
  have hmass := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpairs i
  rw [Finset.sum_add_distrib] at hmass
  have hrev : (∑ i : Fin K, windowMass P a (T i.rev)) =
      ∑ i : Fin K, windowMass P a (T i) :=
    Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin K)) (fun i => windowMass P a (T i))
  rw [hrev] at hmass
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmass
  have htel := windowTelescoping hP (t - d) K (by rw [hr] at hra; linarith)
  rw [← Fin.sum_univ_eq_sum_range] at htel
  have hTsum' : (∑ i : Fin K, windowMass P a (T i)) =
      ∑ i : Fin K, windowMass P a (t - d - ((i : ℕ) : ℝ) * a) := by
    simp only [hTdef]
  rw [hTsum', ← htel] at hmass
  have hsite := Shared.profile_sub_le hP.toIsProfile (show t - d ≤ t by linarith)
  have hupper : 11 * (a + r) ≤ 2 * t := by
    have hkr := mul_le_mul_of_nonneg_left hra
      (show 0 ≤ (K : ℝ) - 1 by
        exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ K by omega)))
    have hK₁₁ : (11 : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast (show 11 ≤ K + 1 by omega)
    have hsum : (11 : ℝ) * (a + r) ≤ ((K : ℝ) + 1) * (a + r) :=
      mul_le_mul_of_nonneg_right hK₁₁ (add_nonneg ha.le hr₀)
    have htr : t = K * a + r := by rw [hr]; ring
    rw [htr]
    nlinarith only [hsum, hkr]
  have hdBound : (K : ℝ) * a / 4 + d ≤ 4 / 33 := by
    rw [hd, add_max, add_max]
    apply max_le (by rw [ht] at hKa; linarith)
    apply max_le
    · rw [hr] at hra ⊢
      rw [ht] at hKa ⊢
      linarith
    · rw [hr] at hupper ⊢
      rw [ht] at hupper ⊢
      linarith
  linarith

end Erdos361.Row0
