module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Primes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hull rows

Let `y_n` be members of scale `Y` and `h ≥ 2`. The `h`-fold sums of members in `(lo n, hi n]`,
translated by `j y_n`, miss the target `n`. A prime just above the largest distance projects
them injectively, and Cauchy–Davenport bounds their number. So the shell `(lo, hi]` carries at
most `max(c - lo, hi - c)` with `c = (1 - j Y)/h`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T3

open Shared
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- The members of `S` in `(⌊lo n⌋, ⌊hi n⌋]`. -/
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

/-- **Hull rows.** For members `y_n` of scale `Y`, a count `h ≥ 2` and `j` with `j Y < 1`, the
shell `(lo, hi]` carries at most `max(c - lo, hi - c)` with `c = (1 - j Y)/h`: its `h`-fold sums
translated by `j y_n` miss the target. -/
theorem hull_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a lo hi Y : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile l S P a) (hy : ∀ᶠ n in l, y n ∈ S n)
    (hY : Tendsto (fun n => (y n : ℝ) / n) l (𝓝 Y)) (h j : ℕ) (hh : 2 ≤ h) (hcut : lo ≤ hi)
    (hjY : j * Y < 1) :
    P hi - P lo ≤ max ((1 - j * Y) / h - lo) (hi - (1 - j * Y) / h) := by
  classical
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith
  set c := (1 - j * Y) / h with hc
  have hcm : (h : ℝ) * c = 1 - j * Y := by rw [hc]; field_simp
  -- The radius `R = h max(c - lo, hi - c)` of the prime projection.
  obtain ⟨R, hRdef⟩ : ∃ R, max (h * hi - (1 - j * Y)) ((1 - j * Y) - h * lo) = R := ⟨_, rfl⟩
  have hR₁ := le_max_left (h * hi - (1 - j * Y)) ((1 - j * Y) - h * lo)
  have hR₂ := le_max_right (h * hi - (1 - j * Y)) ((1 - j * Y) - h * lo)
  rw [hRdef] at hR₁ hR₂
  have hRw : hi - lo ≤ R := by
    have : 2 * (hi - lo) ≤ h * (hi - lo) := mul_le_mul_of_nonneg_right hh' (by linarith)
    linarith
  by_contra! hbad
  have hm₁ := le_max_left (c - lo) (hi - c)
  have hm₂ := le_max_right (c - lo) (hi - c)
  have hmass : 0 < P hi - P lo := by linarith
  -- `R < h (P hi - P lo)`: each piece of the maximum is below it.
  have hgt : R < h * (P hi - P lo) := by
    have h₁ := mul_lt_mul_of_pos_left (hm₁.trans_lt hbad) hh0
    have h₂ := mul_lt_mul_of_pos_left (hm₂.trans_lt hbad) hh0
    rw [← hRdef]
    exact max_lt (by linarith) (by linarith)
  let F (n : ℕ) := bandSites (S n) n lo hi
  have hsites := bandSites_limit hP.toIsProfile hcut
  have hF : ∀ᶠ n in l, (F n).Nonempty ∧ ∀ z ∈ F n, lo * n - 0 ≤ (z : ℝ) ∧
      (z : ℝ) ≤ hi * n + 0 := by
    filter_upwards [hsites.eventually (lt_mem_nhds hmass)] with n hm
    refine ⟨Finset.card_pos.mp ?_, fun z hz => ?_⟩
    · by_contra! h
      have hc : (F n).card = 0 := by omega
      change 0 < ((F n).card : ℝ) / n at hm
      rw [hc, Nat.cast_zero, zero_div] at hm
      exact lt_irrefl _ hm
    · simpa using (bandSites_mem hz).2
  -- The target `n - j y_n`.
  have hl := hP.le_atTop
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hjy : Tendsto (fun n => ((j * y n : ℕ) : ℝ) / n) l (𝓝 (j * Y)) := by
    refine (hY.const_mul (j : ℝ)).congr fun n => ?_
    push_cast
    ring
  have hle : ∀ᶠ n in l, j * y n ≤ n := by
    filter_upwards [hjy.eventually (gt_mem_nhds hjY), hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn', one_mul] at hn
    exact_mod_cast hn.le
  have hτ : Tendsto (fun n => ((n - j * y n : ℕ) : ℝ) / n) l (𝓝 (1 - j * Y)) := by
    refine (hone.sub hjy).congr' ?_
    filter_upwards [hle] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have homit : ∀ᶠ n in l, n - j * y n ∉ sumFinset (fun _ : Fin h => F n) := by
    filter_upwards [hP.omits, hy, hle] with n hn hyn hjn
    intro hhit
    obtain ⟨f, hf, hfs⟩ := (mem_sumFinset_iff _ _).mp hhit
    have hsum : (∑ i, f i) ∈ S n := (S n).sum_mem fun i _ => (bandSites_mem (hf i)).1
    have hjmem : j * y n ∈ S n := by
      simpa using (S n).nsmul_mem hyn j
    rw [hfs] at hsum
    have := (S n).add_mem hsum hjmem
    rw [Nat.sub_add_cancel hjn] at this
    exact hn this
  have hsumhi : ∑ _ : Fin h, hi = h * hi := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsumlo : ∑ _ : Fin h, lo = h * lo := by simp [Finset.sum_const, nsmul_eq_mul]
  let ε := (h * (P hi - P lo) - R) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hcap := primeProjection l h (fun _ n => F n) (fun _ => lo) (fun _ => hi) (fun _ => 0)
    (fun n => n - j * y n) (1 - j * Y) hl (by omega) (fun _ => hcut) (by simp) (fun _ => hF) hτ
    homit (fun _ => by
      show hi - lo ≤ max (∑ _ : Fin h, hi - (1 - j * Y)) ((1 - j * Y) - ∑ _ : Fin h, lo)
      rw [hsumhi, hsumlo, hRdef]
      exact hRw) ε hε
  have hcap' : ∀ᶠ n in l, h * ((F n).card / (n : ℝ)) ≤ R + ε := by
    filter_upwards [hcap] with n hn
    have hn' : (∑ _ : Fin h, ((F n).card : ℝ)) / n ≤
        max (∑ _ : Fin h, hi - (1 - j * Y)) ((1 - j * Y) - ∑ _ : Fin h, lo) + ε := hn
    rw [hsumhi, hsumlo, hRdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_assoc] at hn'
    exact hn'
  have hFinal : h * (P hi - P lo) ≤ R + ε :=
    le_of_tendsto_of_tendsto (hsites.const_mul (h : ℝ)) tendsto_const_nhds hcap'
  dsimp [ε] at hFinal
  linarith

end Erdos361.T3
