module

public import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Symmetric width of a label on an arithmetic progression -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Shared
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- If `h` copies of a residue reach the omitted target residue, the limiting
population of that residue in a symmetric strip about `1/h` is bounded by the
radius in units of the lattice step. The enclosing interval may have `o(n)` error. -/
theorem labelWidth_le_radius {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {d h : ℕ} (hd : 0 < d) (hh : 2 ≤ h) (r : ZMod d) {X : ℕ → Finset ℕ}
    {ρ μ : ℝ} (hρ : 0 ≤ ρ) {θ : ℕ → ℝ} (hl : l ≤ atTop)
    (homit : ∀ᶠ n in l, n ∉ S n) (hres : ∀ᶠ n : ℕ in l, (h : ZMod d) * r = n)
    (hX : ∀ᶠ n in l, ∀ z ∈ X n, z ∈ S n ∧ (z : ZMod d) = r ∧
      (1 / (h : ℝ) - ρ) * n - θ n ≤ z ∧ (z : ℝ) ≤ (1 / (h : ℝ) + ρ) * n + θ n)
    (hθ : Tendsto (fun n => θ n / n) l (𝓝 0))
    (hμ : Tendsto (fun n => ((X n).card : ℝ) / n) l (𝓝 μ)) : μ ≤ ρ / d := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : (0 : ℝ) < h := by linarith
  by_contra! hbad
  have hμ₀ : 0 < μ := lt_of_le_of_lt (div_nonneg hρ hd'.le) hbad
  let Y (n : ℕ) := (X n).image (· / d)
  let K := h * r.val
  let τ (n : ℕ) := (n - K) / d
  let lo : ℝ := (1 / (h : ℝ) - ρ) / d
  let hi : ℝ := (1 / (h : ℝ) + ρ) / d
  let margin (n : ℕ) := (θ n + r.val) / d
  have hrepr {z : ℕ} (hz : (z : ZMod d) = r) : d * (z / d) + r.val = z := by
    rw [← hz, ZMod.val_natCast]
    exact Nat.div_add_mod z d
  have hτrep : ∀ᶠ n in l, d * τ n + K = n := by
    filter_upwards [hres, hl (eventually_ge_atTop K)] with n hn hKn
    have hcast : (K : ZMod d) = n := by
      simpa [K, Nat.cast_mul, ZMod.natCast_zmod_val] using hn
    have hdiv := (Nat.modEq_iff_dvd' hKn).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast)
    dsimp [τ]
    rw [Nat.mul_div_cancel' hdiv, Nat.sub_add_cancel hKn]
  have hτ : Tendsto (fun n => (τ n : ℝ) / n) l (𝓝 (1 / (d : ℝ))) := by
    apply tendsto_div_of_abs_sub_le (K := K) hl
    filter_upwards [hτrep] with n hn
    have hcast : (d : ℝ) * τ n + K = n := by exact_mod_cast hn
    have hdiff : (τ n : ℝ) - n / d = - (K : ℝ) / d := by
      apply (eq_div_iff hd'.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hd'.ne']
      linarith
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [one_div_mul_eq_div, hdiff, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg K), abs_of_pos hd']
    exact (div_le_iff₀ hd').mpr (le_mul_of_one_le_right (Nat.cast_nonneg K) hd₁)
  have hmarg : Tendsto (fun n => margin n / n) l (𝓝 0) := by
    have h := (hθ.add ((tendsto_const_div_atTop_nhds_zero_nat (r.val : ℝ)).mono_left hl)).div_const (d : ℝ)
    simp only [add_zero, zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp [margin]
    ring
  have hcount : ∀ᶠ n in l, (Y n).card = (X n).card := by
    filter_upwards [hX] with n hn
    apply Finset.card_image_of_injOn
    intro z hz z' hz' heq
    exact (hrepr (hn z hz).2.1).symm.trans ((congrArg (fun q => d * q + r.val) heq).trans (hrepr (hn z' hz').2.1))
  have hne : ∀ᶠ n in l, (Y n).Nonempty := by
    filter_upwards [hμ.eventually (lt_mem_nhds hμ₀), hcount] with n hn hc
    apply Finset.card_pos.mp
    rw [hc]
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  have hbounds : ∀ᶠ n in l, (Y n).Nonempty ∧ ∀ z ∈ Y n,
      lo * n - margin n ≤ z ∧ (z : ℝ) ≤ hi * n + margin n := by
    filter_upwards [hX, hne] with n hn hy
    refine ⟨hy, ?_⟩
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hw' := hn w hw
    have hcast : (d : ℝ) * (w / d : ℕ) + r.val = w := by exact_mod_cast (hrepr hw'.2.1)
    dsimp [lo, hi, margin]
    rw [div_mul_eq_mul_div, ← sub_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd', le_div_iff₀ hd']
    constructor <;> linarith [hw'.2.2.1, hw'.2.2.2, Nat.cast_nonneg (α := ℝ) r.val]
  have hnot : ∀ᶠ n in l, τ n ∉ sumFinset (fun _ : Fin h => Y n) := by
    filter_upwards [hX, hτrep, homit] with n hn hτn hno
    intro hhit
    obtain ⟨f, hf, hsum⟩ := (mem_sumFinset_iff _ _).mp hhit
    choose z hz hzf using fun i => Finset.mem_image.mp (hf i)
    have hsumz : ∑ i, z i = d * ∑ i, f i + K := by
      dsimp [K]
      rw [Finset.mul_sum, show h * r.val = ∑ _ : Fin h, r.val by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← hzf i, hrepr (hn _ (hz i)).2.1]
    rw [hsum, hτn] at hsumz
    exact hno (hsumz ▸ (S n).sum_mem fun i _ => (hn _ (hz i)).1)
  have hlo : lo ≤ hi := div_le_div_of_nonneg_right (by linarith) hd'.le
  have hhiEq : (∑ _ : Fin h, hi) - 1 / (d : ℝ) = (h : ℝ) * (ρ / d) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hi]
    field_simp
    ring
  have hloEq : 1 / (d : ℝ) - ∑ _ : Fin h, lo = (h : ℝ) * (ρ / d) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lo]
    field_simp
    ring
  have hgap : hi - lo ≤ max ((∑ _ : Fin h, hi) - 1 / (d : ℝ)) (1 / (d : ℝ) - ∑ _ : Fin h, lo) := by
    rw [hhiEq, hloEq, max_self]
    have hhρ := mul_le_mul_of_nonneg_right hh' (div_nonneg hρ hd'.le)
    have heq : hi - lo = 2 * (ρ / (d : ℝ)) := by dsimp [hi, lo]; ring
    linarith
  have hcap := primeProjection l h (fun _ => Y) (fun _ => lo) (fun _ => hi) margin τ (1 / d)
    hl (by omega) (fun _ => hlo) hmarg (fun _ => hbounds) hτ hnot (fun _ => hgap)
  have hlim : μ ≤ ρ / d := by
    apply le_of_forall_pos_le_add
    intro ε hε
    refine le_of_tendsto hμ ?_
    filter_upwards [hcap ε hε, hcount] with n hn hcn
    rw [hhiEq, hloEq, max_self] at hn
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hn
    rw [hcn, mul_div_assoc] at hn
    have hε' := mul_le_mul_of_nonneg_right hh' hε.le
    apply le_of_mul_le_mul_left _ hh₀
    linarith
  exact hbad.not_ge hlim

end Erdos361.T6
