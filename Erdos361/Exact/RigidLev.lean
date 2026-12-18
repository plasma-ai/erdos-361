module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.RigidLevFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limiting equality in Lev's growth bound

For a set of density at least the reciprocal threshold, the error in the
finite bound vanishes after division by the target. The gcd then equals one
and the normalized size, maximum and sumset size are forced.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A near-extremal positive set in the monoid has full limiting span and
triple growth on adjoining zero and taking two copies. -/
theorem rigid_lev {U : Ultrafilter ℕ} {k : ℕ} {S : ℕ → AddSubmonoid ℕ}
    {C : ℕ → Finset ℕ} {p : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hk : 2 ≤ k)
    (hp : 1 / ((k : ℝ) * (k + 1)) ≤ p)
    (hC : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 p))
    (hgood : ∀ᶠ n in U, (∀ j : ℕ, 0 < j → j ≤ k → j ∣ n) ∧ n ∉ S n ∧
      C n ⊆ Finset.Icc 1 (n / k) ∧ (∀ x ∈ C n, x ∈ S n) ∧ (C n).gcd id ≠ k + 1) :
    p = 1 / ((k : ℝ) * (k + 1)) ∧ (∀ᶠ n in U, (C n).gcd id = 1) ∧
    Tendsto (fun n => (((C n).sup id : ℕ) : ℝ) / n) U (𝓝 (1 / (k : ℝ))) ∧
    Tendsto (fun n => (((insert 0 (C n)) + (insert 0 (C n))).card : ℝ) / n)
      U (𝓝 (3 * p)) := by
  let q := 1 / ((k : ℝ) * (k + 1))
  let E (n : ℕ) := 4 * (k : ℝ) * (k + 1)^2 *
    max 0 (q - (((C n).card : ℝ) / n - 1 / n)) + k * (1 / (n : ℝ))
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq : 0 < q := by unfold q; positivity
  have hp0 : 0 < p := hq.trans_le hp
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hE : Tendsto E U (𝓝 0) := by
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := q)).sub (hC.sub hone))
    rw [sub_zero, max_eq_left (sub_nonpos.mpr hp)] at hmax
    simpa only [mul_zero, add_zero] using
      (hmax.const_mul (4 * (k : ℝ) * (k + 1)^2)).add (hone.const_mul (k : ℝ))
  have hdiv : 1 < (k : ℝ) * (k + 2) * p := by
    have hmul := (div_le_iff₀ (by positivity : 0 < (k : ℝ) * (k + 1))).mp hp
    linarith [mul_pos hk0 hp0]
  have hpos : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < (n : ℝ) := by
    filter_upwards [hU (eventually_gt_atTop 0)] with n hn
    exact_mod_cast hn
  -- Divide each of the finite bounds by n. The same normalized error works for all three.
  have hb : ∀ᶠ n in (U : Filter ℕ),
      1 ≤ (C n).gcd id ∧
      (((C n).gcd id : ℕ) : ℝ) * ((C n).card / (n : ℝ)) ≤ q + E n ∧
      |(((C n).sup id : ℕ) : ℝ) / n - 1 / (k : ℝ)| ≤ E n ∧
      ((C n).gcd id = 1 →
        |((insert 0 (C n) + insert 0 (C n)).card : ℝ) / n - 3 * q| ≤ 3 * E n) := by
    filter_upwards [hgood, hpos, hone.eventually_lt hC hp0,
      (hC.const_mul ((k : ℝ) * (k + 2))).eventually (lt_mem_nhds hdiv)] with n hg hn hs hd
    obtain ⟨hdvd, hmiss, hsub, hmem, hgcd⟩ := hg
    have hsize : 2 ≤ (C n).card := by
      have : 1 < (C n).card := by exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp hs
      omega
    have hdense : n < k * (k + 2) * (C n).card := by
      rw [← mul_div_assoc, lt_div_iff₀ hn, one_mul] at hd
      exact_mod_cast hd
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (C n).card by omega)
    have hgpos : 0 < (C n).gcd id := Nat.pos_of_ne_zero <| Finset.gcd_ne_zero_iff.mpr
      ⟨x, hx, Nat.ne_of_gt (Finset.mem_Icc.mp (hsub hx)).1⟩
    obtain ⟨h1, h2, h3⟩ := rigid_lev_finite hk hdvd hmiss hsub hmem hgcd hsize hdense
    have div_eq (a : ℝ) : (n : ℝ) / a / n = 1 / a := by
      rw [div_right_comm, div_self hn.ne']
    have ha (a : ℝ) : |a| / n = |a / n| := by rw [abs_div, abs_of_pos hn]
    have heq : (4 * (k : ℝ) * (k + 1)^2 * max 0 ((n : ℝ) / (k * ((k : ℝ) + 1)) -
        ((C n).card - (1 : ℝ))) + k) / n = E n := by
      rw [add_div, mul_div_assoc, ← max_div_div_right hn.le, zero_div, sub_div, div_eq,
        sub_div]
      unfold E q
      rw [← mul_div_assoc, mul_one]
    refine ⟨hgpos, ?_, ?_, fun h => ?_⟩
    · have hle := div_le_div_of_nonneg_right h1 hn.le
      rw [add_div, div_eq, heq, mul_div_assoc] at hle
      exact hle
    · have hle := div_le_div_of_nonneg_right h2 hn.le
      rw [heq, ha, sub_div, div_eq] at hle
      exact hle
    · have hle := div_le_div_of_nonneg_right (h3 h) hn.le
      rw [mul_div_assoc, heq, ha, sub_div, mul_div_assoc, div_eq] at hle
      exact hle
  have hub : Tendsto (fun n => q + E n) U (𝓝 q) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := q)).add hE
  have heq : p = q := by
    refine le_antisymm (le_of_tendsto_of_tendsto hC hub ?_) hp
    filter_upwards [hb] with n h
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.1)).trans h.2.1
  -- A gcd of at least two would make the first bound fail by a fixed margin.
  have hgcd : ∀ᶠ n in (U : Filter ℕ), (C n).gcd id = 1 := by
    filter_upwards [hb, hub.eventually_lt (hC.const_mul 2) (by linarith : q < 2 * p)] with n h hn
    have hg : (C n).gcd id < 2 := by
      by_contra! hge
      have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (C n).gcd id by exact_mod_cast hge)
        (show 0 ≤ ((C n).card : ℝ) / n by positivity)
      exact hn.not_ge (hh.trans h.2.1)
    exact le_antisymm (by omega) h.1
  refine ⟨heq, hgcd, ?_, ?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hE
    filter_upwards [hb] with n h
    rw [Real.dist_eq]
    exact h.2.2.1
  · rw [heq]
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
      (show Tendsto (fun n => 3 * E n) U (𝓝 0) by simpa using hE.const_mul 3)
    filter_upwards [hb, hgcd] with n h hg
    rw [Real.dist_eq]
    exact h.2.2.2 hg

end Erdos361.Reciprocal
