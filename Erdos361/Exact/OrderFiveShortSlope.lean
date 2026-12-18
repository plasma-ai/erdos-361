module

public import Erdos361.Certificates.Residues.Sound
public import Erdos361.UpperBound.Rows.Row10.ShortResidues
import all Erdos361.UpperBound.Rows.Row10.Middle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality in the short-prefix residue bound

Keep the first scales and the deficit of the zero class fixed. Moving
the cutoff by t lets us add t to each positive mass. The certificate
bounds these perturbed data for both signs of t. Equality therefore
forces the number of positive classes to be exactly two fifths of
the order. Order four has a varying ceiling and is treated separately.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row10 Certificates.Residues

private theorem order_five_shift {d : ℕ} [NeZero d] {b : ZMod d} {c C m t : ℝ}
    {u z : ZMod d → ℝ} (h : ShortResidueData d c C m b u z) (hzero : 0 < u 0)
    (hc : 0 < c + t) (ht : ∀ i, 0 < u i → 0 < u i + t) :
    ∃ v w, ShortResidueData d (c + t) C
      ((d * m + ((Finset.univ.filter fun i => 0 < u i).card : ℝ) * t) / d) b v w := by
  let v (i : ZMod d) := u i + if 0 < u i then t else 0
  let w (i : ZMod d) := if 0 < u i then z i else 0
  have hv (i : ZMod d) : 0 < v i ↔ 0 < u i := by
    by_cases hi : 0 < u i
    · simp [v, hi, ht i hi]
    · simp [v, hi]
  refine ⟨v, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (h.mass_nonneg i).eq_or_lt.elim (fun he => by simp [v, ← he])
      (fun he => ((hv i).mpr he).le)
  · intro i
    unfold w
    split
    · exact h.first_nonneg i
    · exact le_rfl
  · intro i
    by_cases hi : 0 < u i
    · simp only [v, w, hi, ite_true]
      linarith only [h.packing i]
    · have hz := le_antisymm (le_of_not_gt hi) (h.mass_nonneg i)
      simpa only [v, w, hz, lt_self_iff_false, ite_false, zero_add] using hc.le
  · rw [mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne d : d ≠ 0)), h.total]
    unfold v
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · simp [v, h.target_absent]
  · exact fun i j hi hj => h.pairs_miss i j ((hv i).mp hi) ((hv j).mp hj)
  · intro rs hr hs
    have hp (i : ZMod d) (hi : i ∈ rs) := (hv i).mp (hr i hi)
    have hw : rs.map w = rs.map z := List.map_congr_left fun i hi => ite_eq_left (hp i hi)
    rw [hw, show c + t - v 0 = c - u 0 by simp only [v, hzero, ite_true]; ring]
    exact h.word_bounds rs hp hs

/-- At order four the even nonzero target is two, and neither odd
class can occur since doubling would give that target. -/
private theorem order_five_short_four {c : ℝ} {u z : ZMod 4 → ℝ}
    (h : ShortResidueData 4 c (shortCeiling c 4) (ramp c) 2 u z) (hl : 3 / 8 < c) :
    False := by
  have he : (∑ i, u i) = u 0 := by
    refine Finset.sum_eq_single 0 ?_ (by simp)
    intro i _ hi
    by_cases hit : i = 2
    · exact hit ▸ h.target_absent
    have hd : i + i = 2 := by fin_cases i <;> first | decide | contradiction
    exact le_antisymm (le_of_not_gt fun hu => h.pairs_miss i i hu hu hd) (h.mass_nonneg i)
  have ht := h.total
  rw [he] at ht
  norm_num [ramp] at ht
  linarith [h.packing 0, h.first_nonneg 0]

/-- Apart from four, a fixed ceiling leaves only multiples of five. -/
theorem order_five_short_orders {d r : ℕ} [NeZero d] {c : ℝ} {u z : ZMod d → ℝ}
    (h : ShortResidueData d c (shortCeiling c d) (ramp c) (r : ZMod d) u z)
    (hzero : 0 < u 0) (hd4 : 4 ≤ d) (hd12 : d < 12) (hd6 : ¬ d ∣ 6)
    (hr0 : 0 < r) (hrd : r < d) (hr6 : d.gcd 6 ∣ r)
    (hl : 3 / 8 < c) (hu : c < 9 / 22) (h10 : 10 ≤ d → 2 / 5 < c) :
    d = 5 ∨ d = 10 := by
  by_cases h4 : d = 4
  · subst d
    rw [show Nat.gcd 4 6 = 2 by decide] at hr6
    obtain rfl : r = 2 := by omega
    rw [Nat.cast_ofNat] at h
    exact (order_five_short_four h hl).elim
  let k := (Finset.univ.filter fun i => 0 < u i).card
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < u i → 0 < u i + t := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < u i
    · filter_upwards [lt_mem_nhds (neg_neg_of_pos hi)] with t ht
      intro _
      linarith
    · exact Eventually.of_forall fun _ h => (hi h).elim
  have hten : ∀ᶠ t : ℝ in 𝓝 0, 10 ≤ d → 2 / 5 < c + t := by
    by_cases hd : 10 ≤ d
    · filter_upwards [lt_mem_nhds (show 2 / 5 - c < 0 by linarith [h10 hd])] with t ht
      intro _
      linarith
    · exact Eventually.of_forall fun _ h => (hd h).elim
  have hcap : ∀ᶠ t : ℝ in 𝓝 0, (5 * (k : ℝ) - 2 * d) * t ≤ 0 := by
    filter_upwards [hpos, hten, lt_mem_nhds (show 3 / 8 - c < 0 by linarith),
      gt_mem_nhds (show 0 < 9 / 22 - c by linarith)] with t ht ht' hlo hhi
    obtain ⟨v, w, hh⟩ := order_five_shift h hzero (by linarith : 0 < c + t) ht
    rw [show shortCeiling c d = shortCeiling (c + t) d by simp [shortCeiling, h4]] at hh
    have hb := bound_short_residue_profile hh hd4 hd12 hd6 hr0 hrd hr6 (by linarith)
      (by linarith) (fun _ => by linarith) ht'
    have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hh' : d * ramp c + (k : ℝ) * t ≤ ramp (c + t) * d := (div_le_iff₀ hd).mp hb
    unfold ramp at hh'
    linarith only [hh']
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hcap
  have hp := hb (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hm := hb (y := -(ε / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
    linarith)
  have he : 5 * (k : ℝ) - 2 * d = 0 := by
    apply (mul_eq_zero.mp (show (5 * (k : ℝ) - 2 * d) * (ε / 2) = 0 by linarith)).resolve_right
    linarith
  have : 5 * k = 2 * d := by exact_mod_cast sub_eq_zero.mp he
  omega

end Erdos361.Reciprocal
