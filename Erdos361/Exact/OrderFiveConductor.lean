module

public import Erdos361.UpperBound.Rows.Row10.OrderFiveConductor
public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality in the order-five conductor bound -/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

open Row10 Certificates.T1Conductor

/-- Only the full zero class can attain the order-five mass bound. -/
private theorem order_five_word_equality {s : ℝ} {u : ℕ → ℝ} (hlo : 1 / 3 ≤ s) (hhi : s ≤ 17 / 36)
    (h : WordRows 5 4 s s u) (hm : 2 * s - 1 / 4 ≤ ∑ r ∈ Finset.range 5, u r) :
    u 0 = s := by
  have hsum : ∑ r ∈ Finset.range 5, u r = u 0 + u 1 + u 2 + u 3 := by
    norm_num [Finset.sum_range_succ, h.absent]
  rw [hsum] at hm
  have hsite := h.site 0
  have hmax2 : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
  have hmax3 : max 0 (3 * s - 1) = 3 * s - 1 := max_eq_right (by linarith)
  have hmax4 : max 0 (4 * s - 1) = 4 * s - 1 := max_eq_right (by linarith)
  have h2 : 2 * u 2 ≤ s - u 0 ∧ 2 * u 2 ≤ 3 * s - 1 := by
    by_cases hp : 0 < u 2
    · have hr := h.word [2, 2] (by simpa using hp) (by decide)
      norm_num at hr
      rw [hmax2] at hr
      constructor <;> linarith
    · constructor <;> linarith
  by_cases h1 : 0 < u 1 <;> by_cases h3 : 0 < u 3
  · have hr := (h.word [1, 3] (by simp [h1, h3]) (by decide)).2
    norm_num at hr
    rw [hmax2] at hr
    linarith [h2.2]
  · have hr := (h.word [1, 1, 1, 1] (by simpa using h1) (by decide)).2
    norm_num at hr
    rw [hmax4] at hr
    linarith [h2.1]
  · have hr := (h.word [3, 3, 3] (by simpa using h3) (by decide)).2
    norm_num at hr
    rw [hmax3] at hr
    linarith [h2.1]
  · linarith [h2.1]

/-- A conductor at the cutoff forces zero minimum and a full class of multiples. -/
theorem order_five_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (hlo : 1 / 3 ≤ s) (hhi : s ≤ 17 / 36)
    (hC : HasConductor U S 5 s) (hm : (2 * s - 1 / 4) / 5 ≤ P s) :
    a = 0 ∧ Tendsto (fun n : ℕ => ((multiplesInInterval ⌊s * n⌋₊ 5 \
      ((Finset.Icc 1 ⌊s * n⌋₊).filter (· ∈ S n))).card : ℝ) / n) U (𝓝 0) := by
  have ht := hC.labelTail
  have hs : 0 ≤ s := by linarith
  obtain ⟨t, ht0, htarget⟩ := exists_nonzero_conductor_target hP (by linarith) ht
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs 5
  have hrows := conductorProfileRows (by decide : 0 < 5) hP hL hs hs le_rfl (by linarith) htarget ht
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let q := Units.mk0 (t * (4 : ZMod 5)) (mul_ne_zero ht0 (by decide))
  have hq : (q : ZMod 5) * ((4 : ℕ) : ZMod 5) = t := by
    change t * 4 * 4 = t
    rw [mul_assoc, show (4 : ZMod 5) * 4 = 1 by decide, mul_one]
  have hzero : μ 0 = s := by
    have hz := order_five_word_equality hlo hhi (wordRows_of_relabeling hrows (by decide) q hq)
    rw [sum_relabeling, sum_labelMass hP.toIsProfile hL] at hz
    norm_num at hz
    exact hz (by linarith)
  constructor
  · have hb := labelMass_le_width (by decide : 0 < 5) hP hs hL 0
    have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
    rcases max_choice 0 (s - a) with h | h <;> linarith
  have hmass := hL.mass 0
  rw [hzero] at hmass
  have hright := (hmass.const_sub s).div_const 5
  rw [sub_self, zero_div] at hright
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hright
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
  let M := ⌊s * n⌋₊
  let A := (Finset.Icc 1 M).filter (· ∈ S n)
  let D := multiplesInInterval M 5
  let F := labelMembers (S n) M 5 0
  have hsub : F ⊆ D ∩ A := by
    intro x hx
    obtain ⟨hl, hu, hxS, hz⟩ := mem_labelMembers.mp hx
    have h := (ZMod.natCast_eq_zero_iff x 5).mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x / 5, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hl h) (by decide), Nat.div_le_div_right hu⟩,
      Nat.mul_div_cancel' h⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, hxS⟩⟩
  have hcount : 5 * (D \ A).card + 5 * F.card ≤ M := by
    have h := Finset.card_sdiff_add_card_inter D A
    have hD : D.card = M / 5 := multiplesInInterval_card _ (by decide)
    have := Finset.card_le_card hsub
    omega
  have hreal : 5 * ((D \ A).card : ℝ) + 5 * F.card ≤ s * n :=
    (show 5 * ((D \ A).card : ℝ) + 5 * F.card ≤ M by exact_mod_cast hcount).trans
      (Nat.floor_le (by positivity))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change ((D \ A).card : ℝ) / n ≤ (s - (5 : ℕ) * (F.card : ℝ) / n) / 5
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5), le_sub_iff_add_le, div_mul_eq_mul_div,
    ← add_div, div_le_iff₀ hn']
  push_cast
  linarith

end Erdos361.Reciprocal
