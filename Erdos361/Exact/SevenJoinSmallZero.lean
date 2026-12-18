module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Residue density on the order-seven ramp with zero minimum scale

At most three elevenths of the residues at the cutoff cannot
supply the required growth above one fifth. Full windows obey the
same cap, and the remaining partial window has vanishing width.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem seven_join_window_cap {S : AddSubmonoid ℕ} {y G T : ℕ}
    (hy : y ∈ S) (hy₀ : 0 < y) (hGT : G ≤ T)
    (hcap : ((rowResidues S y T).card : ℝ) ≤ 3 * (y : ℝ) / 11) :
    (semigroupPrefixCard S T : ℝ) ≤
      semigroupPrefixCard S G + (y : ℝ) + (3 / 11) * ((T : ℝ) - G) := by
  let k := (T - G) / y
  have hw : k * y ≤ T - G := Nat.div_mul_le_self _ _
  have hrem : T - G < k * y + y := by
    have h := Nat.lt_mul_div_succ (T - G) hy₀
    rwa [Nat.mul_succ, Nat.mul_comm y] at h
  have hrow (u : ℕ) (hu : u ≤ T) : ((rowResidues S y u).card : ℝ) ≤ 3 * (y : ℝ) / 11 :=
    (Nat.cast_le.mpr (Finset.card_le_card (rowResidues_mono S y hu))).trans hcap
  have h := Row2.finite_reverse (T := T) (k := k) (rate := 6 / 11) hy hy₀ (by omega)
    (fun i _ => by
      linarith only [hrow _ (Nat.sub_le T (i * y)), hrow _ (Nat.sub_le T ((k - 1 - i) * y))])
  have hleft : semigroupPrefixCard S (T - k * y) ≤ semigroupPrefixCard S G + y := by
    apply (Shared.semigroupPrefixCard_le_add S (by omega : G ≤ T - k * y)).trans
    omega
  have hleft' : (semigroupPrefixCard S (T - k * y) : ℝ) ≤ semigroupPrefixCard S G + (y : ℝ) :=
    by exact_mod_cast hleft
  have hw' : ((k * y : ℕ) : ℝ) + G ≤ T := by
    exact_mod_cast (show k * y + G ≤ T by omega)
  linarith only [h, hleft', hw']

/-- A competitive profile of scale zero has more than three
elevenths of the residues in its final row. -/
theorem seven_join_small_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs : 1 / 5 < s) (hm : (2 * s - 1 / 6) / 7 ≤ P s) (ha : a = 0) :
    ∀ᶠ n : ℕ in U, 3 * (leastPositive (S n) : ℝ) / 11 <
      (rowResidues (S n) (leastPositive (S n)) ⌊s * n⌋₊).card := by
  subst a
  have hbound := (Row15.scaled_all (le_refl (1 / 5 : ℝ)) (by norm_num)).profile_le hP hd
    le_rfl (by norm_num)
  let T (n : ℕ) := ⌊s * n⌋₊
  let G (n : ℕ) := ⌊(1 / 5 : ℝ) * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hG : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 (1 / 5)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  have hup := ((hP.tendsto (1 / 5)).add hP.scale).add ((hT.sub hG).const_mul (3 / 11 : ℝ))
  have hgap := (hP.tendsto s).sub hup
  have hpos : 0 < P s - (P (1 / 5) + 0 + 3 / 11 * (s - 1 / 5)) := by
    linarith only [hm, hbound, hs]
  filter_upwards [hd, hgap.eventually (lt_mem_nhds hpos)] with n hn h
  by_contra! hcap
  have hGT : G n ≤ T n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hs.le
      (Nat.cast_nonneg n))
  have hfinite := seven_join_window_cap (Row2.leastPositive_mem hn.2) hn.2 hGT hcap
  apply (sub_pos.mp h).not_ge
  unfold prefixDensity
  rw [← sub_div, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hfinite (Nat.cast_nonneg n)

end Erdos361.Reciprocal
