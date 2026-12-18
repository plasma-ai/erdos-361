module

public import Erdos361.UpperBound.Shared.Profile

/-! # Affine images of a profile interval -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem image_count {S : AddSubmonoid ℕ} {x j L R : ℕ} (hx : x ∈ S)
    (hj : 0 < j) (h : L ≤ R) :
    semigroupPrefixCard S R + semigroupPrefixCard S (j * L + x) ≤
      semigroupPrefixCard S (j * R + x) + semigroupPrefixCard S L := by
  classical
  have hcard : ((Finset.Ioc L R).filter (· ∈ S)).card ≤
      ((Finset.Ioc (j * L + x) (j * R + x)).filter (· ∈ S)).card := by
    refine Finset.card_le_card_of_injOn (fun y => j * y + x) ?_
      (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hj (Nat.add_right_cancel he))
    intro y hy
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hy
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hi
    have hjy : j * y ∈ S := by simpa only [smul_eq_mul] using S.nsmul_mem hs j
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hl hj) x,
        Nat.add_le_add_right (Nat.mul_le_mul_left j hr) x⟩, S.add_mem hjy hx⟩
  rw [Shared.semigroupPrefixCard_eq_add S h,
    Shared.semigroupPrefixCard_eq_add S (Nat.add_le_add_right (Nat.mul_le_mul_left j h) x)]
  omega

/-- An affine map with positive integral slope and a shift in the
semigroup preserves at least the mass of its source interval. -/
theorem seven_ramp_image {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a l r b : ℝ} {x : ℕ → ℕ} {j : ℕ} (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, x n ∈ S n) (hlim : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 b))
    (hj : 0 < j) (hl : 0 ≤ l) (hlr : l ≤ r) :
    P r - P l ≤ P (j * r + b) - P (j * l + b) := by
  let F (t : ℝ) (n : ℕ) := ⌊t * n⌋₊
  have himage (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n => (semigroupPrefixCard (S n) (j * F t n + x n) : ℝ) / n)
        U (𝓝 (P (j * t + b))) := by
    apply Shared.profileAlongCutoffs U S P hP.toIsProfile
    have hf : Tendsto (fun n => (F t n : ℝ) / n) U (𝓝 t) :=
      Shared.tendsto_div_of_abs_sub_le hP.le_atTop
        (Eventually.of_forall (Shared.abs_floor_sub_le ht))
    simpa only [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] using
      (hf.const_mul (j : ℝ)).add hlim
  rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add]
  apply le_of_tendsto_of_tendsto ((hP.tendsto r).add (himage l hl))
    ((himage r (hl.trans hlr)).add (hP.tendsto l))
  filter_upwards [hx] with n hn
  have hle : F l n ≤ F r n :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlr (Nat.cast_nonneg n))
  simp only [prefixDensity, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (image_count hn hj hle)) (Nat.cast_nonneg n)

end Erdos361.Reciprocal
