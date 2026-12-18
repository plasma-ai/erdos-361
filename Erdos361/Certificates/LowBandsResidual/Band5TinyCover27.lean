module

public import Erdos361.Certificates.LowBandsResidual.Band5TinyDeficits27
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open BandsScalar Through27Tiny

private theorem tiny27_variation (t a : ℝ) (steps : List (ℝ × ℝ)) :
    (steps.map fun p => (t-p.1+a)*p.2).sum =
      (steps.map fun p => (t-p.1)*p.2).sum + a*(steps.map Prod.snd).sum := by
  induction steps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The gains on disjoint mixed words close the tiny staircase for either top alternative. -/
theorem band5Through27_tiny_rows_lt (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hsmall : a ≤ 1/672) (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) (hmix : ScalarMixedRows 5 420 28 a mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i < bandBaseline 5 := by
  classical
  let M := ⌊T/a⌋₊
  have hT : 0 ≤ T := by rw [top_eq]; norm_num
  have hM : (M:ℝ)*a ≤ T := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hT ha.le))
  obtain ⟨bottom,steps,hbot,hsteps,hI,hV,hbound⟩ :=
    stairOK_sound profile5Through27_ok (band5Through27Stair fixed)
  let F := scalarStair bottom steps
  have hstart : real (band5Through27TinyBranch fixed).start = 1/672 := by
    norm_num [band5Through27TinyBranch, real, NQ.ofFrac, NQ.val, NQ.den]
  have hF : ∀ e, 0 < e → e ≤ 1/672 → ∀ z ∈ Set.Ioc (0:ℝ) T, density fixed (scalarArity e z) ≤ F z :=
    fun e he hhi => hbound e he (hstart ▸ hhi)
  have hrow (i : ℕ) (hi : i < M) : mass i ≤ a*F (height a i) := by
    have hi' : (i:ℝ) < M := by exact_mod_cast hi
    have ht : 0 < height a i := by
      dsimp only [height]
      linarith [mul_lt_mul_of_pos_right hi' ha]
    have ht' : height a i ≤ T := sub_le_self _ (by positivity)
    exact (scalarRowModel_le_density ha (profileOK_sound profile5Through27_ok).2.2 hm hi).trans
      (mul_le_mul_of_nonneg_left (hF _ ha hsmall _ ⟨ht,ht'⟩) ha.le)
  have hsave :
      pref (deficit a F mass) M =
        (∑ i ∈ Finset.range M, a*F (height a i)) - ∑ i ∈ Finset.range M, mass i := by
    unfold pref
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact max_eq_right (sub_nonneg.mpr (hrow i (Finset.mem_range.mp hi)))
  have hstair := sum_scalarStair_le ha hbot hM steps hsteps
  rw [tiny27_variation, ← add_assoc] at hstair
  rw [show profile5Through27.index = 5 from rfl] at hI
  change _ ≤ bandJoin 5*bottom + (steps.map fun p => (bandJoin 5-p.1)*p.2).sum +
    a*(steps.map Prod.snd).sum at hstair
  rw [hI,hV] at hstair
  have hcost : real (band5Through27TinyBranch fixed).integral + a*real (band5Through27TinyBranch fixed).variation -
      pref (deficit a F mass) M < bandBaseline 5 := by
    cases fixed
    · exact divergingDeficits ha hsmall hnn hm hmix hF
    · exact fixedDeficits ha hsmall hnn hm hmix hF
  change ∑ i ∈ Finset.range M, a*F (height a i) ≤ _ at hstair
  rw [hsave] at hcost
  linarith only [hstair,hcost]

end Erdos361.Certificates.LowBandsResidual
