module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Exact.CriticalLimitBound
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering full intervals in the original avoiding set

A profile reaching the entire mass of the core leaves no positive
fraction of sites to discard. This works for a moving subinterval
as well as for one ending at the cutoff.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem final_interval_loss {A B : Finset ℕ} {u v M : ℕ} {S : AddSubmonoid ℕ}
    (hu : u ≤ v) (hv : v ≤ M) (hA : A ⊆ Icc 1 M)
    (hB : B ⊆ A ∧ ∀ x ∈ B, x ∈ S) :
    (Ioc u v \ A).card + B.card + semigroupPrefixCard S v + u ≤
      semigroupPrefixCard S M + v + semigroupPrefixCard S u := by
  classical
  let C := (Icc 1 M).filter (· ∈ S)
  let T := (Ioc u v).filter (· ∈ S)
  have hBC : B ⊆ C := fun x hx => mem_filter.mpr ⟨hA (hB.1 hx), hB.2 x hx⟩
  have hout : T \ A ⊆ C \ B := by
    intro x hx
    obtain ⟨h, h'⟩ := mem_sdiff.mp hx
    obtain ⟨hi, hs⟩ := mem_filter.mp h
    have := mem_Ioc.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), hs⟩, fun hb => h' (hB.1 hb)⟩
  have hle := card_le_card hout
  rw [card_sdiff_of_subset hBC] at hle
  have hsub : T ⊆ Ioc u v := filter_subset _ _
  have := card_le_card (inter_subset_inter hsub (Subset.refl A))
  have := card_le_card hBC
  have := card_sdiff_add_card_inter T A
  have ht := card_sdiff_add_card_inter (Ioc u v) A
  rw [Nat.card_Ioc] at ht
  have hs : semigroupPrefixCard S v = semigroupPrefixCard S u + T.card :=
    Shared.semigroupPrefixCard_eq_add S hu
  change _ ≤ C.card + _ + _
  omega

/-- A full interval of the limiting monoid has only sublinear loss in
the original competitive prefix. -/
theorem final_interval_transfer {U : Ultrafilter ℕ} {M u v : ℕ → ℕ}
    {A B : ℕ → Finset ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c l r m : ℝ}
    {f : ℕ → ℝ} (hP : StandingProfile U S P a) (hm : P c = m)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c))
    (hf : Tendsto f U (𝓝 m)) (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Icc 1 (M n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hu : Tendsto (fun n => (u n : ℝ) / n) U (𝓝 l))
    (hv : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 r))
    (hcut : ∀ᶠ n in U, u n ≤ v n ∧ v n ≤ M n) (hfull : P r - P l = r - l) :
    Tendsto (fun n => ((Ioc (u n) (v n) \ A n).card : ℝ) / n) U (𝓝 0) := by
  have hq := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hu
  have hr := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hv
  have hp := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hM
  have hlim := (((hp.sub hf).add hloss).add (hv.sub hu)).sub (hr.sub hq)
  rw [hm, hfull, sub_self, zero_add, zero_add, sub_self] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hsize, hA, hB, hcut, hP.le_atTop (eventually_gt_atTop 0)]
    with n hs ha hb hc hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Nat.cast_le (α := ℝ) |>.mpr (final_interval_loss hc.1 hc.2 ha hb)
  simp only [Nat.cast_add] at h
  rw [← mul_le_mul_iff_left₀ hn']
  simp only [add_mul, sub_mul, div_mul_cancel₀ _ hn'.ne']
  linarith only [h, (le_div_iff₀ hn').mp hs]

theorem final_ratio_limit {i j : ℕ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => ((i * n / j : ℕ) : ℝ) / n) atTop (𝓝 ((i : ℝ) / j)) := by
  apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
  refine Eventually.of_forall fun n => ?_
  have h := Shared.abs_floor_sub_le (show 0 ≤ (i : ℝ) / j by positivity) n
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div] at h
  rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  exact h

end Erdos361.Reciprocal
