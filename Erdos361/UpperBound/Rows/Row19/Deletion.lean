module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removing a vanishing least element in row 19

This repeats the deletion of row 13 and also records that the deleted submonoids lie inside
the originals, so tails found after deletion hold before it. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row19

/-- Keep zero and the members strictly above the deletion threshold. -/
private def deleteInitial (S : AddSubmonoid ℕ) (M : ℕ) : AddSubmonoid ℕ where
  carrier := {z | z ∈ S ∧ (z = 0 ∨ M < z)}
  zero_mem' := ⟨S.zero_mem, Or.inl rfl⟩
  add_mem' := by
    rintro x y ⟨hx, rfl | hxM⟩ ⟨hy, hyM⟩
    · simpa using ⟨hy, hyM⟩
    · exact ⟨S.add_mem hx hy, Or.inr (hxM.trans_le (Nat.le_add_right _ _))⟩

/-- Deleting the first `M` positive sites loses at most `M` members. -/
private theorem semigroupPrefixCard_le_deleteInitial_add (S : AddSubmonoid ℕ) (M E : ℕ) :
    semigroupPrefixCard S E ≤ semigroupPrefixCard (deleteInitial S M) E + M := by
  classical
  by_cases h : E ≤ M
  · exact (Shared.semigroupPrefixCard_le_self S E).trans (h.trans (Nat.le_add_left _ _))
  rw [Shared.semigroupPrefixCard_eq_add S (le_of_not_ge h),
    Shared.semigroupPrefixCard_eq_add (deleteInitial S M) (le_of_not_ge h)]
  have heq : ((Finset.Ioc M E).filter (· ∈ deleteInitial S M)) =
      (Finset.Ioc M E).filter (· ∈ S) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    change (M < z ∧ z ≤ E) ∧ (z ∈ S ∧ (z = 0 ∨ M < z)) ↔ (M < z ∧ z ≤ E) ∧ z ∈ S
    exact ⟨fun ⟨hz, hzS, _⟩ => ⟨hz, hzS⟩, fun ⟨hz, hzS⟩ => ⟨hz, hzS, Or.inr hz.1⟩⟩
  rw [heq]
  have hcard := Shared.semigroupPrefixCard_le_self S M
  omega

/-- The new least element is at most one old period above the deletion threshold. -/
private theorem leastPositive_deleteInitial_bounds {S : AddSubmonoid ℕ}
    (M : ℕ) (hx : 0 < leastPositive S) :
    M < leastPositive (deleteInitial S M) ∧
      leastPositive (deleteInitial S M) ≤ M + leastPositive S := by
  let x := leastPositive S
  have hxs : x ∈ S := by
    have h : {z | 0 < z ∧ z ∈ S}.Nonempty := by
      by_contra hn
      exact hx.ne' (Nat.sInf_empty ▸ congrArg sInf (Set.not_nonempty_iff_eq_empty.mp hn))
    exact (Nat.sInf_mem h).2
  let z := (M / x + 1) * x
  have hdiv := Nat.div_add_mod M x
  have hmod : M % x < x := Nat.mod_lt M hx
  have hz_eq : z = x * (M / x) + x := by
    simp only [z, Nat.add_mul, Nat.one_mul, Nat.mul_comm (M / x) x]
  have hzlow : M < z := calc
    M = x * (M / x) + M % x := hdiv.symm
    _ < x * (M / x) + x := Nat.add_lt_add_left hmod _
    _ = z := hz_eq.symm
  have hzhigh : z ≤ M + x := by
    rw [hz_eq]
    apply Nat.add_le_add_right
    exact (Nat.le_add_right _ _).trans_eq hdiv
  have hz : z ∈ {w | 0 < w ∧ w ∈ deleteInitial S M} := by
    refine ⟨(Nat.zero_le M).trans_lt hzlow, ?_⟩
    exact ⟨by simpa [z, nsmul_eq_mul] using (S.nsmul_mem hxs (M / x + 1)), Or.inr hzlow⟩
  obtain ⟨hmin, hminS⟩ := Nat.sInf_mem ⟨z, hz⟩
  exact ⟨hminS.2.resolve_left hmin.ne', (Nat.sInf_le hz).trans hzhigh⟩

/-- At zero minimum scale, deletion gives a profile on the same targets with any prescribed
positive minimum scale `ε`, at a cost of at most `ε` in the prefix density. Each deleted
submonoid lies inside the original. -/
theorem exists_deletedSubprofile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : StandingProfile U S P 0)
    (hmin : ∀ᶠ n in U, 0 < leastPositive (S n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : ℕ → AddSubmonoid ℕ) (P' : ℝ → ℝ),
      StandingProfile U S' P' ε ∧ (∀ᶠ n in U, 0 < leastPositive (S' n)) ∧
      (∀ n, S' n ≤ S n) ∧ ∀ s : ℝ, P s ≤ P' s + ε := by
  let M (n : ℕ) := ⌊ε * n⌋₊
  let S' (n : ℕ) := deleteInitial (S n) (M n)
  obtain ⟨P', hP'⟩ := Shared.exists_isProfile U hP.le_atTop S'
  have hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) U (𝓝 ε) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hε.le))
  have hbounds : ∀ᶠ n in U, M n < leastPositive (S' n) ∧
      leastPositive (S' n) ≤ M n + leastPositive (S n) :=
    hmin.mono fun n hn => leastPositive_deleteInitial_bounds (M n) hn
  have hscale : Tendsto (fun n : ℕ => (leastPositive (S' n) : ℝ) / n) U (𝓝 ε) := by
    have hto := hM.add hP.scale
    rw [add_zero] at hto
    refine hM.squeeze' hto ?_ ?_
    · filter_upwards [hbounds] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.1.le) (Nat.cast_nonneg n)
    · filter_upwards [hbounds] with n hn
      rw [← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.2) (Nat.cast_nonneg n)
  refine ⟨S', P', ⟨hP', hP.omits.mono fun _ hn hz => hn hz.1, hscale⟩,
    hbounds.mono (fun _ hn => (Nat.zero_le _).trans_lt hn.1), fun _ _ hz => hz.1, fun s => ?_⟩
  refine le_of_tendsto_of_tendsto (hP.tendsto s) ((hP'.tendsto s).add hM)
    (Eventually.of_forall fun n => ?_)
  change (semigroupPrefixCard (S n) ⌊s * n⌋₊ : ℝ) / n ≤
    (semigroupPrefixCard (S' n) ⌊s * n⌋₊ : ℝ) / n + (M n : ℝ) / n
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (semigroupPrefixCard_le_deleteInitial_add (S n) (M n) _))
    (Nat.cast_nonneg n)

end Erdos361.Row19
