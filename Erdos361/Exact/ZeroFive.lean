module

public import Erdos361.Exact.RampShapePostExtend
public import Erdos361.Exact.CriticalLimitBound
import Erdos361.Exact.ZeroAffine
import Erdos361.Exact.RampMoreDouble
import Erdos361.Exact.RampMoreExtend
import Erdos361.Exact.RampMoreProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two progressions through the order-five transition

At zero minimum scale equality propagates to three eighths. The
model there fills the two progressions through one third. First
extend to 5/13, then translate the remaining sites back by one
multiple of five between n/8 and 5n/38.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

private theorem five_hole {m N n : ℕ} {S : AddSubmonoid ℕ} :
    m ∈ rampModelFive N n \ ((Finset.Icc 1 N).filter (· ∈ S)) ↔
      m ∈ rampModelFive N n ∧ m ∉ S := by
  rw [Finset.mem_sdiff, and_congr_right_iff]
  intro h
  obtain ⟨hl, hu, _⟩ := mem_rampModelFive.mp h
  simp [hl, hu]

/-- A short progression of shifts suffices to reach every prefix
through one half, including the endpoint used for reflection. -/
theorem five_extend_half {N n : ℕ} {S : AddSubmonoid ℕ} (hn : 10000 ≤ n)
    (hN : 2 * N ≤ n)
    (hh : 1000 * (rampModelFive (n / 3) n \
      ((Finset.Icc 1 (n / 3)).filter (· ∈ S))).card ≤ n) :
    (rampModelFive N n \ ((Finset.Icc 1 N).filter (· ∈ S))).card ≤
      4 * (rampModelFive (n / 3) n \ ((Finset.Icc 1 (n / 3)).filter (· ∈ S))).card := by
  let E := rampModelFive (n / 3) n \ ((Finset.Icc 1 (n / 3)).filter (· ∈ S))
  obtain ⟨x, hx, hd, hl, hu⟩ : ∃ x ∈ S, 5 ∣ x ∧ n < 8 * x ∧ 38 * x ≤ 5 * n := by
    by_contra! h
    have hcard : (Finset.Ioc (n / 40) (n / 38)).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn (5 * ·) ?_
        (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) he)
      intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
      apply five_hole.mpr
      dsimp only
      exact ⟨mem_rampModelFive.mpr ⟨by omega, by omega, Or.inl (dvd_mul_right _ _)⟩,
        fun hx => (h _ hx (dvd_mul_right _ _) (by omega)).not_ge (by omega)⟩
    rw [Nat.card_Ioc] at hcard
    change 1000 * E.card ≤ n at hh
    omega
  let T := 5 * n / 13
  let D := rampModelFive T n \ ((Finset.Icc 1 T).filter (· ∈ S))
  have hbound : D.card ≤ 2 * E.card :=
    ramp_more_extend hn (by unfold T; omega) (by unfold T; omega) hh
  have hsub : rampModelFive N n \ ((Finset.Icc 1 N).filter (· ∈ S)) ⊆
      D ∪ D.image (· + x) := by
    intro m hm
    obtain ⟨hm, hmiss⟩ := five_hole.mp hm
    obtain ⟨hm1, hmN, hr⟩ := mem_rampModelFive.mp hm
    by_cases h : m ≤ T
    · exact Finset.mem_union_left _ (five_hole.mpr
        ⟨mem_rampModelFive.mpr ⟨hm1, h, hr⟩, hmiss⟩)
    unfold T at h
    have he : m - x + x = m := Nat.sub_add_cancel (by omega)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m - x, five_hole.mpr
      ⟨mem_rampModelFive.mpr ⟨by omega, by unfold T; omega, ?_⟩, ?_⟩, he⟩)
    · rcases hr with h5 | ⟨_, h5⟩
      · exact Or.inl (Nat.dvd_sub h5 hd)
      · exact Or.inr ⟨by omega, by omega⟩
    · intro hmem
      exact hmiss (he ▸ S.add_mem hmem hx)
  have hcount := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  exact hcount.trans (show D.card + D.card ≤ 4 * E.card by omega)

/-- Any competitive zero-scale profile on the open ramp fills both
progressions up to a sublinear error at every endpoint through half. -/
theorem zero_five_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s : ℝ} {M : ℕ → ℕ} (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 1 / 3 < s) (hs₁ : s < 17 / 36) (hm : (2 * s - 1 / 4) / 5 ≤ P s)
    (hM : ∀ᶠ n in U, 2 * M n ≤ n) :
    Tendsto (fun n => ((rampModelFive (M n) n \
      ((Finset.Icc 1 (M n)).filter (· ∈ S n))).card : ℝ) / n) U (𝓝 0) := by
  have hx := hS.mono fun _ h => h.2
  have hd := hS.mono fun _ h => h.1
  have hbound (u : ℝ) (hl : 1 / 3 ≤ u) (hu : u ≤ 17 / 36) :
      P u ≤ 2 / 5 * u + -(1 / 20) := by
    linarith [ramp_more_cap hP hd hl hu]
  have hmass : 2 / 5 * s + -(1 / 20) ≤ P s := by linarith
  have ht : (2 * (3 / 8) - 1 / 4) / 5 ≤ P (3 / 8) := by
    rcases le_total s (3 / 8) with hs | hs
    · have h := zero_affine_right hP hx (by norm_num) hs₀
        (fun u hu hv => hbound u hu (hv.trans hs₁.le)) hmass hs
      linarith
    · have h := zero_affine_left hP hx hs₁
        (fun u hu hv => hbound u (hs₀.le.trans hu) hv) hmass (by norm_num) hs
      linarith
  have hh := (ramp_more_profile hP le_rfl hx hd (by norm_num) le_rfl ht).2
  have hb := eventual_linear_bound (by decide : 0 < 1) hP.le_atTop hh 1000 0
  have hlim := hh.const_mul 4
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hlim
  filter_upwards [hM, hP.le_atTop (eventually_ge_atTop 10000), hb] with n hN hn h
  rw [← mul_div_assoc]
  have hcount := five_extend_half (S := S n) hn hN (by simpa [rampModelFive] using h)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg n)

end Erdos361.Reciprocal
