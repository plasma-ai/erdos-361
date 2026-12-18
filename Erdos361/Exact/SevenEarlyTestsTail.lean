module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conductor and spacing of a positive prefix on the order-seven ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

/-- Adjoin zero to the prefix to get a conductor for the multiples of
its gcd. Packing only the positive members saves the least scale. -/
theorem seven_early_tests_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a A : ℝ} (hP : StandingProfile U S P a) (hA : 0 ≤ A) (hPA : 0 < P A) :
    ∃ d j : ℕ, 1 ≤ d ∧ 1 ≤ j ∧ (d : ℝ) * j * P A ≤ A ∧ (d : ℝ) * P A ≤ A - a ∧
      LabelTail U S d 0 ((j : ℝ) * (2 * A - ((j : ℝ) + 1) * d * P A)) := by
  classical
  let E (n : ℕ) := ⌊A * n⌋₊
  let X (n : ℕ) := insert 0 ((Finset.Icc 1 (E n)).filter (· ∈ S n))
  have hzero (n : ℕ) : 0 ∈ X n := Finset.mem_insert_self _ _
  let L (n : ℕ) := (X n).max' ⟨0, hzero n⟩
  have hL (n : ℕ) : L n ∈ X n := Finset.max'_mem _ _
  have hmem (n x : ℕ) (hx : x ∈ X n) : x ≤ E n ∧ x ∈ S n := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Nat.zero_le _, (S n).zero_mem⟩
    · obtain ⟨hxE, hxS⟩ := Finset.mem_filter.mp hx
      exact ⟨(Finset.mem_Icc.mp hxE).2, hxS⟩
  have hLE (n : ℕ) : L n ≤ E n := (hmem n (L n) (hL n)).1
  have hX (n : ℕ) : X n ⊆ Finset.Icc 0 (L n) :=
    fun x hx => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
  have hposn : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hspan (n : ℕ) : (L n : ℝ) ≤ A * n :=
    (Nat.cast_le.mpr (hLE n)).trans (Nat.floor_le (mul_nonneg hA (Nat.cast_nonneg n)))
  obtain ⟨w, _, hwA, hw⟩ := boundedTendsto U (fun n => (L n : ℝ) / n) 0 A (by
    filter_upwards [hposn] with n hn
    exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hspan n)⟩)
  have hcount : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P A)) := by
    have hOne := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
    have hlim : Tendsto (fun n : ℕ => prefixDensity (S n) n A + 1 / (n : ℝ)) U (𝓝 (P A)) := by
      simpa only [add_zero] using (hP.tendsto A).add hOne
    refine hlim.congr fun n => ?_
    have hn : 0 ∉ (Finset.Icc 1 (E n)).filter (· ∈ S n) := by simp
    simp only [X, Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, add_div]
    rfl
  have hcard : ∀ᶠ n in U, 3 ≤ (X n).card := by
    have hThree := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).mono_left hP.le_atTop
    filter_upwards [hposn, hThree.eventually (gt_mem_nhds (show 0 < P A / 2 by positivity)),
      hcount.eventually (lt_mem_nhds (show P A / 2 < P A by linarith))] with n hn h₁ h₂
    have hlt := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (h₁.trans h₂)
    exact_mod_cast hlt.le
  obtain ⟨d, j, _, hd, hj, _, _, hparams, hpack, _, _, hends⟩ := levLimitingBlock U X (fun _ => 0) L
    (P A) 0 w hP.le_atTop (Eventually.of_forall fun n => ⟨hzero n, hL n, hX n⟩) hcount hPA
    (by simp) (by simpa only [Nat.sub_zero] using hw)
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨μ, lam, hμ⟩ := exists_labelProfile U (S := S) hA d
  have hmass : μ 0 = d * P A := by
    refine tendsto_nhds_unique (hμ.mass 0) (((hP.tendsto A).const_mul (d : ℝ)).congr' ?_)
    filter_upwards [hparams] with n hn
    have hlabel : labelMembers (S n) (E n) d 0 = (Finset.Icc 1 (E n)).filter (· ∈ S n) := by
      ext x
      rw [mem_labelMembers, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, fun h => ⟨h.1.1, h.1.2, h.2, ?_⟩⟩
      have hx : x ∈ X n := Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h.1, h.2⟩)
      have hdvd : (X n).gcd (fun z => z - 0) ∣ x - 0 := Finset.gcd_dvd hx
      rw [show (X n).gcd (fun z => z - 0) = d from hn.1, Nat.sub_zero] at hdvd
      exact (ZMod.natCast_eq_zero_iff x d).mpr hdvd
    change (d : ℝ) * prefixDensity (S n) n A =
      d * ((labelMembers (S n) (E n) d 0).card : ℝ) / n
    rw [hlabel, prefixDensity, ← mul_div_assoc]
    rfl
  have hpos : 0 < μ 0 := by rw [hmass]; exact mul_pos (Nat.cast_pos.mpr hd) hPA
  obtain ⟨hwidth, hleast⟩ := labelPacking hd hP hA hμ hpos
  refine ⟨d, j, hd, hj, hpack.trans hwA, by linarith only [hwidth, hleast, hmass], ?_⟩
  let γ (n : ℕ) := d * levEndpoint (L n / d) (X n).card
  have hdata : ∀ᶠ n in U, (∀ x ∈ X n, x ∈ S n) ∧ 0 ∈ X n ∧ L n ∈ X n ∧
      X n ⊆ Finset.Icc 0 (L n) ∧ differenceStep (X n) 0 = d ∧ 3 ≤ (X n).card := by
    filter_upwards [hparams, hcard] with n hp hc
    exact ⟨fun x hx => (hmem n x hx).2, hzero n, hL n, hX n, hp.1, hc⟩
  have hlim : Tendsto (fun n => (γ n : ℝ) / n) U
      (𝓝 ((j : ℝ) * (2 * w - ((j : ℝ) + 1) * d * P A))) := by
    have hend : 2 * (j : ℝ) * w - j * ((j : ℝ) + 1) * d * P A =
        (j : ℝ) * (2 * w - ((j : ℝ) + 1) * d * P A) := by ring
    simpa only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, hend, γ] using (hends 0).1
  exact labelTail_of_levEndpoint hd hP.le_atTop X L
    (mul_le_mul_of_nonneg_left (by linarith only [hwA]) (Nat.cast_nonneg j)) hdata hlim

end Erdos361.Reciprocal
