module

public import Erdos361.UpperBound.Rows.Row6.O1Donor
import all Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorParity
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two parity-preserving reflections at the upper endpoint of O1 -/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

open Shared Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem parity_split {A : AddSubmonoid ℕ} {n x b : ℕ}
    (hd : 4620 ∣ n) (hom : n ∉ A) (hx : x ∈ A)
    (hlo : 3599 * n ≤ 19600 * (n - 10 * x)) (hhi : 19600 * (n - 10 * x) ≤ 3601 * n)
    (hpar : ∀ z ∈ A, 0 < z → z ≤ b → ∀ w ∈ A, 0 < w → w ≤ b → z ≡ w [MOD 2])
    (htop : ∀ z ∈ A, 0 < z → z ≤ b → 19600 * z ≤ 2001 * n) :
    78400 * ((Finset.Ioc (1642 * n / 19600) b).filter (· ∈ A)).card ≤
      399 * n + 156800 := by
  classical
  have hn : n ≠ 0 := fun h => hom (h.symm ▸ A.zero_mem)
  let X := (Finset.Ioc (1642 * n / 19600) b).filter (· ∈ A)
  have hmem (z : ℕ) (hz : z ∈ X) : z ∈ A ∧ 1642 * n < 19600 * z ∧ z ≤ b := by
    simp only [X, Finset.mem_filter, Finset.mem_Ioc] at hz
    exact ⟨hz.2, by omega, hz.1.2⟩
  have hclass (z : ℕ) (hz : z ∈ X) (w : ℕ) (hw : w ∈ X) : z ≡ w [MOD 2] := by
    obtain ⟨hzS, hzl, hzb⟩ := hmem z hz
    obtain ⟨hwS, hwl, hwb⟩ := hmem w hw
    exact hpar z hzS (by omega) hzb w hwS (by omega) hwb
  have hnot : n - 10 * x ∉ A := by
    intro h
    have hh := A.add_mem h (A.nsmul_mem hx 10)
    rw [smul_eq_mul, Nat.sub_add_cancel (by omega : 10 * x ≤ n)] at hh
    exact hom hh
  have hnot' : n / 5 ∉ A := fun h => hom (by
    simpa only [smul_eq_mul, show 5 * (n / 5) = n by omega] using A.nsmul_mem h 5)
  let f := fun z : ℕ => 19600 * z ≤ 1957 * n
  have h₁ := Row0Ranges.parity_reflected_card (X := X.filter f) (x := 1642 * n / 19600)
    hnot (by omega) (by omega) (fun z hz => by
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hzl, -⟩ := hmem z hz
      unfold f at ht
      exact ⟨hzS, by omega, by omega⟩)
    (fun z hz w hw => hclass z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1)
  have h₂ := Row0Ranges.parity_reflected_card (X := X.filter fun z => ¬ f z)
    (x := 1919 * n / 19600) hnot' (by omega) (by omega) (fun z hz => by
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hzl, hzb⟩ := hmem z hz
      have := htop z hzS (by omega) hzb
      unfold f at ht
      exact ⟨hzS, by omega, by omega⟩)
    (fun z hz w hw => hclass z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1)
  change 78400 * X.card ≤ _
  have := Finset.card_filter_add_card_filter_not (s := X) f
  omega

/-- The two disjoint reflections save a positive proportion of the donor. -/
theorem final_parity_count (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 4620 ∣ n) (D : O1Donor U S P a)
    (ha : a = 4 / 49) (hb : D.b = 5 / 49) (hd₂ : D.d = 2)
    (hgap : P (1642 / 19600) ≤ 0) : P (37 / 84 - 4 * a) < 1 / 196 := by
  let t : ℝ := 37 / 84 - 4 * a
  let u : ℝ := 1642 / 19600
  have ht : u ≤ t := by unfold u t; linarith
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have bound : 78400 * (P t - P u) ≤ 399 + 156800 * (0 : ℝ) := by
    apply le_of_tendsto_of_tendsto (((hP.tendsto t).sub (hP.tendsto u)).const_mul 78400)
      ((tendsto_const_nhds (x := (399 : ℝ))).add (h1n.const_mul 156800))
    filter_upwards [hd, hP.omits, D.members, D.prefixClass, hP.le_atTop (eventually_gt_atTop 0),
      hP.scale.eventually (lt_mem_nhds (show 15999 / 196000 < a by linarith)),
      hP.scale.eventually (gt_mem_nhds (show a < 16001 / 196000 by linarith)),
      D.top_limit.eventually (gt_mem_nhds (show D.b < 2001 / 19600 by linarith))]
      with n hdiv hom hmem hclass hn hlo hhi hb'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [lt_div_iff₀ hn'] at hlo
    rw [div_lt_iff₀ hn'] at hhi hb'
    let x := leastPositive (S n)
    have hx : x ∈ S n := (mem_prefixMembers.mp hmem.1).2
    have h₁ : 15999 * n ≤ 196000 * x := by
      exact_mod_cast (show (15999 : ℝ) * n ≤ 196000 * leastPositive (S n) by linarith only [hlo])
    have h₂ : 196000 * x ≤ 16001 * n := by
      exact_mod_cast (show (196000 : ℝ) * leastPositive (S n) ≤ 16001 * n by linarith only [hhi])
    have h₃ : 19600 * D.hi n ≤ 2001 * n := by
      exact_mod_cast (show (19600 : ℝ) * D.hi n ≤ 2001 * n by linarith only [hb'])
    have hpack := parity_split (b := ⌊t * n⌋₊) hdiv hom hx (by omega) (by omega)
      (fun z hz hz₀ hz₁ w hw hw₀ hw₁ => by
        have he := (hclass z hz hz₀ hz₁).trans (hclass w hw hw₀ hw₁).symm
        rw [hd₂] at he
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he)
      (fun z hz hz₀ hz₁ => by
        have := (Finset.mem_Icc.mp (hmem.2.2 (mem_prefixMembers.mpr ⟨⟨hz₀, hz₁⟩, hz⟩))).2
        omega)
    have hu : ⌊u * n⌋₊ = 1642 * n / 19600 := by
      apply le_antisymm
      · apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 19600)).mpr
        have hl := Nat.floor_le (show 0 ≤ u * n by unfold u; positivity)
        apply Nat.cast_le (α := ℝ) |>.mp
        push_cast
        unfold u at hl ⊢
        linarith only [hl]
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 19600)).mpr
      have hh := Nat.lt_floor_add_one (u * n)
      apply Nat.cast_lt (α := ℝ) |>.mp
      push_cast
      unfold u at hh ⊢
      linarith only [hh]
    change 78400 * (prefixDensity (S n) n t - prefixDensity (S n) n u) ≤
      399 + 156800 * (1 / (n : ℝ))
    have he := Nat.floor_mono (mul_le_mul_of_nonneg_right ht hn'.le)
    rw [prefixDensity, prefixDensity, semigroupPrefixCard_eq_add (S n) he, hu, Nat.cast_add]
    have hp := (Nat.cast_le (α := ℝ)).mpr hpack
    push_cast at hp
    field_simp
    linarith only [hp]
  change P t < 1 / 196
  change P u ≤ 0 at hgap
  linarith


end Erdos361.Reciprocal
