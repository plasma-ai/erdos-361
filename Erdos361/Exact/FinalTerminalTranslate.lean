module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Small
import Mathlib.Tactic.Linarith

/-!
# Shifting a translated interval with an actual member

The last summand can lie above the minimum when the unshifted interval
ends at the target.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Three translates and a final summand cannot cover the omitted target. -/
theorem final_terminal_translate (hP : StandingProfile U S P a) {x : ℕ → ℕ}
    {b : ℝ} (hx : ∀ᶠ n in U, x n ∈ S n) (hb : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 b))
    {A Z : ℕ → ℝ} {α ζ : ℝ}
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    {C : ℕ → Finset ℕ} {l h : ℕ → ℕ} {κ ξ η : ℝ}
    (hC : ∀ᶠ n in U, l n ∈ C n ∧ h n ∈ C n ∧ C n ⊆ Finset.Icc (l n) (h n) ∧ ∀ c ∈ C n, c ∈ S n)
    (hκ : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 κ))
    (hl : Tendsto (fun n => (l n : ℝ) / n) U (𝓝 ξ))
    (hh : Tendsto (fun n => (h n : ℝ) / n) U (𝓝 η))
    (hα : 0 < α) (hgap : η - ξ - κ < ζ - α) (hlo : b + α + 3 * ξ < 1)
    (hhi : 1 < b + ζ + 3 * η) : False := by
  classical
  have hU := hP.le_atTop
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hG : Tendsto (fun n => (Z n - A n - h n + l n + (C n).card - 3) / n) U
      (𝓝 (ζ - α - η + ξ + κ - 3 * 0)) :=
    ((((hZ.sub hA).sub hh).add hl).add hκ).sub (h1n.const_mul 3) |>.congr fun n => by ring
  have hLo : Tendsto (fun n => (A n + 1 + 3 * l n + x n) / n) U
      (𝓝 (α + 0 + 3 * ξ + b)) :=
    (((hA.add h1n).add (hl.const_mul 3)).add hb).congr fun n => by ring
  have hHi : Tendsto (fun n => (Z n - 1 + 3 * h n + x n) / n) U
      (𝓝 (ζ - 0 + 3 * η + b)) :=
    (((hZ.sub h1n).add (hh.const_mul 3)).add hb).congr fun n => by ring
  obtain ⟨n, hGn, hLon, hHin, hAn, hfn, hCn, hn, hxS, ho⟩ :=
    ((hG.eventually (lt_mem_nhds (show (0 : ℝ) < ζ - α - η + ξ + κ - 3 * 0 by linarith))).and
      ((hLo.eventually (gt_mem_nhds (show α + 0 + 3 * ξ + b < 1 by linarith))).and
      ((hHi.eventually (lt_mem_nhds (show 1 < ζ - 0 + 3 * η + b by linarith))).and
      ((hA.eventually (lt_mem_nhds hα)).and (hfill.and (hC.and (hpos.and
        (hx.and hP.omits)))))))).exists
  obtain ⟨hlC, hhC, hCsub, hCS⟩ := hCn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn', zero_mul] at hGn hAn
  rw [div_lt_iff₀ hn', one_mul] at hLon
  rw [lt_div_iff₀ hn', one_mul] at hHin
  have hcardC : ((C n).card : ℝ) ≤ h n + 1 - l n := by
    have h₁ := Finset.card_le_card hCsub
    rw [Nat.card_Icc] at h₁
    have h₂ := (Finset.mem_Icc.mp (hCsub hhC)).1
    have h₃ : (((C n).card : ℕ) : ℝ) ≤ ((h n + 1 - l n : ℕ) : ℝ) := by exact_mod_cast h₁
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h₃
  have hαn : (⌈A n⌉₊ : ℝ) < A n + 1 := Nat.ceil_lt_add_one hAn.le
  have hβn : Z n < ⌊Z n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hZ0 : 0 ≤ Z n := by linarith
  have hI : ∀ z, ⌈A n⌉₊ ≤ z → z ≤ ⌊Z n⌋₊ → z ∈ S n := fun z h₁ h₂ =>
    hfn z (Nat.ceil_le.mp h₁) ((Nat.le_floor_iff hZ0).mp h₂)
  have hαβ : ⌈A n⌉₊ ≤ ⌊Z n⌋₊ := by
    have : (⌈A n⌉₊ : ℝ) < ⌊Z n⌋₊ := by linarith
    exact_mod_cast this.le
  have hgapn : h n + 1 ≤ l n + (C n).card + (⌊Z n⌋₊ - ⌈A n⌉₊) := by
    have : ((h n + 1 : ℕ) : ℝ) < ((l n + (C n).card + (⌊Z n⌋₊ - ⌈A n⌉₊) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hαβ]
      push_cast
      linarith
    exact_mod_cast this.le
  have h3 := Icc_add_three_mem hI hαβ hlC hhC hCsub hCS hgapn
  have hlo' : ⌈A n⌉₊ + 3 * l n + x n ≤ n := by
    have : ((⌈A n⌉₊ + 3 * l n + x n : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this.le
  have hhi' : n ≤ ⌊Z n⌋₊ + 3 * h n + x n := by
    have : (n : ℝ) < ((⌊Z n⌋₊ + 3 * h n + x n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le
  have hmem := (S n).add_mem (h3 (n - x n) (by omega) (by omega)) hxS
  rw [Nat.sub_add_cancel (by omega)] at hmem
  exact ho hmem

end Erdos361.Reciprocal
