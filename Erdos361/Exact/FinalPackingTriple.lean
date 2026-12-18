module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import Erdos361.UpperBound.Anchors.A1.TwoGrowth
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Doubling a short initial segment when triple growth is tight -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row24

/-- The double of the shorter prefix avoids its translate by the last donor member.
Lev's incremental bound then charges both sets to the triple interval. -/
private theorem double_prefix_charge {S : AddSubmonoid ℕ} {A X : Finset ℕ} {x y u : ℕ}
    (hx : x ∈ X) (hy : y ∈ X) (hX : X ⊆ Finset.Icc x y) (hS : ∀ z ∈ X, z ∈ S)
    (hstep : differenceStep X x = 1) (hcard : 3 ≤ X.card)
    (hA : A ⊆ X) (hu : ∀ z ∈ A, z ≤ u) (hsep : 2 * u < x + y) :
    ((2 • A).card : ℝ) + A.card + min ((y - x : ℕ) : ℝ) (3 * X.card) ≤
      (semigroupPrefixCard S (3 * y) : ℝ) - semigroupPrefixCard S (3 * x) + 6 := by
  classical
  have hxy := (Finset.mem_Icc.mp (hX hx)).2
  have hdis : Disjoint (2 • A) (A.image (y + ·)) := by
    rw [two_nsmul, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hz'
    have := (Finset.mem_Icc.mp (hX (hA hk))).1
    have := hu i hi
    have := hu j hj
    omega
  have hsub : (2 • A) ∪ A.image (y + ·) ⊆ 2 • X := by
    rw [two_nsmul, two_nsmul]
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hz
      exact Finset.mem_add.mpr ⟨i, hA hi, j, hA hj, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨y, hy, i, hA hi, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ (add_right_injective y)]
    at hc
  have hc' : ((2 • A).card : ℝ) + A.card ≤ (2 • X).card := by exact_mod_cast hc
  have hg := A1.card_nsmul_add_min_le_cast hx hy hX hstep hcard 2 3 rfl
  norm_num only [Nat.cast_ofNat] at hg
  let G := (Finset.Ioc (3 * x) (3 * y)).filter (· ∈ S)
  have htr : 3 • X ⊆ insert (3 * x) G := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX 3 hz)
    rcases eq_or_lt_of_le hz₁ with he | he
    · rw [← he]
      exact Finset.mem_insert_self _ _
    rw [← Nat.mul_add, Nat.add_sub_of_le hxy] at hz₂
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨he, hz₂⟩,
      Anchors.mem_of_mem_nsmul hS hz⟩)
  have htr' : ((3 • X).card : ℝ) ≤ (G.card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card htr).trans (Finset.card_insert_le _ _)
  have hcount : semigroupPrefixCard S (3 * y) = semigroupPrefixCard S (3 * x) + G.card :=
    semigroupPrefixCard_eq_add S (Nat.mul_le_mul_left _ hxy)
  rw [hcount, Nat.cast_add]
  linarith only [hc', hg, htr']

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Tight threefold growth forces doubling at most two on the initial segment. -/
theorem final_packing_triple (hP : StandingProfile U S P a) {t L : ℝ}
    (D : PackingPrefix U S P a t) (hp : 0 < P t) (hd : D.d = 1) (hk : D.k = 4)
    (hL : 0 < L) (hL' : 2 * L < D.b - a) (hm : P (a + L) = P t)
    (h3 : P (3 * D.b) - P (3 * a) = 6 * P t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U,
      (((2 : ℕ) • prefixMembers (S n) ⌊(a + L) * n⌋₊).card : ℝ) / n ≤ 2 * P t + ε := by
  classical
  intro ε hε
  let X n := prefixMembers (S n) ⌊t * n⌋₊
  let A n := prefixMembers (S n) ⌊(a + L) * n⌋₊
  let x n := leastPositive (S n)
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have ht : a + L ≤ t := by linarith [D.b_le]
  have hspan := D.span
  norm_num [hd, hk] at hspan
  have hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := by
    simpa [X, card_prefixMembers, prefixDensity] using hP.tendsto t
  have hA : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P (a + L))) := by
    simpa [A, card_prefixMembers, prefixDensity] using hP.tendsto (a + L)
  have hw : Tendsto (fun n => ((D.top n - x n : ℕ) : ℝ) / n) U (𝓝 (D.b - a)) := by
    refine (D.top_limit.sub hP.scale).congr' ?_
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have h₁ : Tendsto (fun n => ((3 * x n : ℕ) : ℝ) / n) U (𝓝 (3 * a)) := by
    simpa only [x, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hP.scale.const_mul 3
  have h₂ : Tendsto (fun n => ((3 * D.top n : ℕ) : ℝ) / n) U (𝓝 (3 * D.b)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using D.top_limit.const_mul 3
  have hlo := profileAlongCutoffs U S P hP.toIsProfile _ _ h₁
  have hhi := profileAlongCutoffs U S P hP.toIsProfile _ _ h₂
  have hE := (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).mono_left hP.le_atTop
  have hlim := (((hhi.sub hlo).add hE).sub hA).sub (hw.min (hX.const_mul 3))
  have hlt : P (3 * D.b) - P (3 * a) + 0 - P (a + L) - min (D.b - a) (3 * P t) <
      2 * P t + ε := by
    rw [min_eq_right (by linarith)]
    linarith
  have hsep := (hP.scale.add D.top_limit).eventually
    (lt_mem_nhds (show 2 * (a + L) < a + D.b by linarith))
  filter_upwards [D.members, D.step_const, eventually_block_large hP.le_atTop hX hp hw,
    hlim.eventually (gt_mem_nhds hlt), hsep] with n hn hs hlarge hlim' hsep'
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hlarge.1
  have hsub : A n ⊆ X n := by
    intro z hz
    obtain ⟨⟨hz₀, hz₁⟩, hzS⟩ := mem_prefixMembers.mp hz
    exact mem_prefixMembers.mpr ⟨⟨hz₀, hz₁.trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_right ht hn'.le))⟩, hzS⟩
  have hu : 2 * ⌊(a + L) * n⌋₊ < x n + D.top n := by
    rw [← add_div, lt_div_iff₀ hn'] at hsep'
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    unfold x
    linarith only [hsep', Nat.floor_le (show 0 ≤ (a + L) * n by positivity)]
  have hc := double_prefix_charge (X := X n) hn.1 hn.2.1 hn.2.2
    (fun _ hz => (mem_prefixMembers.mp hz).2) (hs.trans hd) hlarge.2.1 hsub
    (fun _ hz => (mem_prefixMembers.mp hz).1.2) hu
  have hc' := div_le_div_of_nonneg_right hc hn'.le
  rw [add_div, add_div, ← min_div_div_right hn'.le, mul_div_assoc, add_div, sub_div] at hc'
  exact le_trans (by linarith only [hc']) hlim'.le


end Erdos361.Reciprocal
