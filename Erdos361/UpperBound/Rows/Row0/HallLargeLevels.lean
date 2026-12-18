module

public import Erdos361.UpperBound.Rows.Row0.HallModel
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Rows.Row0.HallPath
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! # Exclusion of residue models with at least six levels -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- In a Freiman model with at least six levels the two square paths give a doubled-size
lower bound with an additive error at most twice the number of occupied levels. -/
theorem doubled_card_of_six_levels {B : Finset ℕ} {f : ℕ → ℚ} (hf : FreimanFunctionOn B f)
    (hlarge : 6 ≤ (B.image f).card) :
    11 * B.card ≤ 3 * ((B + B).card + (2 * (B.image f).card - 1)) := by
  classical
  let L := B.image f
  let q := L.card - 1
  have hq₁ : L.card = q + 1 := by dsimp [q, L]; omega
  have hq₅ : 5 ≤ q := by dsimp [q, L]; omega
  let H := L.orderEmbOfFin hq₁
  let F (i : Fin (q + 1)) := B.filter (fun t => f t = H i)
  have hF (i : Fin (q + 1)) (t : ℕ) (ht : t ∈ F i) : t ∈ B ∧ f t = H i :=
    Finset.mem_filter.mp ht
  have hne (i : Fin (q + 1)) : (F i).Nonempty := by
    obtain ⟨t, ht, hti⟩ := Finset.mem_image.mp (L.orderEmbOfFin_mem hq₁ i)
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hti⟩⟩
  have hsum : ∑ i, (F i).card = B.card := by
    let E := (L.orderIsoOfFin hq₁).toEquiv
    calc
      _ = ∑ r : L, (B.filter (fun t => f t = (r : ℚ))).card := Equiv.sum_comp E _
      _ = ∑ r ∈ L, (B.filter (fun t => f t = r)).card :=
        Finset.sum_coe_sort L (fun r => (B.filter (fun t => f t = r)).card)
      _ = _ := (Finset.card_eq_sum_card_fiberwise (fun t ht => Finset.mem_image_of_mem f ht)).symm
  have hd := square_path_card H.strictMono (fun i t ht => (hF i t ht).1) hne
    (level_pair_sums_separated hf hF)
  rw [hsum] at hd
  have hmul : 11 * (q + 1) ≤ 3 * (4 * q + 2) := by omega
  change 11 * B.card ≤ 3 * ((B + B).card + (2 * L.card - 1))
  rw [hq₁, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q + 1)
  calc
    (q + 1) * (11 * B.card) = (11 * (q + 1)) * B.card := by ring
    _ ≤ (3 * (4 * q + 2)) * B.card := Nat.mul_le_mul_right _ hmul
    _ = 3 * ((4 * q + 2) * B.card) := by ring
    _ ≤ 3 * ((q + 1) * ((B + B).card + (2 * q + 1))) := Nat.mul_le_mul_left 3 hd
    _ = _ := by ring

/-- Along a sequence with strict excess and doubled-prefix cap `56/459`, a model with at
least six levels bounded by a fixed order is impossible. -/
theorem no_six_level_models {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {B : ℕ → Finset ℕ} {m D : ℝ} {e : ℕ}
    (hB : Tendsto (fun n => ((B n).card : ℝ) / n) l (𝓝 m))
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) l (𝓝 D))
    (hexcess : 1 / 30 < m) (hcap : D ≤ 56 / 459)
    (hmodels : ∀ᶠ n in l, ∃ f : ℕ → ℚ, FreimanFunctionOn (B n) f ∧
      6 ≤ ((B n).image f).card ∧ ((B n).image f).card ≤ e) : False := by
  have he := (tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hl
  have hlim : 11 * m ≤ 3 * (D + 0) := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hB)
      (tendsto_const_nhds.mul (hD.add he))
    filter_upwards [hmodels, hl (eventually_gt_atTop 0)] with n hmodel hn
    obtain ⟨f, hf, hsix, hfE⟩ := hmodel
    have hcard := doubled_card_of_six_levels hf hsix
    have hN : 11 * (B n).card ≤ 3 * ((B n + B n).card + 2 * e) := by omega
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hN) hpos.le
  linarith

/-- The exclusion of models with two through five levels completes rigidity at fixed order.
The six-or-more case uses the doubled cap and the fixed bound on the number of levels. -/
theorem freiman_rigid_of_small_levels_excluded (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {B : ℕ → Finset ℕ} {m D : ℝ} {e : ℕ} [NeZero e]
    (hB : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 m))
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) U (𝓝 D))
    (hexcess : 1 / 30 < m) (hcap : D ≤ 56 / 459) (hzero : ∀ᶠ n in U, 0 ∈ B n)
    (hsmall : ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      2 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card →
      6 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card) :
    ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (B n).image (fun z : ℕ => (z : ZMod e)), f r = f 0 := by
  classical
  by_contra h
  have hbad := Ultrafilter.eventually_not.mpr h
  apply no_six_level_models (l := U) hU hB hD hexcess hcap (e := e)
  filter_upwards [hbad, hzero, hsmall] with n hbad hnzero hnsmall
  push Not at hbad
  obtain ⟨f, hf, r, hr, hrne⟩ := hbad
  have htwo := level_count_ge_two hnzero ⟨r, hr, hrne⟩
  exact ⟨fun z => f (z : ZMod e), freimanFunctionOn_lift hf,
    hnsmall f hf htwo, level_count_le_order f⟩

end Erdos361.Row0
