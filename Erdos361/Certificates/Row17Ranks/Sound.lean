module

public import Erdos361.Certificates.Row17Ranks.Checker
public import Erdos361.Certificates.Ranks.Sound
import Erdos361.UpperBound.General.RankAggregation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Soundness of the finite Row 17 rank checks -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row17Ranks

open Ranks (RankCosts)

private theorem mem_quotients {e d : ℕ} (he : 0 < e) (hd : d ∣ e) (hno : ¬ d ∣ 60) :
    d ∈ Ranks.quotients 60 e := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd he
  have hde := Nat.le_of_dvd he hd
  rw [Ranks.quotients, List.mem_filter]
  refine ⟨List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd)
  · cases hc : Nat.beq (Nat.mod 60 d) 0
    · rfl
    · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hc))).elim

private theorem singleCost_le {e m j : ℕ} {z : ℕ → ℝ} (he : 0 < e)
    (hz : RankCosts 60 e m (13 / 24) z) (hj : j ∈ Finset.Icc 1 m) :
    (13 / 24 : ℝ) * (Ranks.singleCredit (Ranks.quotients 60 e) e j).val ≤ z j := by
  unfold Ranks.singleCredit
  let h := Ranks.repeats (Ranks.quotients 60 e) e j
  change (13 / 24 : ℝ) * (cond (Nat.blt 0 h && Ranks.singleOK (Ranks.quotients 60 e) e j h)
    (NQ.ofFrac 1 h) (NQ.ofNat 0)).val ≤ z j
  cases hcheck : Nat.blt 0 h && Ranks.singleOK (Ranks.quotients 60 e) e j h
  · simpa only [Bool.cond_false, NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero, mul_zero] using hz.nonneg j
  · obtain ⟨hh, hs⟩ := Bool.and_eq_true_iff.mp hcheck
    have hh₀ := Nat.blt_eq.mp hh
    have hcost := hz.single j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 h hh₀
      (fun d hd hno => Nat.ble_eq.mp (List.all_eq_true.mp hs d (mem_quotients he hd hno)))
    rw [Bool.cond_true, NQ.val_ofFrac 1 hh₀]
    push_cast
    rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hh₀), mul_comm]
    exact hcost

private theorem scaledCost_le {e D m j : ℕ} {z : ℕ → ℝ}
    (he : 0 < e) (hD : 0 < D) (hz : RankCosts 60 e m (13 / 24) z) (hj : j ∈ Finset.Icc 1 m) :
    (13 / 24 : ℝ) * ((scaledCredit (Ranks.quotients 60 e) e D j : ℝ) / D) ≤ z j := by
  let q := Ranks.singleCredit (Ranks.quotients 60 e) e j
  have hround : scaledCredit (Ranks.quotients 60 e) e D j * q.den ≤ D * q.num :=
    Nat.div_mul_le_self _ _
  have hratio : (scaledCredit (Ranks.quotients 60 e) e D j : ℝ) / D ≤ q.val := by
    rw [NQ.val, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      div_le_div_iff₀ (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr q.den_pos), mul_comm (q.num : ℝ)]
    exact_mod_cast hround
  exact (mul_le_mul_of_nonneg_left hratio (by norm_num)).trans (singleCost_le he hz hj)

private theorem prefix_eq_sum {ds : List ℕ} {e D u : ℕ} (hu : u ≤ maxRanks e) :
    ((prefixCredits ds e D)[u]?.getD 0) = ∑ j ∈ Finset.Icc 1 u, scaledCredit ds e D j := by
  rw [prefixCredits_eq, List.getElem?_scanl]
  simp only [List.length_map, List.length_range', ite_eq_left hu, Option.getD_some]
  rw [← List.map_take, List.take_range'_of_length_ge hu]
  change (List.map (scaledCredit ds e D) (List.range' 1 u)).foldl (· + ·) 0 = _
  rw [← List.sum_eq_foldl_nat, ← List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1_1]

private theorem pair_of_pivot {e p m j k : ℕ} {z : ℕ → ℝ} (he : 0 < e)
    (hz : RankCosts 60 e m (13 / 24) z) (hm : m ≤ maxRanks e)
    (hp : pivotOK (Ranks.quotients 60 e) e p = true)
    (hj : j ∈ Finset.Icc 1 m) (hk : k ∈ Finset.Icc 1 m) (hsum : j + k = p) :
    (13 / 24 : ℝ) ≤ z j + z k := by
  have hj₀ := (Finset.mem_Icc.mp hj).1
  have hj₁ := (Finset.mem_Icc.mp hj).2
  have hk₀ := (Finset.mem_Icc.mp hk).1
  have hk₁ := (Finset.mem_Icc.mp hk).2
  have hmem : j ∈ List.range' 1 (maxRanks e) := List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩
  have hn := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 j hmem
  change (!Nat.ble (Nat.sub p j) (maxRanks e) || Ranks.pairOK (Ranks.quotients 60 e) e j (Nat.sub p j)) = true at hn
  have heq : Nat.sub p j = k := by change p - j = k; omega
  have hble := Nat.ble_eq.mpr (hk₁.trans hm)
  rw [heq, hble] at hn
  simp only [Bool.not_true, Bool.false_or] at hn
  exact hz.pair j k hj₀ hj₁ hk₀ hk₁ (fun d hd hno =>
    Nat.ble_eq.mp (List.all_eq_true.mp hn d (mem_quotients he hd hno)))

private theorem unpaired_eq (m p : ℕ) : unpaired m p = unpairedRankCount m p := by
  unfold unpaired unpairedRankCount
  change cond (Nat.ble m (p - m - 1)) m (p - m - 1) = min m (p - m - 1)
  rw [Nat.min_def]
  by_cases h : m ≤ p - m - 1
  · simp [h, Nat.ble_eq.mpr h]
  · have hn : Nat.ble m (p - m - 1) = false := by
      cases hc : Nat.ble m (p - m - 1)
      · rfl
      · exact (h (Nat.ble_eq.mp hc)).elim
    simp [h, hn]

/-- A checked order record bounds its profile throughout the closed cutoff interval. -/
theorem orderOK_sound {e m : ℕ} {r : OrderRecord} {s P : ℝ} {z : ℕ → ℝ}
    (he : 0 < e) (hm : m ≤ maxRanks e) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hz : RankCosts 60 e m (13 / 24) z)
    (hpack : (e : ℝ) * P ≤ (m + 1 : ℝ) * s - ∑ j ∈ Finset.Icc 1 m, z j)
    (hOK : orderOK e r = true) : P ≤ (3 * s - 1 / 2) / 7 := by
  let p := r.pivot
  let D := r.scale
  let pref := prefixCredits (Ranks.quotients 60 e) e D
  let u := unpaired m p
  obtain ⟨hcore, hmOK⟩ := Bool.and_eq_true_iff.mp hOK
  obtain ⟨hD, hp⟩ := Bool.and_eq_true_iff.mp hcore
  have hD₀ : 0 < D := Nat.blt_eq.mp hD
  have hpM : Nat.succ (maxRanks e) ≤ p := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hp).1
  have hpR : m + 1 ≤ p := by omega
  have huEq : u = unpairedRankCount m p := unpaired_eq m p
  have hum : u ≤ m := huEq.trans_le (min_le_left _ _)
  have hcases : endpointsOK e m (weight pref D p m) = true :=
    List.all_eq_true.mp hmOK m (List.mem_range.mpr (by omega))
  have hsingle (j : ℕ) (hj : j ∈ Finset.Icc 1 u) :
      (13 / 24 : ℝ) * ((scaledCredit (Ranks.quotients 60 e) e D j : ℝ) / D) ≤ z j :=
    scaledCost_le he hD₀ hz ((Finset.Icc_subset_Icc le_rfl hum) hj)
  have hmass : (e : ℝ) * P ≤ s - 0 + ∑ j ∈ Finset.Icc 1 m, (s - z j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    linarith
  have hr := labelMass_le_rankEnvelope (a₀ := 0) (ell := 13 / 24) z
    (fun j => 13 / 24 * ((scaledCredit (Ranks.quotients 60 e) e D j : ℝ) / D)) hpR
    (fun j _ => hz.nonneg j) (by simpa only [← huEq] using hsingle)
    (fun j hj k hk hsum => pair_of_pivot he hz hm hp hj hk hsum) hmass
  rw [← huEq] at hr
  change (e : ℝ) * P ≤ s - 0 + ∑ j ∈ Finset.Icc 1 u,
    (s - max 0 (13 / 24 * ((scaledCredit (Ranks.quotients 60 e) e D j : ℝ) / D))) +
      ((m - u : ℕ) : ℝ) * (s - max 0 ((13 / 24 : ℝ) / 2)) at hr
  have hnonneg (j : ℕ) : 0 ≤ (13 / 24 : ℝ) * ((scaledCredit (Ranks.quotients 60 e) e D j : ℝ) / D) :=
    by positivity
  simp_rw [max_eq_right (hnonneg _)] at hr
  rw [max_eq_right (by norm_num : (0 : ℝ) ≤ (13 / 24) / 2),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_sum,
    ← prefix_eq_sum (hum.trans hm), Nat.cast_sub hum] at hr
  have hcost : (e : ℝ) * P ≤ (m + 1 : ℝ) * s - 13 / 24 * (weight pref D p m).val := by
    unfold weight
    rw [NQ.val_add, Rat.cast_add, NQ.val_ofFrac _ hD₀, NQ.val_ofFrac _ (by decide : 0 < 2)]
    push_cast
    change (e : ℝ) * P ≤ (m + 1 : ℝ) * s - 13 / 24 *
      ((pref[u]?.getD 0 : ℝ) / D + ((m - u : ℕ) : ℝ) / 2)
    rw [Nat.cast_sub hum]
    dsimp only [pref]
    linarith only [hr]
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp hcases
  have hleft := Ranks.capOK_sound hl
  have hright := Ranks.capOK_sound hu
  norm_num [NQ.val_ofFrac, NQ.val_ofNat] at hleft hright
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  apply le_of_mul_le_mul_left _ heR
  rcases le_total 0 ((m + 1 : ℝ) - 3 * e / 7) with hslope | hslope
  · have ht := mul_le_mul_of_nonneg_left hs₁ hslope
    nlinarith only [hcost, hright, ht]
  · have ht := mul_le_mul_of_nonpos_left hs₀ hslope
    nlinarith only [hcost, hleft, ht]

end Erdos361.Certificates.Row17Ranks
