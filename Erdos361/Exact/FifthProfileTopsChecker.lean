module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Enumeration
import all Erdos361.Certificates.LowBandsDense.Band5Top.Sound
import all Erdos361.Certificates.LowBandsDense.Band5
import Erdos361.Certificates.LowBandsDense.Band5Top.Verified
import all Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top29
import all Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top31
import all Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top32
import all Erdos361.UpperBound.Outer.LowBands.Band5Through33.Top34
import all Erdos361.UpperBound.Outer.LowBands.Band5Through33.Top36
import all Erdos361.UpperBound.Outer.LowBands.Band5Through33.Top37
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict fifth-band mass bounds at orders 28 through 51 outside order 33 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense Certificates.LowBandsDense.Band5Top

private theorem fifth_profile_top_pairs :
    ∀ d ∈ List.range 38, 28 ≤ d → d ≠ 33 → ∀ b ∈ List.range 38,
      b ∣ d → b < d → Nat.gcd d 420 ∣ b →
      (d = 29 ∧ b = 1) ∨ (d = 31 ∧ b = 1) ∨ (d = 32 ∧ b = 4) ∨ (d = 32 ∧ b = 8) ∨
      (d = 32 ∧ b = 16) ∨ (d = 34 ∧ b = 2) ∨ (d = 36 ∧ b = 12) ∨ (d = 37 ∧ b = 1) := by
  decide +kernel

attribute [local irreducible] Band5Top.check in
private theorem fifth_profile_top_check {d b : ℕ}
    (hd28 : 28 ≤ d) (hd33 : d ≠ 33) (hd52 : d < 52)
    (hb : b ∣ d) (hbl : b < d) (hg : Nat.gcd d 420 ∣ b) :
    Band5Top.check d b (List.range' 1 (d - 1)) = true := by
  by_cases hd38 : d < 38
  · have hp := fifth_profile_top_pairs d (List.mem_range.mpr hd38) hd28 hd33 b
      (List.mem_range.mpr (hbl.trans hd38)) hb hbl hg
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact check29_1
    · exact check31_1
    · exact check32_4
    · exact check32_8
    · exact check32_16
    · exact check34_2
    · simpa only [Nat.reduceSub] using check36_12
    · simpa only [Nat.reduceSub] using band5Top37_checked
  by_cases hd40 : 40 ≤ d
  · have hp := (band5_pairs_iff d (List.mem_range.mpr hd52) b
      (List.mem_range.mpr (hbl.trans hd52))).mpr ⟨hd40, hb, hbl, hg⟩
    simp only [band5TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [Nat.reduceSub] using Band5Top.check40_20
    · simpa only [Nat.reduceSub] using Band5Top.check41_1
    · simpa only [Nat.reduceSub] using Band5Top.check43_1
    · simpa only [Nat.reduceSub] using Band5Top.check44_4
    · simpa only [Nat.reduceSub] using Band5Top.check45_15
    · simpa only [Nat.reduceSub] using Band5Top.check46_2
    · simpa only [Nat.reduceSub] using Band5Top.check47_1
    · simpa only [Nat.reduceSub] using Band5Top.check48_12
    · simpa only [Nat.reduceSub] using Band5Top.check48_24
    · simpa only [Nat.reduceSub] using Band5Top.check49_7
    · simpa only [Nat.reduceSub] using Band5Top.check50_10
    · simpa only [Nat.reduceSub] using Band5Top.check51_3
  · have hd : d < 40 := by omega
    have hp := edgePairs d (List.mem_range.mpr hd) b (List.mem_range.mpr (hbl.trans hd))
      (by omega) hb hbl hg
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [Nat.reduceSub] using Band5Top.check38_2
    · simpa only [Nat.reduceSub] using Band5Top.check39_3

/-- Zero has its full individual cap and cannot take part in a pair with absent sum.
Thus the matching bound remains valid if the checker charges 840 units for zero. -/
theorem fifth_profile_top_matching {d b : ℕ} [NeZero d] (hb : b ≠ 0)
    {A : Finset (ZMod d)} (h0 : 0 ∈ A) {μ : ZMod d → ℝ}
    (hrows : PackingRows d A b (4 / 21) μ) (hz : μ 0 < 4 / 21)
    (hp : let L := 0 :: (labelList A).reverse
          pairsOK d L L.length (L.map fun r => (r, labelCap d b L r)) (105 * d) = true) :
    ∑ r, μ r < d * (1 / 42) := by
  classical
  let L := 0 :: (labelList A).reverse
  let m := fun r : ℕ => if r = 0 then (840 : ℝ) else mass μ r
  have hzero : labelCap d b L 0 = 840 := by
    have hh : (List.range' 3 d).find? (fun h => Nat.beq ((h * 0) % d) b) = none := by
      apply List.find?_eq_none.mpr
      intro x _ he
      exact hb (by simpa using (Nat.eq_of_beq_eq_true he).symm)
    have hs : [2, 3, 4, 5].find? (fun h => !L.contains ((h * 0) % d)) = none := by
      apply List.find?_eq_none.mpr
      intro x _
      simp [L]
    simp only [labelCap, hitCap, hh, spanCap, hs, min_self]
  have hsum := pairsOK_sound (m := m)
    (fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      refine ⟨hr, ?_⟩
      by_cases h : r = 0
      · subst r
        change m 0 ≤ (labelCap d b L 0 : ℝ)
        simp [hzero, m]
      · simp only [m, ite_eq_right h, labelCap, Nat.cast_min]
        exact le_min (mass_le_spanCap hrows h0 hr) (mass_le_hitCap hrows r))
    (fun r hr s hs hmiss => by
      have hr' : r < d := (cast_mem h0 (a := r) (by simpa using hr)).2
      have hs' : s < d := (cast_mem h0 (a := s) (by simpa using hs)).2
      have hne : (r + s) % d ∉ L := by simpa [L] using hmiss
      have hr0 : r ≠ 0 := fun e => hne (by rwa [e, zero_add, Nat.mod_eq_of_lt hs'])
      have hs0 : s ≠ 0 := fun e => hne (by rwa [e, add_zero, Nat.mod_eq_of_lt hr'])
      simpa only [m, ite_eq_right hr0, ite_eq_right hs0] using mass_add_le_pair hrows h0 hr hs hmiss)
    hp
  simp only [List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] at hsum
  change (L.map m).sum ≤ _ at hsum
  have hn : L.Nodup := List.nodup_cons.mpr
    ⟨by simp [mem_labelList], List.nodup_reverse.mpr (labelList_pairwise A).nodup⟩
  rw [← List.sum_toFinset _ hn, show L.toFinset = (0 :: labelList A).toFinset by simp [L]] at hsum
  have hlt : (∑ r ∈ (0 :: labelList A).toFinset, 4410 * μ (r : ZMod d)) <
      ∑ r ∈ (0 :: labelList A).toFinset, m r := by
    apply Finset.sum_lt_sum
    · intro r _
      by_cases hr : r = 0
      · simpa [hr, m, mass] using mass_le_box hrows 0
      · simp [m, hr, mass]
    · refine ⟨0, by simp, ?_⟩
      simp [m]
      linarith
  rw [← Finset.mul_sum, ← sum_univ_eq h0 hrows.zero_of_notMem] at hlt
  linarith

/-- The bounded fifth-band support checker gives a strict mass bound whenever
the zero class has a deficit, except for the listed projections at order 44. -/
theorem fifth_profile_tops_checker {d b : ℕ} [NeZero d]
    (hd28 : 28 ≤ d) (hd33 : d ≠ 33) (hd52 : d < 52)
    (hb : b ∣ d) (hbl : b < d) (hg : Nat.gcd d 420 ∣ b) {A : Finset (ZMod d)}
    (hA : Support d 5 A) (hmiss : ¬ WordSum A 5 (b : ZMod d))
    {μ : ZMod d → ℝ} (hrows : PackingRows d A b (4 / 21) μ) (hz : μ 0 < 4 / 21) :
    (∑ r, μ r < d * (1 / 42)) ∨ (d = 44 ∧ b = 4 ∧ (A.image (fun r => r + r)).card ≤ 5) := by
  classical
  have h := fifth_profile_top_check hd28 hd33 hd52 hb hbl hg
  have hok := supportOK_of_check (by omega) hA hmiss h
  rw [supportOK, Bool.or_eq_true] at hok
  rcases hok with hbox | hrest
  · left
    have hbound := Nat.ble_eq.mp hbox
    have hlen := labelList_length hA.zero_mem
    have hn : 8 * A.card ≤ d := by simp only [List.length_reverse] at hbound; omega
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun r _ hr => hrows.zero_of_notMem r hr)]
    have := Finset.sum_lt_sum (s := A) (fun r _ => hrows.le r) ⟨0, hA.zero_mem, hz⟩
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    have hnR : 8 * (A.card : ℝ) ≤ d := by exact_mod_cast hn
    linarith
  · simp only [Bool.or_eq_true] at hrest
    rcases hrest with (hp | hperiodic) | he
    · exact .inl (fifth_profile_top_matching (Nat.pos_of_dvd_of_pos hb (by omega)).ne'
        hA.zero_mem hrows hz hp)
    · rw [aperiodic_reach hA] at hperiodic
      contradiction
    · right
      simp only [exceptionOK, Bool.and_eq_true] at he
      exact ⟨Nat.eq_of_beq_eq_true he.1.1.1, Nat.eq_of_beq_eq_true he.1.1.2,
        (card_image_double_le hA.zero_mem).trans (Nat.ble_eq.mp he.2)⟩

end Erdos361.Reciprocal
