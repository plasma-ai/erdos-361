module

public import Erdos361.UpperBound.Rows.Row20.ShortSixfoldCore
public import Erdos361.Certificates.A15Powers.BoostSixLiteralData
import Erdos361.UpperBound.Anchors.A15.PureTails
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-! # Normalization and periodic exclusions for the smaller boost quotients -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row20

open Shared A15 Certificates.A15Powers

/-- The exceptional ranks for which the literal supports are used. -/
def boostSmallRanks : List (ℕ × ℕ) := [(9, 2), (11, 2), (16, 3), (17, 3), (22, 4), (27, 5)]

/-- The normalized target values in the six smaller orders. -/
def boostSmallTargets : List (ℕ × ℕ) :=
  [(9, 3), (11, 1), (16, 4), (16, 8), (17, 1), (22, 2), (27, 3), (27, 9)]

/-- The rank split exhausts every strengthened sixfold quotient. -/
theorem boost_rank_split {e r : ℕ} (h : (e, r) ∈ boostRanks) :
    (e, r) ∈ boostSmallRanks ∨ (e, r) ∈ boostIntegralRanks := by
  exact List.mem_append.mp (show (e, r) ∈ boostSmallRanks ++ boostIntegralRanks from h)

private theorem boostNormalizeCheck : ∀ (e b : Fin 28),
    (boostSmallRanks.map Prod.fst).contains e.val = true → 0 < b.val → b.val < e.val →
    Nat.gcd 420 e.val ∣ b.val →
    ∃ u : Fin 28, u.val.Coprime e.val ∧
      boostSmallTargets.contains (e.val, (u.val * b.val) % e.val) = true := by
  decide +kernel

private theorem boost22_unit_fixed :
    ∀ u : Fin 28, u.val.Coprime 22 → ((u.val : ℕ) : ZMod 22) * 11 = 11 := by
  decide +kernel

/-- The omitted target of a smaller-order quotient normalizes to one of the
listed labels by a unit with a representative below twenty-eight. -/
theorem boost_small_unit {U : Ultrafilter ℕ} {e rank : ℕ} [NeZero e] {b : ZMod e}
    (he : (e, rank) ∈ boostSmallRanks) (hb : b ≠ 0)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    ∃ (u : Fin 28) (c : ℕ), u.val.Coprime e ∧ (e, c) ∈ boostSmallTargets ∧
      ((u.val : ℕ) : ZMod e) * b = (c : ZMod e) := by
  have he' : e < 28 := by
    simp only [boostSmallRanks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with h | h | h | h | h | h <;> omega
  have hb₀ : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb (by
    rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero]))
  obtain ⟨n, hn, hmod⟩ := (hclass.and hbn).exists
  have hdiv : Nat.gcd 420 e ∣ b.val := by
    rw [← hmod, ZMod.val_natCast, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 420 e)]
    exact Nat.mod_eq_zero_of_dvd ((Nat.gcd_dvd_left 420 e).trans hn)
  obtain ⟨u, hu, hc⟩ := boostNormalizeCheck ⟨e, he'⟩ ⟨b.val, b.val_lt.trans he'⟩
    (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(e, rank), he, rfl⟩)) hb₀ b.val_lt hdiv
  refine ⟨u, (u.val * b.val) % e, hu, List.contains_iff_mem.mp hc, ?_⟩
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- A normalized smaller-order input gives its exhaustive descending literal
support, with both directions of the label correspondence. -/
theorem boost_small_list {e : ℕ} [NeZero e] {u : Fin 28} {b : ZMod e} {c : ℕ}
    {Q : Finset (ZMod e)} (hu : u.val.Coprime e)
    (hbc : ((u.val : ℕ) : ZMod e) * b = (c : ZMod e)) (hz : (0 : ZMod e) ∈ Q)
    (hmiss : b ∉ sumFinset (fun _ : Fin 6 => Q)) :
    ∃ xs : List ℕ, xs.length + 1 = Q.card ∧ xs.Pairwise (· > ·) ∧
      (∀ r ∈ xs, 0 < r ∧ r < e) ∧ c ∉ power e (0 :: xs) 6 ∧
      (∀ j ∈ 0 :: xs, ∃ p ∈ Q, ((u.val : ℕ) : ZMod e) * p = (j : ZMod e)) ∧
      ∀ p ∈ Q, (((u.val : ℕ) : ZMod e) * p).val ∈ 0 :: xs := by
  have hv := (ZMod.isUnit_iff_coprime u.val e).mpr hu
  let R := Q.image (fun p => (((u.val : ℕ) : ZMod e) * p).val)
  have hR₀ : 0 ∈ R := Finset.mem_image.mpr ⟨0, hz, by simp⟩
  have hRcard : R.card = Q.card := by
    rw [Finset.card_image_of_injective _ ?_]
    intro p q h
    apply hv.mul_left_cancel
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  let xs := ((R.erase 0).sort (· ≤ ·)).reverse
  have hlen : xs.length + 1 = Q.card := by
    rw [show xs.length = (R.erase 0).card by simp [xs], Finset.card_erase_of_mem hR₀, ← hRcard]
    have := Finset.card_pos.mpr ⟨0, hR₀⟩
    omega
  have hxs : xs.Pairwise (· > ·) := List.pairwise_reverse.mpr (Finset.sortedLT_sort _).pairwise
  have hlist : (0 :: xs).toFinset = R := by
    rw [List.toFinset_cons, show xs.toFinset = R.erase 0 by simp [xs], Finset.insert_erase hR₀]
  have hbound (j : ℕ) (hj : j ∈ xs) : 0 < j ∧ j < e := by
    have hj' : j ∈ R.erase 0 := by simpa [xs] using hj
    obtain ⟨hj₀, hjR⟩ := Finset.mem_erase.mp hj'
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hjR
    exact ⟨Nat.pos_of_ne_zero hj₀, ZMod.val_lt _⟩
  have hlift (j : ℕ) (hj : j ∈ 0 :: xs) :
      ∃ p ∈ Q, ((u.val : ℕ) : ZMod e) * p = (j : ZMod e) := by
    have hj' : j ∈ R := hlist ▸ List.mem_toFinset.mpr hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj'
    exact ⟨p, hp, (ZMod.natCast_zmod_val _).symm⟩
  refine ⟨xs, hlen, hxs, hbound, ?_, hlift, fun p hp => ?_⟩
  · intro h
    obtain ⟨q, hq, hqc⟩ := power_list_lifts hlift 6 c h
    exact hmiss ((hv.mul_left_cancel (hqc.trans hbc.symm)) ▸ hq)
  · apply List.mem_toFinset.mp
    rw [hlist]
    exact Finset.mem_image_of_mem _ hp

/-- Periodicity by eleven eliminates the four extra literal inputs at order
twenty-two. The actual quotient has an aperiodic input support. -/
theorem boost22_noEleven {u : Fin 28} {Q : Finset (ZMod 22)} {xs : List ℕ}
    (hu : u.val.Coprime 22) (haper : Aperiodic (sumFinset (fun _ : Fin 6 => Q)))
    (hxs : xs ∈ sixLevels 22 2 3)
    (hlift : ∀ j ∈ 0 :: xs, ∃ p ∈ Q, ((u.val : ℕ) : ZMod 22) * p = (j : ZMod 22))
    (hfull : ∀ p ∈ Q, (((u.val : ℕ) : ZMod 22) * p).val ∈ 0 :: xs) :
    11 ∉ xs := by
  intro h11
  have hv := (ZMod.isUnit_iff_coprime u.val 22).mpr hu
  have hsub : (11 : ZMod 22) +ᵥ Q ⊆ Q := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_vadd_finset.mp hw
    let j := (((u.val : ℕ) : ZMod 22) * p).val
    have hj := hfull p hp
    change j ∈ 0 :: xs at hj
    obtain ⟨q, hq, hsum⟩ := hlift _ (boost22_period hxs h11 j hj)
    have hq' : (11 : ZMod 22) + p = q := by
      apply hv.mul_left_cancel
      rw [mul_add, boost22_unit_fixed u hu, hsum, ZMod.natCast_mod, Nat.cast_add,
        show (j : ZMod 22) = ((u.val : ℕ) : ZMod 22) * p from ZMod.natCast_zmod_val _]
      norm_num [add_comm]
    change (11 : ZMod 22) + p ∈ Q
    exact hq'.symm ▸ hq
  have hperiod := Finset.eq_of_subset_of_card_le hsub (Finset.card_vadd_finset _ _).ge
  have hap := aperiodic_initial (fun _ : Fin 6 => Q) haper 1 (by decide)
  have hQaper : Aperiodic Q := by
    change Aperiodic (0 + Q) at hap
    rwa [zero_add] at hap
  exact (by decide : (11 : ZMod 22) ≠ 0) (hQaper 11 hperiod)

end Erdos361.Row20
