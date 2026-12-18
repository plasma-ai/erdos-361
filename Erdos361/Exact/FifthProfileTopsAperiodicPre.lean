module

public import Erdos361.Exact.FifthProfileTopsAperiodicPairs
public import Erdos361.UpperBound.Outer.LowBands.Band5Preliminary
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict preliminary comparison at the fifth join -/

@[expose] public section

namespace Erdos361.Reciprocal.FifthAperiodic

open Certificates.Band5Onset
open Certificates.LowBandsDense Certificates.LowBandsDense.Kernel
open Certificates.LowBandsDense.Band5ShiftedScan

private theorem margin {d : ℕ} (p : ℕ → Prop) (f : ℕ → ℝ)
    (hp : ∀ i < d, p i → 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i < d, p i → ε ≤ f i := by
  induction d with
  | zero => exact ⟨1, by norm_num, by simp⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hb⟩ := ih (fun i hi => hp i (by omega))
    by_cases hk : p k
    · refine ⟨min δ (f k), lt_min hδ (hp k (by omega) hk), ?_⟩
      intro i hi hi'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (min_le_left _ _).trans (hb i h hi')
      · exact min_le_right _ _
    · refine ⟨δ, hδ, ?_⟩
      intro i hi hi'
      exact hb i (by have : i ≠ k := fun h => hk (h ▸ hi'); omega) hi'

private theorem map_charge_eq {L : List ℕ} (hL : 0 ∉ L) (m : ℕ → ℝ) (w : ℝ) :
    L.map (charge m w) = L.map m := by
  apply List.map_congr_left
  intro i hi
  exact ite_eq_right (show i ≠ 0 from fun h => hL (h ▸ hi))

/-- With strict slack on zero, on its completed pairs, and on every coarse zero
fiber, one may increase the total mass while passing the same preliminary scan. -/
theorem preliminary_lt {d b r : ℕ} [NeZero d] {A : Finset (ZMod d)} {a : ℝ} {m z : ℕ → ℝ}
    (hA : (0 : ZMod d) ∈ A) (hb : b < d) (hb₀ : b ≠ 0)
    (hpre : PreliminaryCaps d b r (labelList A) (fun i => (massScale : ℝ) * m i))
    (hp : Physical d b r (0 :: labelList A) a m z)
    (hcheck : passesPreliminary d b r (labelList A) = true)
    (hz : m 0 < u)
    (hpair : ∀ j ∈ 0 :: labelList A, Completes d b (0 :: labelList A) 0 j → m 0 + m j < u)
    (hcoarse : ∀ e : ℕ, 2 ≤ e → e < d → e ∣ d → b % e ≠ 0 →
      ((fiber (0 :: labelList A) e 0).map m).sum < (↑(d / e) : ℝ) * (u / 2)) :
    ((0 :: labelList A).map m).sum < (d : ℝ) / 42 := by
  have hzero : 0 ∉ labelList A := fun h => (Nat.lt_irrefl 0) (labelList_range h).1
  have hnodup : (0 :: labelList A).Nodup :=
    List.nodup_cons.mpr ⟨hzero, (labelList_pairwise A).nodup⟩
  obtain ⟨δ, hδ, hδ'⟩ := margin (d := d)
    (fun j => j ∈ 0 :: labelList A ∧ Completes d b (0 :: labelList A) 0 j)
    (fun j => (u - m 0 - m j) / 2) (by
      intro j _ hj
      linarith only [hpair j hj.1 hj.2])
  obtain ⟨γ, hγ, hγ'⟩ := margin (d := d)
    (fun e => 2 ≤ e ∧ e ∣ d ∧ b % e ≠ 0)
    (fun e => (↑(d / e) : ℝ) * (u / 2) - ((fiber (0 :: labelList A) e 0).map m).sum)
    (fun e he h => sub_pos.mpr (hcoarse e h.1 he h.2.1 h.2.2))
  let ε := min (u - m 0) (min δ γ)
  have hε : 0 < ε := lt_min (sub_pos.mpr hz) (lt_min hδ hγ)
  have hε₁ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  let w := m 0 + ε
  have hw₀ : 0 ≤ w := add_nonneg (hp.mass_nonneg _ (by simp)) hε.le
  have hw : w ≤ u := by
    have : ε ≤ u - m 0 := min_le_left _ _
    unfold w
    linarith only [this]
  have hh : Completes d b (0 :: labelList A) 0 0 → 2 * w ≤ u := by
    intro h
    unfold w
    linarith only [hε₁, hδ' 0 (NeZero.pos d) ⟨by simp, h⟩]
  have hc : ∀ j ∈ 0 :: labelList A, j ≠ 0 →
      Completes d b (0 :: labelList A) 0 j → w + m j ≤ u := by
    intro j hj _ h
    unfold w
    linarith only [hε, hε₁, hδ' j (cast_mem hA hj).2 ⟨hj, h⟩]
  have hsingle := charge_single hb hb₀ hw hh hpre
  have hpre' : PreliminaryCaps d b r (labelList A)
      (fun i => (massScale : ℝ) * charge m w i) := by
    refine ⟨?_, hsingle, charge_pair hA hb hp hw₀ hw hc hpre hsingle, ?_⟩
    · intro i hi
      by_cases h : i = 0
      · subst i
        norm_num [charge, massScale, units, u] at hw ⊢
        linarith only [hw]
      simpa only [charge, ite_eq_right h] using hpre.box i hi
    intro e he he' hed hbd
    have he2 : 2 ≤ e := by
      by_contra! h
      have : e = 1 := by omega
      subst e
      exact hbd (Nat.mod_one b)
    have hdiv := Nat.dvd_of_mod_eq_zero hed
    apply band5_coarseUpper_sound he hnodup hsingle
    intro q hq
    rw [List.sum_map_mul_left]
    by_cases hq₀ : q = 0
    · subst q
      have hb' := hγ' e he' ⟨he2, hdiv, hbd⟩
      have hno : 0 ∉ fiber (labelList A) e 0 :=
        fun h => hzero (List.mem_filter.mp h).1
      have heq : fiber (0 :: labelList A) e 0 = 0 :: fiber (labelList A) e 0 := by
        simp [fiber]
      rw [ite_eq_left (by simp), heq, List.map_cons, map_charge_eq hno, List.sum_cons,
        Nat.cast_mul]
      rw [heq, List.map_cons, List.sum_cons] at hb'
      norm_num [massScale, units, u, charge, w] at hb' ⊢
      linarith only [hε₂, hb']
    have hno : 0 ∉ fiber (0 :: labelList A) e q := by simp [fiber, Ne.symm hq₀]
    rw [map_charge_eq hno]
    split
    · have hsum := hp.coarse e q he2 he' hdiv hbd hq
      have hbound := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ massScale)
      have htrim : (massScale : ℝ) * (u / 2 - a / 4) ≤ (units / 2 : ℕ) := by
        norm_num [massScale, units, u]
        linarith [hp.scale_nonneg]
      rw [Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left htrim (Nat.cast_nonneg (α := ℝ) (d / e))]
    · rename_i hno
      have habs : ∀ i ∈ 0 :: labelList A, i % e ≠ (2 * q) % e := by
        intro i hi hh
        apply hno
        exact List.any_eq_true.mpr ⟨i, hi, beq_iff_eq.mpr hh⟩
      have hsum := hp.coarseAbsent e q he2 he' hdiv hbd hq habs
      have hbound := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ massScale)
      have htrim : (massScale : ℝ) * (u / 4 + a / 4) ≤ (13 * units / 32 : ℕ) := by
        norm_num [massScale, units, u]
        linarith [hp.scale_le]
      rw [Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left htrim (Nat.cast_nonneg (α := ℝ) (d / e))]

  have hsum := passesPreliminary_sound hnodup hpre' hcheck
  rw [List.sum_map_mul_left, Nat.mul_div_assoc d (by decide : 8 ∣ units),
    List.map_cons, map_charge_eq hzero, List.sum_cons] at hsum
  rw [List.map_cons, List.sum_cons]
  norm_num [charge, w, massScale, units] at hsum
  linarith only [hsum, hε]

end Erdos361.Reciprocal.FifthAperiodic
