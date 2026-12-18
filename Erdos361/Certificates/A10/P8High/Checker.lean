module

public import Erdos361.Certificates.RankHigh.Checker
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Exact small-index ranks for the P8 high top window -/

@[expose] public section

namespace Erdos361.Certificates.A10.P8High

open RankHigh

/-- Stabilizer order, top label count, and shortened label count. -/
abbrev Rank := ℕ × ℕ × ℕ

/-- The left scale of the high top-window interval. -/
def lower : NQ := NQ.ofFrac 3 28

/-- The right scale of the high top-window interval. -/
def upper : NQ := NQ.ofFrac 1 8

/-- The admissible small orders and nested ranks in the mixed word. -/
def ranks : List Rank :=
  (List.range 15).flatMap fun e =>
    if Nat.ble 7 e && !Nat.beq (Nat.mod 60 e) 0 then
      (List.range e).flatMap fun k₀ =>
        ((List.range (Nat.succ k₀)).filter fun k₁ =>
          Nat.blt 0 k₁ && Nat.ble (Nat.add (Nat.mul 3 k₀) k₁) (Nat.add e 2)).map
          fun k₁ => (e, k₀, k₁)
    else []

/-- An affine upper bound of e / 28 on the total count in units of n / e. -/
def rankGate (r : Rank) : Gate :=
  ⟨NQ.ofNat (Nat.sub r.2.1 r.2.2), NQ.ofNat r.2.2,
    NQ.ofFrac r.1 28, NQ.ofFrac (Nat.sub r.2.1 r.2.2) 7⟩

/-- Check complete enumeration and both endpoints of every rank case. -/
def ranksOK (data : List Rank) : Bool :=
  data == ranks && data.all (fun r => (rankGate r).check lower upper)

/-- Every bounded mixed index in the stipulated range satisfies the top-window cap. -/
theorem rank_sound {data : List Rank} (h : ranksOK data = true) {e k₀ k₁ : ℕ}
    (he₀ : 7 ≤ e) (he₁ : e < 15) (h60 : ¬ e ∣ 60) (hk₁ : 0 < k₁) (hord : k₁ ≤ k₀)
    (hrank : 3 * k₀ + k₁ ≤ e + 2) {a : ℝ} (ha₀ : 3 / 28 ≤ a) (ha₁ : a ≤ 1 / 8) :
    a * k₁ + (1 / 7 - a) * (k₀ - k₁) ≤ (e : ℝ) / 28 := by
  have hk₀ : k₀ < e := by omega
  have hmod : 60 % e ≠ 0 := fun hn => h60 (Nat.dvd_of_mod_eq_zero hn)
  have hm : (e, k₀, k₁) ∈ ranks := by
    have horder : Nat.ble 7 e = true := Nat.ble_eq.mpr he₀
    have htarget : Nat.beq (Nat.mod 60 e) 0 = false := by
      cases ht : Nat.beq (Nat.mod 60 e) 0
      · rfl
      · exact (hmod (Nat.beq_eq.mp ht)).elim
    simp only [ranks, List.mem_flatMap, List.mem_range]
    refine ⟨e, he₁, ?_⟩
    simp only [horder, htarget, Bool.not_false, Bool.and_self, ite_true, List.mem_flatMap,
      List.mem_range, List.mem_map]
    refine ⟨k₀, hk₀, k₁, ?_, rfl⟩
    simp [List.mem_filter, Nat.blt_eq, Nat.ble_eq, hk₁, hrank, Nat.lt_succ_iff, hord]
  obtain ⟨hdata, hgates⟩ := Bool.and_eq_true_iff.mp h
  have hdata' : data = ranks := beq_iff_eq.mp hdata
  rw [← hdata'] at hm
  have hcheck := List.all_eq_true.mp hgates (e, k₀, k₁) hm
  have hgate := Gate.check_sound hcheck (c := a)
    (by simpa [lower, NQ.val_ofFrac] using ha₀) (by simpa [upper, NQ.val_ofFrac] using ha₁)
  norm_num [rankGate, Gate.Holds, NQ.val_ofNat, NQ.val_ofFrac, Nat.cast_sub hord] at hgate
  linarith

end Erdos361.Certificates.A10.P8High
