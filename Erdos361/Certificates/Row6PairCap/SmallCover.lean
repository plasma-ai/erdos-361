module

public import Erdos361.Certificates.Cert6C.Domain
public import Erdos361.Certificates.Row6PairCap.BoundedSound
public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.Certificates.Row6PairCap.LargeSound
public import Erdos361.Certificates.Row6PairCap.Rows
import Erdos361.Certificates.Row6PairCap.Cover
import Erdos361.Certificates.Row6PairCap.SmallTables
import Erdos361.Certificates.Row6PairCap.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The row 6 pair-cap tables of the small-scale classes

Every small-scale class `(l, C)` has a checked order-thirteen receiver table and passes the rank
tables, so the receiver rows bound the masses by `13 · 3/28`, every bounded order outside the
divisors of `4620` has a checked rank index, and the large-order envelope stays below `3/28`. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (Branch blockOK domainOK halfSupports eligible exists_branch_of_coverOK)

/-- The bounds of a small-scale class used by its pair cap: a positive least scale `l` at most
the cutoff, a tail height `C` in `[0, 1 - 37/84)`, and `l ≤ (1 - C)/2 ≤ 37/84`. -/
theorem smallClass_bounds {l C : NQ} (hlC : (l, C) ∈ smallClasses) :
    0 < (l.val : ℝ) ∧ (l.val : ℝ) ≤ 37 / 84 ∧ 0 ≤ (C.val : ℝ) ∧ (C.val : ℝ) < 1 - 37 / 84 ∧
      (l.val : ℝ) ≤ (1 - C.val) / 2 ∧ (1 - (C.val : ℝ)) / 2 ≤ 37 / 84 := by
  simp only [smallClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hlC
  rcases hlC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals norm_num [NQ.val, NQ.den]

/-- **The order-thirteen receiver cap** of a small-scale class. -/
theorem receiverCap_of_mem {l C : NQ} (hlC : (l, C) ∈ smallClasses) {T Q : Finset ℕ}
    {m : ℕ → ℝ} (hT : T ∈ halfSupports 13) (hQ : Q ⊆ eligible 13 T)
    (h : ReceiverRows 13 T.toList Q.toList l.val C.val m) :
    ∑ r ∈ insert 0 Q, m r ≤ (13 : ℝ) * (3 / 28) := by
  rw [← smallTables_classes] at hlC
  obtain ⟨⟨lC, table⟩, hmem, hfst⟩ := List.mem_map.mp hlC
  obtain rfl : lC = (l, C) := hfst
  have hok := List.all_eq_true.mp smallTables_ok _ hmem
  simp only [tableOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hdom, hcov⟩, hrows⟩ := hok
  obtain ⟨block, hb, t, q, rows, hbr, ht, hq⟩ :=
    exists_branch_of_coverOK (by decide) (by decide) hdom hcov hT hQ
  have hrows' : ReceiverRows 13 t q l.val C.val m :=
    receiverRows_of_toFinset (t := T.toList) (q := Q.toList) (by simpa using ht.symm)
      (by simpa using hq.symm) h
  have hbranch : receiverOK 13 t q l C rows = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hrows block hb) _ hbr
  simpa only [hq, Nat.cast_ofNat] using receiverOK_sound hbranch hrows'

/-- Every bounded order outside the divisors of `4620` has a checked rank index at a
small-scale class. -/
theorem boundedIndex_of_mem {l C : NQ} (hlC : (l, C) ∈ smallClasses) {e : ℕ} (he₀ : 17 ≤ e)
    (he₁ : e ≤ 199) (hodd : Odd e) (hmiss : ¬ e ∣ 4620) :
    ∃ i : Index, i.e = e ∧ IndexValid l.val C.val i := by
  have hok := List.all_eq_true.mp smallRanks_ok _ hlC
  simp only [Bool.and_eq_true] at hok
  have he : e ∈ indices.map Index.e := indices_e ▸ mem_indexRange he₀ he₁ hodd hmiss
  obtain ⟨i, hi, he⟩ := List.mem_map.mp he
  exact ⟨i, he, indexOK_sound (List.all_eq_true.mp hok.1 _ hi)⟩

/-- The large-order integral envelope of a small-scale class stays below `3/28` on the whole
rank interval. -/
theorem largeEnvelope_of_mem {l C : NQ} (hlC : (l, C) ∈ smallClasses) {z : ℝ} (hz : 0 ≤ z)
    (hz' : z ≤ 5 / 18) :
    (37 / 84 - (l.val : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (37 / 84 - classRankStep 105 201 399 40 l.val (1 - (C.val : ℝ)) t)) +
      (5 / 9 - 2 * z) * (37 / 84 - (1 - (C.val : ℝ)) / 2) ≤ 3 / 28 := by
  have hok := List.all_eq_true.mp smallRanks_ok _ hlC
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hl, _, hC, _, hp⟩ := smallClass_bounds hlC
  exact bandsOK_sound hok.2 hl (by linarith) hp hz hz'

end Erdos361.Certificates.Row6PairCap
