module

public import Erdos361.Exact.ThirteenJoinRatedCert
import all Erdos361.Exact.ThirteenJoinRatedCert
import all Erdos361.Certificates.Row26Left.RatedCover
import Mathlib.Tactic.FinCases

/-! # Strict rated widths on both ends of each cell -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths T6TripledWidths

/-- Every listed cell has a strict margin at its two endpoints. -/
def StrictRange (st : Setting) (K : CoreCert) : Prop :=
  ∀ cs ∈ K.cases, ∀ c ∈ cs, ∀ q ∈ [c.s0, c.s1],
    SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) = false

/- The right endpoint of each cell is the previously checked final cutoff.
Only the left loads require an additional rational comparison. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem strict_range_records (i : Fin 4) :
    (records i).all (fun r =>
      let st := setting (numerator i) (denominator i) r.1
      r.2.cases.all fun cs => cs.all fun c =>
        !(SQ.le (SQ.nsmul c.divisor (st.bench.at c.s0)) (c.load st c.s0)) &&
          c.s1.num == finish.num && c.s1.denPred == finish.denPred) = true := by
  fin_cases i <;> decide +kernel

private theorem exists_strict_range (i : Fin 4) {key : CoreKey}
    (hmem : key ∈ (records i).map certKey) :
    ∃ K, K.target = key.target ∧ K.support = key.support ∧
      coreOK (setting (numerator i) (denominator i) key.order) start finish K = true ∧
      StrictRange (setting (numerator i) (denominator i) key.order) K := by
  obtain ⟨⟨e, K⟩, hK, rfl⟩ := List.mem_map.mp hmem
  refine ⟨K, rfl, rfl, List.all_eq_true.mp (records_ok i) _ hK, ?_⟩
  intro cs hcs c hc q hq
  have h := List.all_eq_true.mp (strict_range_records i) _ hK
  have hc' := List.all_eq_true.mp (List.all_eq_true.mp h cs hcs) c hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hc'.1.1
  rw [List.mem_singleton.mp hq, show c.s1 = finish by
    exact congrArg₂ NQ.mk hc'.1.2 hc'.2]
  have hright := List.all_eq_true.mp (strict_records i) _ hK
  simpa only [certKey, Bool.not_eq_true'] using
    List.all_eq_true.mp (List.all_eq_true.mp hright cs hcs) c hc

theorem strict_range_known (i : Fin 4) {key : CoreKey} (hkey : key ∈ knownKeys)
    (he : admits i key.order = true) :
    ∃ K, K.target = key.target ∧ K.support = key.support ∧
      coreOK (setting (numerator i) (denominator i) key.order) start finish K = true ∧
      StrictRange (setting (numerator i) (denominator i) key.order) K := by
  have hk := List.all_eq_true.mp (known_covered i) key hkey
  simp only [he, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hk
  exact exists_strict_range i (List.mem_map.mpr hk)

theorem strict_range_fifty {C : List ℕ} (hC : C ∈ T6Order50.cores) :
    ∃ K, K.target = 10 ∧ K.support = C ∧ coreOK (setting 359 1000 50) start finish K = true ∧
      StrictRange (setting 359 1000 50) K := by
  have h := List.all_eq_true.mp fifty_covered C hC
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  exact exists_strict_range 0 (List.mem_map.mpr h)

end Erdos361.Certificates.Row26Left.RatedWidths
