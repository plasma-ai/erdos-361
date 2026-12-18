module

public import Erdos361.Certificates.Row26Left.Rated0
public import Erdos361.Certificates.Row26Left.Rated1
public import Erdos361.Certificates.Row26Left.Rated2
public import Erdos361.Certificates.Row26Left.Rated3
public import Erdos361.Certificates.Row26Widths.Settings
public import Erdos361.Certificates.T6Order50.CoreData
public import Erdos361.Certificates.T6TripledWidths.CoreCoverage
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The coverage of the four rated width tables -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths T6TripledWidths

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def numerator (i : Fin 4) : ℕ := ![359, 179, 89, 71] i
def denominator (i : Fin 4) : ℕ := ![1000, 500, 250, 200] i
def records (i : Fin 4) : List (ℕ × CoreCert) := ![certs0, certs1, certs2, certs3] i

def admits (i : Fin 4) (e : ℕ) : Bool :=
  (i.val == 0 && e == 25) ||
    (Row26Widths.orders.contains e && (decide (i.val < 2) || e != 36))

def certKey (r : ℕ × CoreCert) : CoreKey := ⟨r.1, r.2.target, r.2.support⟩

private theorem records_ok (i : Fin 4) :
    (records i).all (fun r => coreOK (setting (numerator i) (denominator i) r.1) start finish r.2) = true := by
  fin_cases i
  · exact certs0_ok
  · exact certs1_ok
  · exact certs2_ok
  · exact certs3_ok

private theorem known_covered (i : Fin 4) :
    knownKeys.all (fun k => !admits i k.order || (records i).any (fun r => decide (certKey r = k))) = true := by
  fin_cases i <;> decide +kernel

private theorem fifty_covered :
    T6Order50.cores.all (fun C => certs0.any (fun r => decide (certKey r = ⟨50, 10, C⟩))) = true := by
  decide +kernel

private theorem exists_cert (i : Fin 4) {key : CoreKey}
    (hmem : key ∈ (records i).map certKey) :
    ∃ K, K.target = key.target ∧ K.support = key.support ∧
      coreOK (setting (numerator i) (denominator i) key.order) start finish K = true := by
  obtain ⟨⟨e, K⟩, hK, rfl⟩ := List.mem_map.mp hmem
  exact ⟨K, rfl, rfl, List.all_eq_true.mp (records_ok i) _ hK⟩

/-- A normalized listed core has a passing certificate at its rated order. -/
theorem of_known (i : Fin 4) {key : CoreKey} (hkey : key ∈ knownKeys)
    (he : admits i key.order = true) :
    ∃ K, K.target = key.target ∧ K.support = key.support ∧
      coreOK (setting (numerator i) (denominator i) key.order) start finish K = true := by
  have hk := List.all_eq_true.mp (known_covered i) key hkey
  simp only [he, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hk
  exact exists_cert i (List.mem_map.mpr hk)

/-- The extra order 50 uses its independent parity-core list. -/
theorem of_fifty {C : List ℕ} (hC : C ∈ T6Order50.cores) :
    ∃ K, K.target = 10 ∧ K.support = C ∧ coreOK (setting 359 1000 50) start finish K = true := by
  have h := List.all_eq_true.mp fifty_covered C hC
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  exact exists_cert 0 (List.mem_map.mpr h)

end Erdos361.Certificates.Row26Left.RatedWidths
