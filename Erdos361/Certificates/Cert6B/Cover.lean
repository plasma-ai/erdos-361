module

public import Erdos361.Certificates.Cert6B.Rows
import Erdos361.Certificates.Cert6B.Data
import Erdos361.Certificates.Cert6B.Sound

/-! # Certified order-nine bound for all saturated receiver supports -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The dual table contains all distinct admissible supports. -/
private theorem branches_cover : (branches.map fun (p, _) => p.toFinset).toFinset = supports := by
  decide +kernel

/-- **Certificate 6.B.** The receiver LP bounds the shifted zero mass and
all positive nonzero masses of an admissible order-nine support at target three. -/
theorem orderNineCap (Q : Finset ℕ) (m : ℕ → ℝ) (hQ : Q ⊆ {1, 2, 4, 5, 6, 7, 8})
    (h12 : ¬ (1 ∈ Q ∧ 2 ∈ Q)) (h48 : ¬ (4 ∈ Q ∧ 8 ∈ Q)) (h57 : ¬ (5 ∈ Q ∧ 7 ∈ Q))
    (hm : ∀ r, 0 ≤ m r) (hzero : m 0 ≤ 1 / 3) (hcap : ∀ r ∈ Q, m r ≤ 11 / 26)
    (hword : ∀ w : List ℕ, 2 ≤ w.length → w.length ≤ 7 → w.sum % 9 = 3 →
      (∀ r ∈ w, r ∈ Q) → m 0 + (w.map m).sum ≤ 1 / 3 + max 0 ((w.length : ℝ) * (11 / 26) - 1)) :
    m 0 + ∑ r ∈ Q, m r ≤ 94 / 117 := by
  have hmem : Q ∈ supports :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ, h12, h48, h57⟩
  obtain ⟨⟨p, rows⟩, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (branches_cover ▸ hmem))
  have hdata := List.all_eq_true.mp branches_ok (p, rows) hp
  have hbound := dualOK_sound hdata (show ReceiverRows p.toFinset m from ⟨hm, hzero, hcap, hword⟩)
  have hno : 0 ∉ p.toFinset := fun hz => by simpa using hQ hz
  simpa only [Finset.sum_insert hno] using hbound

end Erdos361.Certificates.Cert6B
