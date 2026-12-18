module

public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Endpoint ranks for the bounded mixed fourth word -/

@[expose] public section

namespace Erdos361.Certificates.Row20FourSlots

private theorem rankEndpoints_check : ∀ (e : Fin 25) (r : Fin 9), ¬ e.val ∣ 420 →
    3 * r.val + 1 ≤ e.val + 2 → (e.val = 9 → r.val ≤ 2) →
    let q := min r.val (e.val + 2 - 3 * r.val)
    56 * (660 * r.val + 522 * q) ≤ 3 * 6160 * e.val ∧
      56 * (781 * r.val + 280 * q) ≤ 3 * 6160 * e.val := by decide +kernel

/-- For each top rank, its largest possible donor rank suffices at both endpoints.
The sole failing top rank before the order-nine exclusion is `(9, 3)`. -/
theorem rankEndpoints {e r q : ℕ} (he : e < 25) (hclass : ¬ e ∣ 420) (hq : 0 < q)
    (hnested : q ≤ r) (hrank : 3 * r + q ≤ e + 2) (hnine : e = 9 → r ≤ 2) :
    56 * (660 * r + 522 * q) ≤ 3 * 6160 * e ∧
      56 * (781 * r + 280 * q) ≤ 3 * 6160 * e := by
  have hrFin : r < 9 := by omega
  have hr' : 3 * r + 1 ≤ e + 2 := by omega
  obtain ⟨hL, hR⟩ := rankEndpoints_check ⟨e, he⟩ ⟨r, hrFin⟩ hclass hr' hnine
  change 56 * (660 * r + 522 * min r (e + 2 - 3 * r)) ≤ 3 * 6160 * e at hL
  change 56 * (781 * r + 280 * min r (e + 2 - 3 * r)) ≤ 3 * 6160 * e at hR
  have hq' : q ≤ min r (e + 2 - 3 * r) := le_min hnested (by omega)
  exact ⟨by omega, by omega⟩

end Erdos361.Certificates.Row20FourSlots
