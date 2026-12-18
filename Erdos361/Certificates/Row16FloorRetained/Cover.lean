module

public import Erdos361.Certificates.Row16FloorRetained.Sound
public import Mathlib.Order.Interval.Finset.Nat
import Erdos361.Certificates.Row16FloorRetained.Data
import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.Certificates.Dense.Sound

/-! # The late retained-prefix certificate covers every eligible support -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorRetained

/-- The five normalized order-target pairs with width packings. -/
def Target (d b : ℕ) : Prop :=
  (d = 8 ∧ b = 4) ∨ (d = 9 ∧ b = 3) ∨ (d = 11 ∧ b = 1) ∨
    (d = 13 ∧ b = 1) ∨ (d = 14 ∧ b = 2)

/-- All admissible normalized supports satisfy the certified width bound. -/
theorem retained_cap {d b : ℕ} {E : Finset ℕ} (hT : Target d b)
    (hE : E ⊆ Finset.Ioo 0 d)
    (hpair : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, (x + y) % d ≠ b)
    (htriple : tripleRequired d = true →
      ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, ∀ z ∈ insert 0 E, (x + y + z) % d ≠ b) :
    Cap d b E := by
  classical
  let L := E.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := Dense.sort_pairwise E
  have htrans {r : ℕ} (hr : r ∈ 0 :: L) : r ∈ insert 0 E := by
    simpa only [L, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hr
  have hrange (r : ℕ) (hr : r ∈ L) : 0 < r ∧ r < d :=
    Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hr))
  have hgen := Row17Dense.mem_level L hsorted hrange
    (fun x hx y hy => hpair x (htrans hx) y (htrans hy))
  have hlen : L.length < d := by
    have hcard := Finset.card_le_card hE
    rw [Nat.card_Ioo] at hcard
    have hsize : L.length = E.card := by simp [L]
    have hd : 0 < d := by rcases hT with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    omega
  have hlevel : L ∈ eligible d b := by
    rw [eligible, List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨L.length, List.mem_range.mpr hlen, hgen⟩, ?_⟩
    cases h : tripleRequired d with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, tripleOK, List.all_eq_true]
      intro x hx y hy z hz
      rw [Bool.not_eq_true', ← Bool.not_eq_true]
      intro hEq
      exact htriple h x (htrans hx) y (htrans hy) z (htrans hz) (Nat.eq_of_beq_eq_true hEq)
  have hL : L.toFinset = E := by simp [L]
  have hN : L.Nodup := Finset.sort_nodup _ _
  rw [← hL]
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact @checkRows_sound 8 4 (by decide) _ _ data8_ok L hlevel hN
  · exact @checkRows_sound 9 3 (by decide) _ _ data9_ok L hlevel hN
  · exact @checkRows_sound 11 1 (by decide) _ _ data11_ok L hlevel hN
  · exact @checkRows_sound 13 1 (by decide) _ _ data13_ok L hlevel hN
  · exact @checkRows_sound 14 2 (by decide) _ _ data14_ok L hlevel hN

end Erdos361.Certificates.Row16FloorRetained
