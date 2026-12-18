module

public import Erdos361.Certificates.Row17Dense.Data
public import Mathlib.Order.Interval.Finset.Nat
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.IntervalCases

/-! # Dense-prefix support cap throughout the order-seven cutoff band -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

private theorem covers_levels {d b : ℕ} (hd₀ : 7 ≤ d) (hd₁ : d ≤ 20) (hndvd : ¬ d ∣ 60)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbdiv : b ∣ d) (hgcd : d.gcd 60 ∣ b) (k : ℕ) :
    Covers d b (level d b k) := by
  interval_cases d <;> interval_cases b <;>
    first
    | exact covers7_1 k
    | exact covers8_4 k
    | exact covers9_3 k
    | exact covers11_1 k
    | exact covers13_1 k
    | exact covers14_2 k
    | exact covers16_4 k
    | exact covers16_8 k
    | exact covers17_1 k
    | exact covers18_6 k
    | exact covers19_1 k
    | exact (hndvd (by decide)).elim
    | exact False.elim ((by decide : ¬ _ ∣ _) hbdiv)
    | exact False.elim ((by decide : ¬ _ ∣ _) hgcd)

/-- All admissible normalized supports satisfy the prefix mass bound, with the unique
order-14 exception retaining residue 7 for contraction. -/
theorem densePrefix_cap {d b : ℕ} (hd₀ : 7 ≤ d) (hd₁ : d ≤ 20) (hndvd : ¬ d ∣ 60)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbdiv : b ∣ d) (hgcd : d.gcd 60 ∣ b) {E : Finset ℕ}
    (hE : E ⊆ Finset.Ioo 0 d)
    (homit : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, (x + y) % d ≠ b) : Cap d b E := by
  classical
  let L := E.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := Dense.sort_pairwise E
  have hgen := mem_level (d := d) (b := b) L hsorted
    (fun x hx => Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hx)))
    (fun x hx y hy => homit x (by simpa only [L, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hx)
      y (by simpa only [L, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hy))
  have hcap : Cap d b L.toFinset :=
    @covers_levels d b hd₀ hd₁ hndvd hb₀ hb₁ hbdiv hgcd L.length L hgen (Finset.sort_nodup _ _)
  rw [show L.toFinset = E by simp [L]] at hcap
  exact @hcap

end Erdos361.Certificates.Row17Dense
