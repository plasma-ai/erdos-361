module

public import Erdos361.Certificates.T6Dense.Deep
import Erdos361.Certificates.T6Dense.Small
import Erdos361.Certificates.T6Dense.Deep23_1
import Erdos361.Certificates.T6Dense.Deep24_12
import Erdos361.Certificates.T6Dense.Deep25_5
import Erdos361.Certificates.T6Dense.Deep26_2
import Erdos361.Certificates.T6Dense.Deep27_3
import Erdos361.Certificates.T6Dense.Deep27_9
import Erdos361.Certificates.T6Dense.Deep29_1

/-! # Dense supports inherited from multiples of 4620 -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def largePairs : List (ℕ × ℕ) :=
  [(23, 1), (24, 12), (25, 5), (26, 2), (27, 3), (27, 9), (29, 1)]

private theorem largePairs_complete : (List.range 31).all (fun d => (List.range 31).all fun b =>
    !(Nat.ble 20 d && Nat.blt 0 b && Nat.blt b d &&
      Nat.beq (Nat.mod d b) 0 && Nat.beq (Nat.mod b (Nat.gcd d 4620)) 0) ||
      largePairs.contains (d, b)) = true := by
  decide +kernel

/-- The support certificate on multiples of 4620 at the join. The nonzero widths
satisfy the pure and target-word inequalities, and zero pays no extra deduction. -/
theorem inherited_anchor_width {d b : ℕ} (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbd : b ∣ d) (hgcd : d.gcd 4620 ∣ b)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    {w : ℕ → ℝ} (hw : WidthsHold d b E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  by_cases hsmall : d ≤ 19
  · exact small_anchor_width hd₀ hsmall hb₀ hb₁ hbd hgcd hE hadm hw
  have hlarge : 20 ≤ d := by omega
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp largePairs_complete d
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))
  have hcond : (Nat.ble 20 d && Nat.blt 0 b && Nat.blt b d &&
      Nat.beq (Nat.mod d b) 0 && Nat.beq (Nat.mod b (Nat.gcd d 4620)) 0) = true := by
    simp [hlarge, hb₀, hb₁]
    exact ⟨Nat.mod_eq_zero_of_dvd hbd, Nat.mod_eq_zero_of_dvd hgcd⟩
  have hp : (d, b) ∈ largePairs := by simpa [hcond] using hpair
  simp only [largePairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact deep23_1_width hE hadm hw
  · exact deep24_12_width hE hadm hw
  · exact deep25_5_width hE hadm hw
  · exact deep26_2_width hE hadm hw
  · exact deep27_3_width hE hadm hw
  · exact deep27_9_width hE hadm hw
  · exact deep29_1_width hE hadm hw

/-- The inherited support widths give the clipped bound at any physical counting cutoff. -/
theorem inherited_clipped_width {d b : ℕ} (hd₀ : 8 ≤ d) (hd₁ : d ≤ 30)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbd : b ∣ d) (hgcd : d.gcd 4620 ∣ b)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    {w : ℕ → ℝ} (hw : WidthsHold d b E w) {s : ℝ} :
    ((E.card : ℝ) + 1) * s ≤
      d * ((benchmark : ℝ) + max 0 (s - anchor)) + ∑ r ∈ E, w r :=
  clipped_width_of_anchor (by omega) hE (inherited_anchor_width hd₀ hd₁ hb₀ hb₁ hbd hgcd hE hadm hw)

end Erdos361.Certificates.T6Dense
