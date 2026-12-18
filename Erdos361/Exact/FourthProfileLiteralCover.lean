module

public import Erdos361.Exact.FourthProfileLiteralCost
public import Erdos361.Exact.FourthProfileLiteralChecks
import all Erdos361.Certificates.LiteralConductor.CoverSound
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-! # Full labels in the literal conductor cover -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.LiteralConductor

/-- The conclusion is invariant under both normalizations of the target. -/
def LiteralFull {d : ℕ} (z : ZMod d → ℝ) : Prop :=
  ∃ r, z r = 7 / 30 ∧ ∀ x : ZMod d, ∃ j : ℕ, j • r = (9 : ℕ) • x

private theorem literal_tight_case {d b : ℕ} [NeZero d] {levels : ℕ → List (List ℕ)}
    {certs : ℕ → List Cert} (hc : CheckedCase d b levels certs)
    (hcheck : ∀ k, (certs k).all (literalTight d) = true) {T : Finset (ZMod d)}
    (h0 : 0 ∉ T) (hadm : (b : ZMod d) ∉ insert 0 T + insert 0 T + insert 0 T)
    {z : ZMod d → ℝ} (hw : WidthsHold d b T z) (hp : ∀ r ∈ T, 0 < z r)
    (hm : (d : ℝ) / 30 ≤ ∑ r, z r) : LiteralFull z := by
  have hs := natSupport_mem h0 hadm hc.empty hc.grow
  obtain ⟨c, hc', u, _, hu, ht⟩ := exists_twist (hc.cover _) hs
  have hdual := List.all_eq_true.mp (hc.duals _) c hc'
  have hrange : ∀ r ∈ c.support, r < d := by
    have hs := hdual
    simp only [certOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hs
    exact fun r hr => (hs.1.1.1.2 r hr).2
  have himage := image_twist ht
  simp only [unitOK, Bool.and_eq_true, Nat.beq_eq, Nat.mul_eq] at hu
  have hcop : Nat.Coprime u d := hu.1
  rw [sum_twist hw hcop hrange himage] at hm
  have hpos (r : ℕ) (hr : r ∈ c.support) : 0 < z ((u : ZMod d) * r) := by
    apply hp
    rw [← himage]
    exact Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩
  obtain ⟨r, k, hz, hk⟩ := literal_tight_site hdual (List.all_eq_true.mp (hcheck _) c hc')
    (wordBounds hw hcop hu.2 hrange himage) hpos hm
  refine ⟨(u : ZMod d) * r, hz, ?_⟩
  intro x
  have hcast : (k : ZMod d) * r = 9 := by
    simpa using (ZMod.natCast_eq_natCast_iff (k * r) 9 d).mpr hk
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime u d).mpr hcop
  refine ⟨((k : ZMod d) * (↑v⁻¹ : ZMod d) * x).val, ?_⟩
  rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← hv]
  calc
    _ = ((k : ZMod d) * r) * ((↑v⁻¹ : ZMod d) * ↑v) * x := by ring
    _ = _ := by simp [hcast]

theorem literal_tight_width {d b : ℕ} [NeZero d] (he : (d, b) ∈ literalCases)
    {T : Finset (ZMod d)} (h0 : 0 ∉ T)
    (hadm : (b : ZMod d) ∉ insert 0 T + insert 0 T + insert 0 T)
    {z : ZMod d → ℝ} (hw : WidthsHold d b T z) (hp : ∀ r ∈ T, 0 < z r)
    (hm : (d : ℝ) / 30 ≤ ∑ r, z r) : LiteralFull z := by
  simp only [literalCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact literal_tight_case checkedCase16_4 literal_tight_16_4 h0 hadm hw hp hm
  · exact literal_tight_case checkedCase16_8 literal_tight_16_8 h0 hadm hw hp hm
  · exact literal_tight_case checkedCase18_6 literal_tight_18_6 h0 hadm hw hp hm
  · exact literal_tight_case checkedCase24_12 literal_tight_24_12 h0 hadm hw hp hm
  · exact literal_tight_case checkedCase25_5 literal_tight_25_5 h0 hadm hw hp hm
  · exact literal_tight_case checkedCase27_3 literal_tight_27_3 h0 hadm hw hp hm
  · exact literal_tight_case checkedCase27_9 literal_tight_27_9 h0 hadm hw hp hm

end Erdos361.Certificates.LiteralConductor
