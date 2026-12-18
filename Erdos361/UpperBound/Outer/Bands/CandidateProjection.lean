module

public import Erdos361.UpperBound.Outer.Bands.CandidateTwoClass
public import Erdos361.UpperBound.Outer.Rows

/-! # Top projections supported on two classes -/

@[expose] public section

namespace Erdos361

/-- A missing index `d` with at most two classes in the top projection gives the band
semigroup count with error at most six. The projected residue set contains zero, so all
nonzero projected labels must agree. -/
theorem semigroupPrefixCard_le_of_twoProjectedClasses {S : AddSubmonoid ℕ} {n x d k : ℕ}
    {s : ℝ} (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hxmin : ∀ m ∈ S, 0 < m → x ≤ m) (hdx : d ∣ x)
    (hd0 : 0 < d) (hdn : ¬ d ∣ n) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hcard : ((rowResidues S x ⌊s * n⌋₊).image (ZMod.cast : ZMod x → ZMod d)).card ≤ 2) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 6 := by
  classical
  let E := ⌊s * n⌋₊
  let D := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod d)
  have hmem (m : ℕ) (hmS : m ∈ S) (hmE : m ≤ E) : (m : ZMod d) ∈ D := by
    have h := Finset.mem_image_of_mem (ZMod.cast : ZMod x → ZMod d) (natCast_mem_rowResidues hmS hmE)
    rwa [ZMod.cast_natCast hdx] at h
  have hzero : (0 : ZMod d) ∈ D := by simpa using hmem 0 S.zero_mem (Nat.zero_le E)
  refine semigroupPrefixCard_le_of_twoClass hk hs hs' hn hxS hx hxmin hdx hd0 hdn hdiv ?_
  intro X hXS _ hXE hdX m hmS _ hmE hdm
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  by_contra hne
  have hX0 : (X : ZMod d) ≠ 0 := fun h => hdX ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hm0 : (m : ZMod d) ≠ 0 := fun h => hdm ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hsub : ({0, (X : ZMod d), (m : ZMod d)} : Finset (ZMod d)) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hzero
    · exact hmem X hXS hXE
    · exact hmem m hmS hmE
  have hcount := (Finset.card_le_card hsub).trans hcard
  have hthree : ({0, (X : ZMod d), (m : ZMod d)} : Finset (ZMod d)).card = 3 := by
    have h₀ : (0 : ZMod d) ∉ ({(X : ZMod d), (m : ZMod d)} : Finset (ZMod d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hX0.symm, hm0.symm⟩
    have h₁ : (X : ZMod d) ∉ ({(m : ZMod d)} : Finset (ZMod d)) := by
      exact fun hm => hne (Finset.mem_singleton.mp hm).symm
    rw [Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₁, Finset.card_singleton]
  omega

end Erdos361
