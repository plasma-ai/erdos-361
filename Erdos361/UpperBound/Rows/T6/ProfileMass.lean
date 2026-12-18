module

public import Erdos361.UpperBound.Rows.T6.DenseMass

import Erdos361.UpperBound.Shared.Triples

/-! # Realizing the normalized label masses of a prefix -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Shared

/-- Any positive modulus has a fixed normalized support and a realized finite
decomposition of prefix mass along the profile. -/
theorem exists_massData {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d u : ℕ} (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hd : 0 < d)
    (hu : IsUnit (u : ZMod d)) :
    ∃ E : Finset ℕ, E ⊆ Finset.Ioo 0 d ∧ Nonempty (DenseMassData U S P a s d u E) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U (fun n => denseLabels (S n) ⌊s * n⌋₊ d u)
  have hzero : (0 : ZMod d) ∈ Q := by
    obtain ⟨n, hn⟩ := hQ.exists
    rw [← hn, denseLabels]
    exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩
  let E := (Q.image ZMod.val).erase 0
  have hE : E ⊆ Finset.Ioo 0 d := by
    intro r hr
    obtain ⟨hr₀, hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hr₀, v.val_lt⟩
  have heq : insert 0 E = Q.image ZMod.val :=
    Finset.insert_erase (Finset.mem_image.mpr ⟨0, hzero, ZMod.val_zero⟩)
  have hrealize : ∀ᶠ n : ℕ in U, denseLabels (S n) ⌊s * n⌋₊ d u =
      (insert 0 E).image (Nat.cast : ℕ → ZMod d) := by
    rw [heq, Finset.image_image]
    filter_upwards [hQ] with n hn
    rw [hn]
    simp only [Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
  exact ⟨E, hE, denseMassData_of_labels hP hs hd hu hE hrealize⟩

end Erdos361.T6
