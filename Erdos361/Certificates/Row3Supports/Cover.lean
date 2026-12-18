module

public import Erdos361.Certificates.Row3Supports.Sound
import Erdos361.Certificates.Row3Supports.All
import Mathlib.Tactic.IntervalCases

/-! # The support cases of the power caps of row 3: the cover

Every support case of `Row3Caps.supports` other than `(h, e, j) = (9, 8, 1)` is checked: its
target normalizes to a checked target, and every support at it, with every label `w`, bounds
the label masses by `μ e` given the facts of the row. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row3Supports

theorem mem_keys {h e j : ℕ} (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9) (hsupp : (e, j) ∈ Row3Caps.supports h)
    (hne : (h, e, j) ≠ (9, 8, 1)) : (h, e, j) ∈ keys := by
  simp only [keys, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨h, by interval_cases h <;> simp, (e, j), hsupp, rfl⟩, hne⟩

/-- **The support cases of the power caps.** At arity `6 ≤ h ≤ 9`, let `(e, j)` be a support case
of `Row3Caps.supports` other than `(9, 8, 1)`, and let `b ≠ 0` be a multiple of
`gcd(e, 60060)`. Then a unit `u` normalizes `b` such that, for every `B ∋ 0` of `j` residues
with `u b ∉ h B` and `2 j ≤ |2 B| + 1`, every `w ∈ B` and every occupied set `E` of nonzero
labels, the facts of the row bound the label masses by `μ e = 3 e/55`. -/
theorem support_mass_le {h e j : ℕ} (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9)
    (hsupp : (e, j) ∈ Row3Caps.supports h) (hne : (h, e, j) ≠ (9, 8, 1)) [NeZero e]
    {b : ZMod e} (hb : b ≠ 0) (hdiv : Nat.gcd 60060 e ∣ b.val) :
    ∃ u : ℕ, IsUnit (u : ZMod e) ∧ ∀ {B : Finset (ZMod e)} {w : ZMod e} {E : Finset ℕ}
      {ht m : ℕ → ℝ}, (0 : ZMod e) ∈ B → B.card = j → w ∈ B → (u : ZMod e) * b ∉ h • B →
      2 * j ≤ (2 • B).card + 1 → E ⊆ Finset.Ioo 0 e →
      Facts h e j B ((u : ZMod e) * b) w E ht m → ∑ r ∈ insert 0 E, m r ≤ 3 / 55 * e := by
  have hkey := mem_keys hh₀ hh₁ hsupp hne
  rw [← allCases_keys, List.mem_map] at hkey
  obtain ⟨c, hc, hce⟩ := hkey
  obtain ⟨hok, hchunks⟩ := allCases_ok c hc
  simp only [Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl, rfl⟩ := hce
  have hn : normalOK c.e c.targets = true := by
    simp only [caseOK, Bool.and_eq_true] at hok
    exact hok.1.2
  obtain ⟨u, hu, ht⟩ := normalOK_sound hn hb hdiv
  refine ⟨u, hu, fun h0 hcard hw hbB hgrow hE hF => ?_⟩
  rw [← ZMod.natCast_zmod_val ((u : ZMod c.e) * b)] at hbB hF
  exact caseOK_sound hok hchunks ht h0 hcard hw hbB hgrow hE hF

end Erdos361.Certificates.Row3Supports
