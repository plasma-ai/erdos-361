module

public import Erdos361.Certificates.Row16FloorSmall.Data
public import Erdos361.Certificates.Row16G15Small.Sound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Interpret the checked floor-rounded small-order support tests -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row16FloorSmall

open Row16G15Small (support_level cast_eq_of_mod)

/-- Finite near and rare companion sets account for all labels outside the immediate hits. -/
def FloorSupport {e : ℕ} (C : Finset (ZMod e)) (b : ZMod e) : Prop :=
  ∃ near rare : Finset (ZMod e), near.card ≤ 4 ∧ rare.card ≤ 1 ∧ ∀ r ≠ 0,
    (∃ c ∈ C, c + r = b) ∨
      (r ∈ near ∧ ∃ c ∈ C, c + 2 • r = b) ∨
      (r ∈ rare ∧ (∃ g : ℕ, 0 < g ∧ g ≤ 4 ∧ ∃ c ∈ C, c + g • r = b) ∧
        ∃ h : ℕ, 4 ≤ h ∧ h ≤ 6 ∧ h • r = b)

private theorem tailHit_sound {e : ℕ} [NeZero e] {C : Finset (ZMod e)} {b r : ZMod e}
    {E : List ℕ} {h : ℕ} (hE : ∀ c ∈ 0 :: E, (c : ZMod e) ∈ C)
    (hh : tailHit e b.val E r.val h = true) : ∃ c ∈ C, c + h • r = b := by
  obtain ⟨c, hc, hh⟩ := List.any_eq_true.mp hh
  have heq : ((c + h * r.val : ℕ) : ZMod e) = b := cast_eq_of_mod (Nat.beq_eq.mp hh)
  exact ⟨(c : ZMod e), hE c hc, by
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using heq⟩

/-- Any saturated support in one checked target order supplies the two small
companion sets and their exact target words. -/
theorem floor_support_of_checked {e count : ℕ} [NeZero e] {C : Finset (ZMod e)} {b : ZMod e}
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (h : targetOK e b.val count = true) : FloorSupport C b := by
  classical
  obtain ⟨E, hlevel, hE⟩ := support_level C b hC₀ hmiss
  have hind : C.card - 1 = (e - 3) / 2 := by omega
  rw [hind] at hlevel
  simp only [targetOK, Bool.and_eq_true] at h
  have hEgood := List.all_eq_true.mp h.2 E hlevel
  simp only [supportOK, Bool.and_eq_true, decide_eq_true_eq] at hEgood
  obtain ⟨⟨hNear, hRare⟩, hRareOK⟩ := hEgood
  have hRareGood := List.all_eq_true.mp hRareOK
  let N := (nearLabels e b.val E).toFinset.image fun z : ℕ => (z : ZMod e)
  let R := (rareLabels e b.val E).toFinset.image fun z : ℕ => (z : ZMod e)
  refine ⟨N, R, Finset.card_image_le.trans ((List.toFinset_card_le _).trans hNear),
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans hRare), ?_⟩
  intro r hr
  have hval : r.val ∈ List.range' 1 (e - 1) := by
    have hp := Nat.pos_of_ne_zero fun hn => hr ((ZMod.val_eq_zero _).mp hn)
    have hlt := ZMod.val_lt r
    rw [List.mem_range'_1]
    omega
  by_cases h₁ : tailHit e b.val E r.val 1 = true
  · exact Or.inl (by simpa only [one_nsmul] using tailHit_sound hE h₁)
  have h₁' := Bool.eq_false_iff.mpr h₁
  by_cases h₂ : tailHit e b.val E r.val 2 = true
  · have hN : r.val ∈ nearLabels e b.val E :=
      List.mem_filter.mpr ⟨hval, by simp [h₁', h₂]⟩
    have hNr : r ∈ N := Finset.mem_image.mpr ⟨r.val, List.mem_toFinset.mpr hN, ZMod.natCast_zmod_val r⟩
    exact Or.inr (Or.inl ⟨hNr, tailHit_sound hE h₂⟩)
  · have h₂' := Bool.eq_false_iff.mpr h₂
    have hR : r.val ∈ rareLabels e b.val E :=
      List.mem_filter.mpr ⟨hval, by simp [h₁', h₂']⟩
    have hRr : r ∈ R := Finset.mem_image.mpr ⟨r.val, List.mem_toFinset.mpr hR, ZMod.natCast_zmod_val r⟩
    have hgood := hRareGood _ hR
    simp only [rareOK, Bool.and_eq_true] at hgood
    obtain ⟨hg, hh⟩ := hgood
    obtain ⟨g, hgmem, hg⟩ := List.any_eq_true.mp hg
    obtain ⟨h, hhmem, hh⟩ := List.any_eq_true.mp hh
    have hgRange : 0 < g ∧ g ≤ 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hgmem; omega
    have hhRange : 4 ≤ h ∧ h ≤ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hhmem; omega
    have hd : ((h * r.val : ℕ) : ZMod e) = b := cast_eq_of_mod (Nat.beq_eq.mp hh)
    refine Or.inr (Or.inr ⟨hRr, ⟨g, hgRange.1, hgRange.2, tailHit_sound hE hg⟩,
      ⟨h, hhRange.1, hhRange.2, ?_⟩⟩)
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hd

/-- The floor-rounded bound at seven covers every nonzero target. -/
theorem floor_support_seven {C : Finset (ZMod 7)} {b : ZMod 7}
    (hb : b ≠ 0) (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = 7) (hmiss : b ∉ C + C) :
    FloorSupport C b := by
  apply floor_support_of_checked hC₀ hcard hmiss (count := 4)
  apply List.all_eq_true.mp floor_data_ok (7, b.val, 4)
  have hpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb ((ZMod.val_eq_zero _).mp h)
  have hlt : b.val < 7 := ZMod.val_lt b
  interval_cases b.val <;> simp [targetRows]

/-- On multiples of sixty the only nonzero order-nine targets are three and six. -/
theorem floor_support_nine {C : Finset (ZMod 9)} {b : ZMod 9}
    (hb : b.val = 3 ∨ b.val = 6) (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = 9) (hmiss : b ∉ C + C) :
    FloorSupport C b := by
  apply floor_support_of_checked hC₀ hcard hmiss (count := 8)
  apply List.all_eq_true.mp floor_data_ok (9, b.val, 8)
  rcases hb with h | h <;> simp [targetRows, h]

end Erdos361.Certificates.Row16FloorSmall
