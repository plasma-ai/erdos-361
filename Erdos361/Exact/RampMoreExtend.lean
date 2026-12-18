module

public import Erdos361.Exact.RampShapePostExtend

/-! # Extending the two progressions to prefixes below two fifths -/

@[expose] public section

open scoped Classical

namespace Erdos361.Reciprocal

private theorem ramp_more_hole {m N n : ℕ} {S : AddSubmonoid ℕ} :
    m ∈ rampModelFive N n \ ((Finset.Icc 1 N).filter (· ∈ S)) ↔
      m ∈ rampModelFive N n ∧ m ∉ S := by
  rw [Finset.mem_sdiff, and_congr_right_iff]
  intro h
  obtain ⟨hl, hu, _⟩ := mem_rampModelFive.mp h
  simp [hl, hu]

/-- A shift strictly above n / 15 brings all sites below 2n / 5
back through n / 3. Keeping the shift below n / 13 ensures that
a translated site above n / 3 remains above n / 4. -/
private theorem ramp_more_translate {n : ℕ} {S : AddSubmonoid ℕ} (hn : 10000 ≤ n)
    (hh : 1000 * (rampModelFive (n / 3) n \
      ((Finset.Icc 1 (n / 3)).filter (· ∈ S))).card ≤ n) :
    ∃ x ∈ S, 5 ∣ x ∧ n < 15 * x ∧ 13 * x ≤ n := by
  by_contra! h
  let D := rampModelFive (n / 3) n \ ((Finset.Icc 1 (n / 3)).filter (· ∈ S))
  have hcard : (Finset.Ioc (n / 75) (n / 65)).card ≤ D.card := by
    refine Finset.card_le_card_of_injOn (5 * ·) ?_
      (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) he)
    intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
    apply ramp_more_hole.mpr
    dsimp only
    exact ⟨mem_rampModelFive.mpr ⟨by omega, by omega, Or.inl (dvd_mul_right _ _)⟩,
      fun hx => (h _ hx (dvd_mul_right _ _) (by omega)).not_ge (by omega)⟩
  rw [Nat.card_Ioc] at hcard
  change 1000 * D.card ≤ n at hh
  omega

/-- A single multiple of five translates each missing site above one
third to a different missing site below it. -/
theorem ramp_more_extend {N n : ℕ} {S : AddSubmonoid ℕ} (hn : 10000 ≤ n)
    (_hN : n / 3 ≤ N) (hN' : 5 * N < 2 * n)
    (hh : 1000 * (rampModelFive (n / 3) n \
      ((Finset.Icc 1 (n / 3)).filter (· ∈ S))).card ≤ n) :
    (rampModelFive N n \ ((Finset.Icc 1 N).filter (· ∈ S))).card ≤
      2 * (rampModelFive (n / 3) n \ ((Finset.Icc 1 (n / 3)).filter (· ∈ S))).card := by
  obtain ⟨x, hx, hd, hl, hu⟩ := ramp_more_translate hn hh
  let D := rampModelFive (n / 3) n \ ((Finset.Icc 1 (n / 3)).filter (· ∈ S))
  have hsub : rampModelFive N n \ ((Finset.Icc 1 N).filter (· ∈ S)) ⊆
      D ∪ D.image (· + x) := by
    intro m hm
    obtain ⟨hm, hmiss⟩ := ramp_more_hole.mp hm
    obtain ⟨hm1, hmN, hr⟩ := mem_rampModelFive.mp hm
    by_cases h : m ≤ n / 3
    · exact Finset.mem_union_left _ (ramp_more_hole.mpr
        ⟨mem_rampModelFive.mpr ⟨hm1, h, hr⟩, hmiss⟩)
    have he : m - x + x = m := Nat.sub_add_cancel (by omega)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m - x, ramp_more_hole.mpr
      ⟨mem_rampModelFive.mpr ⟨by omega, by omega, ?_⟩, ?_⟩, he⟩)
    · rcases hr with h5 | ⟨_, h5⟩
      · exact Or.inl (Nat.dvd_sub h5 hd)
      · exact Or.inr ⟨by omega, by omega⟩
    · intro hmem
      exact hmiss (he ▸ S.add_mem hmem hx)
  rw [two_mul]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

end Erdos361.Reciprocal
