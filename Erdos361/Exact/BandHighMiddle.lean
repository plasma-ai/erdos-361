module

public import Erdos361.Exact.BandHighMiddleChain

/-!
# Missing pairs forced by the lower edge of the high interval

Starting at a chosen t, the two sites with offsets i and D - i
either miss a member or force a missing pair above the prefix.
Their residues modulo t recover i in either case.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Charge each pair of offsets to a missing site or an empty pair.
The initial sites can lie in any progression with step w dividing D. -/
theorem band_high_middle_offsets {A B : Finset ℕ} {n r t D d w W h : ℕ}
    (hr : 4 ≤ r) (heven : n = 2 * h) (hn : n = r * t + D)
    (hw : 0 < w) (hdw : w ∣ D) (hD : 2 * (d * w) < D) (hsmall : D < t)
    (hB : ∀ j : ℕ, 0 < j → j < D → w ∣ j → t + j ∈ B) (hW : W ≤ 2 * t)
    (ha : Avoids A n) (ht : t ∈ A) :
    d ≤ (B \ A).card + ((Finset.Ico W h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let H := (Finset.Ico W h).filter (fun y => y ∉ A ∧ n - y ∉ A)
  let f (x : ℕ) := min (x % t) (D - x % t) / w
  have hsub : Finset.Icc 1 d ⊆ ((B \ A) ∪ H).image f := by
    intro i hi
    obtain ⟨hi, hid⟩ := Finset.mem_Icc.mp hi
    let j := i * w
    have hj : 0 < j := Nat.mul_pos hi hw
    have hjd : j ≤ d * w := Nat.mul_le_mul_right w hid
    have hdj : w ∣ j := dvd_mul_left _ _
    have hmod : (t + j) % t = j := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod' : (t + (D - j)) % t = D - j := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hf (x : ℕ) (hx : x % t = j ∨ x % t = D - j) : f x = i := by
      unfold f
      rw [show min (x % t) (D - x % t) = j by omega]
      exact Nat.mul_div_cancel _ hw
    apply Finset.mem_image.mpr
    by_cases hy : t + j ∈ A
    · by_cases hz : t + (D - j) ∈ A
      · have hsum : t + j + (t + (D - j)) + (r - 2) * t = n := by
          have := Nat.mul_le_mul_right t (show 2 ≤ r by omega)
          rw [Nat.sub_mul]
          omega
        obtain ⟨x, hlo, hhi, hx, hx', hxmod⟩ :=
          band_high_middle_chain ha heven ht hy hz (by omega) (by omega) (by omega) hsum
        rw [hmod, hmod'] at hxmod
        exact ⟨x, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hhi⟩, hx, hx'⟩), hf x hxmod⟩
      · have hb := hB (D - j) (by omega) (by omega) (Nat.dvd_sub hdw hdj)
        exact ⟨t + (D - j), Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hz⟩),
          hf _ (Or.inr hmod')⟩
    · have hb := hB j hj (by omega) hdj
      exact ⟨t + j, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hy⟩), hf _ (Or.inl hmod)⟩
  have hcount := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    (Finset.card_union_le (B \ A) H)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcount

/-- The d extra sites gained by starting at t instead of t + d
are paid for by missing sites or empty complementary pairs. -/
theorem band_high_middle {A : Finset ℕ} {n r t D d V W h : ℕ}
    (hr : 4 ≤ r) (heven : n = 2 * h) (hn : n = r * t + D)
    (hD : 2 * d < D) (hsmall : D < t) (hV : t + D ≤ V) (hW : W ≤ 2 * t)
    (ha : Avoids A n) (ht : t ∈ A) :
    (A ∩ Finset.Icc t V).card + d ≤ V - t + 1 +
      ((Finset.Ico W h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  have hcount := band_high_middle_offsets (B := Finset.Icc t V) (d := d) hr heven hn
    (by decide : 0 < 1) (one_dvd _) (by simpa using hD) hsmall
    (fun _ _ _ _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hW ha ht
  have hsplit := Finset.card_sdiff_add_card_inter (Finset.Icc t V) A
  rw [Finset.inter_comm, Nat.card_Icc] at hsplit
  omega

/-- When D is twice the step, both offsets pick the same site.
For even order its chain can be charged up to and including h. -/
theorem band_high_middle_two_offsets {A B : Finset ℕ} {n r t w W h : ℕ}
    (hr : 4 ≤ r) (he : Even r) (heven : n = 2 * h) (hn : n = r * t + 2 * w)
    (hw : 0 < w) (htpos : 0 < t) (hB : t + w ∈ B) (hW : W ≤ 2 * t)
    (ha : Avoids A n) (ht : t ∈ A) :
    1 ≤ (B \ A).card + ((Finset.Icc W h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  by_cases hy : t + w ∈ A
  · obtain ⟨s, rfl⟩ := he
    have hsum : t + w + (s - 2 + 1) * t = h := by
      rw [Nat.add_mul] at hn
      have := Nat.mul_le_mul_right t (show 2 ≤ s by omega)
      rw [Nat.succ_mul, Nat.sub_mul]
      omega
    obtain ⟨x, hlo, hhi, hx, hx'⟩ :=
      band_high_single_chain ha heven ht hy htpos (by omega) hsum
    apply le_trans _ (Nat.le_add_left _ _)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hx, hx'⟩⟩
  · exact le_trans (Finset.card_pos.mpr ⟨t + w, Finset.mem_sdiff.mpr ⟨hB, hy⟩⟩)
      (Nat.le_add_right _ _)

/-- The coincident offset at step one costs one missing site or pair. -/
theorem band_high_middle_two {A : Finset ℕ} {n r t V W h : ℕ}
    (hr : 4 ≤ r) (he : Even r) (heven : n = 2 * h) (hn : n = r * t + 2)
    (hsmall : 2 < t) (hV : t + 2 ≤ V) (hW : W ≤ 2 * t)
    (ha : Avoids A n) (ht : t ∈ A) :
    (A ∩ Finset.Icc t V).card + 1 ≤ V - t + 1 +
      ((Finset.Icc W h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  have hcount := band_high_middle_two_offsets (B := Finset.Icc t V) (w := 1) hr he heven
    hn (by decide) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hW ha ht
  have hsplit := Finset.card_sdiff_add_card_inter (Finset.Icc t V) A
  rw [Finset.inter_comm, Nat.card_Icc] at hsplit
  omega

end Erdos361.Reciprocal
