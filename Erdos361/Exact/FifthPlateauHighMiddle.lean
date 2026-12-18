module

public import Erdos361.Exact.BandHighMiddleChain
import Mathlib.Data.Finset.Max

/-!
# The lower edge of the order-six plateau

The chains forced by a minimum just below n / 7 miss the neighborhood
of n / 2. Their charges leave that neighborhood free for the upper edge.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_plateau_offsets {A : Finset ℕ} {n N t D d B W : ℕ}
    (heven : n = 2 * (n / 2)) (hn : n = 7 * t + D)
    (hD : 2 * d < D) (hsmall : D < t) (hW : t + D ≤ W)
    (hlo : N ≤ 2 * t) (hhi : 3 * t + D + 8 * B < n / 2)
    (ha : Avoids A n) (ht : t ∈ A) :
    d ≤ (Finset.Icc t W \ A).card +
      ((Finset.Ioo N (n / 2 - 8 * B)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let H := (Finset.Ioo N (n / 2 - 8 * B)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  let f (x : ℕ) := min (x % t) (D - x % t)
  have hsub : Finset.Icc 1 d ⊆ ((Finset.Icc t W \ A) ∪ H).image f := by
    intro i hi
    obtain ⟨hi, hid⟩ := Finset.mem_Icc.mp hi
    have hmod : (t + i) % t = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod' : (t + (D - i)) % t = D - i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hf (x : ℕ) (hx : x % t = i ∨ x % t = D - i) : f x = i := by
      unfold f
      omega
    apply Finset.mem_image.mpr
    by_cases hy : t + i ∈ A
    · by_cases hz : t + (D - i) ∈ A
      · obtain ⟨x, hxlo, hxhi, hx, hx', hr⟩ :=
          band_high_middle_chain (l := 5) ha heven ht hy hz (by omega) (by omega) (by omega)
            (by omega)
        rw [hmod, hmod'] at hr
        have hcut : x < n / 2 - 8 * B := by
          by_contra! h
          have hm : x % t = x - 3 * t := by
            calc
              _ = (x - 3 * t + 3 * t) % t := by rw [Nat.sub_add_cancel (by omega)]
              _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        exact ⟨x, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hcut⟩, hx, hx'⟩), hf x hr⟩
      · exact ⟨t + (D - i), Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩), hf _ (Or.inr hmod')⟩
    · exact ⟨t + i, Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hy⟩), hf _ (Or.inl hmod)⟩
  have hcount := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    (Finset.card_union_le (Finset.Icc t W \ A) H)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcount

/-- Count the middle sites, charging the excess below n / 7 to pairs
that stay at least 8B away from the midpoint. -/
theorem fifth_plateau_high_middle {n N B W : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (_hb : 1 ≤ B) (hsmall : 100000 * B ≤ n) (hu : 5 * N ≤ n)
    (hW : W = (n / 7 + n / 6) / 2) (ha : Avoids A n)
    (hsep : ∀ y ∈ A, B < y → n / 7 < y + B) :
    (A ∩ Finset.Ioc B W).card ≤ W - n / 7 + 1 +
      ((Finset.Ioo N (n / 2 - 8 * B)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let C := A ∩ Finset.Ioc B W
  change C.card ≤ _
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨htA, htI⟩ := Finset.mem_inter.mp (Finset.min'_mem C hc)
    have htmin : ∀ y ∈ C, t ≤ y := fun _ hy => Finset.min'_le _ _ hy
    have hsub : C ⊆ A ∩ Finset.Icc t W := fun y hy => Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hy).1, Finset.mem_Icc.mpr
        ⟨htmin y hy, (Finset.mem_Ioc.mp (Finset.mem_inter.mp hy).2).2⟩⟩
    have hcount := Finset.card_le_card hsub
    rcases le_or_gt (n / 7) t with ht | ht
    · have hsize := Finset.card_le_card (hsub.trans Finset.inter_subset_right)
      rw [Nat.card_Icc] at hsize
      omega
    have hnear := hsep t htA (Finset.mem_Ioc.mp htI).1
    have hm := fifth_plateau_offsets (t := t) (d := n / 7 - t) (D := 7 * (n / 7 - t))
      (n := n) (N := N) (B := B) (W := W) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ha htA
    have hsplit := Finset.card_sdiff_add_card_inter (Finset.Icc t W) A
    rw [Finset.inter_comm, Nat.card_Icc] at hsplit
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty]
    omega

end Erdos361.Reciprocal
