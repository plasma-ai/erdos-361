module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.BandHighBoundary
import Erdos361.Exact.BandHighLow
import Erdos361.Exact.BandHighSplit
import Erdos361.Exact.OuterPairs

/-!
# Separating the low terms in a reflected prefix

For any element x below the first gap, each chosen site in the last
x positions of the prefix forces a distinct empty pair. The bound
on the prefix size limits these charges even when n - kN exceeds
the interval width.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A cut at S works as soon as the last S positions contain more
chosen sites than the possible number of empty pairs. -/
private theorem outer_active_high_tail {n N u S W x : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hlarge : n / 2 - u + 1 < A.card)
    (hsize : (A ∩ Finset.Icc 1 N).card + (Finset.Ioc u N \ A).card ≤ N - u + S)
    (hwidth : u + S ≤ N) (hN : N < W) (hh : W ≤ n / 2)
    (hcharge : (A ∩ Finset.Ioc (N - x) N).card ≤
      ((Finset.Ioo N W).filter (fun y => y ∉ A ∧ n - y ∉ A)).card) : x ≤ S := by
  by_contra! hlargeX
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have htail := hcharge.trans
    (Finset.card_le_card (Finset.monotone_filter_left _ (show Finset.Ioo N W ⊆
      Finset.Ioc N (n / 2) from fun y hy =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp hy).1,
          (Finset.mem_Ioo.mp hy).2.le.trans hh⟩)))
  have hmiss : Finset.Ioc (N - S) N \ A ⊆ Finset.Ioc u N \ A :=
    Finset.sdiff_subset_sdiff (Finset.Ioc_subset_Ioc (by omega) le_rfl) (Finset.Subset.refl _)
  have hsel : Finset.Ioc (N - S) N ∩ A ⊆ A ∩ Finset.Ioc (N - x) N := by
    rw [Finset.inter_comm]
    exact Finset.inter_subset_inter (Finset.Subset.refl _)
      (Finset.Ioc_subset_Ioc (by omega) le_rfl)
  have htotal := Finset.card_sdiff_add_card_inter (Finset.Ioc (N - S) N) A
  rw [Nat.card_Ioc] at htotal
  have := Finset.card_le_card hmiss
  have := Finset.card_le_card hsel
  omega

/-- The empty pairs below W pay for the low terms, while the empty
pairs from W to the midpoint pay for the lower interval boundary. -/
theorem outer_active_high_split {k n N u B H L : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hn : n = (k + 1) * u) (heven : n = 2 * (n / 2)) (hkN : k * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hH : H = (Finset.Ioc u N \ A).card) (hB : B = k * (k * (H + k) + 2))
    (hwide : u + k * B + 4 * B + L + k ≤ N)
    (hgap : N + 2 * (n - k * N) + 4 * B ≤ 2 * u)
    (hsize : (A ∩ Finset.Icc 1 N).card ≤ N - u + (k + 1) / 2 + L) :
    A.card ≤ n / 2 - u + 1 := by
  let z := n - k * N
  let W := N + 2 * (z + B)
  let S := L + 2 * B
  have hz : n = k * N + z := (Nat.add_sub_of_le hkN).symm
  have hcount : H = N - u - (A ∩ Finset.Ioc u N).card := by
    have hc := Finset.card_sdiff_add_card_inter (Finset.Ioc u N) A
    rw [Nat.card_Ioc, Finset.inter_comm] at hc
    omega
  have hB' : H + k ≤ B := by
    have := Nat.le_mul_of_pos_left (H + k) (by omega : 0 < k)
    have := Nat.le_mul_of_pos_left (k * (H + k) + 2) (by omega : 0 < k)
    omega
  have hN : N < W := by unfold W; omega
  have hW : W + 2 * B ≤ 2 * u := by unfold W z; omega
  have hh : W ≤ n / 2 := by
    have := Nat.mul_le_mul_right u (show 4 ≤ k + 1 by omega)
    omega
  have hmissing := band_high_gap hk hn.ge hz ha hcount hB W hW
  have hlow (x : ℕ) (hx : x = 0 ∨ x ∈ A) (hsmall : x ≤ z + B) :=
    band_high_low heven hx (N := N) (by unfold z at hsmall; omega)
      (by omega) (by unfold W; omega) hh ha hmissing
  by_contra! hlarge
  have hsep (x : ℕ) (hx : x ∈ A) (hxS : S < x) : u < x + B := by
    rcases le_or_gt (z + B) x with h | h
    · exact band_no_intermediate (by omega) hn.ge hz.le ha hx hcount hB h
    exact (hxS.not_ge (outer_active_high_tail hA ha hlarge (by unfold S; omega)
      (by unfold S; omega) hN hh (hlow x (Or.inr hx) h.le))).elim
  apply hlarge.not_ge
  apply band_high_split (S := S) heven hN hh (by unfold S; omega) hA ha
  · intro x hx hsmall
    apply hlow x hx
    by_contra! h
    rcases hx with rfl | hx
    · omega
    have := band_no_intermediate (by omega) hn.ge hz.le ha hx hcount hB h.le
    unfold S at hsmall
    omega
  · intro V hV _
    have hu : u = n / (k + 1) := by rw [hn, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    have hmod := Nat.mod_eq_zero_of_dvd (show k + 1 ∣ n from ⟨u, hn⟩)
    exact band_high_boundary hk hu heven (by simp [hmod]) (by rw [Nat.succ_mul]; omega)
      (by unfold S at hV; omega) hW ha hsep

end Erdos361.Reciprocal
