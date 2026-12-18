module

public import Erdos361.Exact.BandHighMiddle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging the early sites of the mixed progression

The deficit from r copies of the first site is an even multiple
of the odd step w. The only case with too few pairs of offsets
is a deficit of two steps. A single chain to the midpoint then
pays for the one extra site.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem complement_mixed_offsets {r w g : ℕ}
    (hr : 4 ≤ r) (hw : 0 < w) (hg : 0 < g) (hdiv : w ∣ g)
    (hodd : ¬ 2 ∣ w) (he : 2 ∣ g) :
    let d := (g + r * w - 1) / (r * w)
    2 * (d * w) < g ∨ g = 2 * w ∧ d ≤ 1 := by
  let d := (g + r * w - 1) / (r * w)
  by_cases hd : d ≤ 1
  · by_cases hsmall : 2 * w < g
    · have := Nat.mul_le_mul_right w hd
      rw [one_mul] at this
      exact Or.inl (by omega : 2 * (d * w) < g)
    refine Or.inr ⟨?_, hd⟩
    obtain ⟨m, hm⟩ := hdiv
    have hmle : m ≤ 2 := by
      apply Nat.le_of_mul_le_mul_left _ hw
      rw [← hm, Nat.mul_comm w]
      omega
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
    have hm1 : m ≠ 1 := by rintro rfl; rw [Nat.mul_one] at hm; omega
    rw [hm, show m = 2 by omega, Nat.mul_comm]
  have hfloor : d * (r * w) < g + r * w := by
    have h : d * (r * w) ≤ g + r * w - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le _ _
    omega
  have hstep : 2 * d + r ≤ d * r := by
    have h := Nat.mul_le_mul_left (d - 1) hr
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at h
    omega
  have h := Nat.mul_le_mul_right w hstep
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc d] at h
  exact Or.inl (by omega : 2 * (d * w) < g)

/-- Each additional progression site below n / (k + 1) costs a missing
site or an empty complementary pair, counting the midpoint as a pair. -/
theorem complement_mixed_charge {k n D h t : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hn : n = k * D) (he : n = 2 * h) (hcop : Nat.Coprime n (k + 2))
    (ht : t ∈ Finset.Icc 1 (D - 1)) (hta : t ∈ A) (hdiv : (k + 2) ∣ t + n)
    (ha : Avoids A n)
    (hnear : n * (4 * (k + 1)^2) ≤ (4 * (k + 1)^2) * (k + 1) * t + n) :
    (n - (k + 1) * t + (k + 1) * (k + 2) - 1) / ((k + 1) * (k + 2)) ≤
      (((Finset.Icc t (D - 1)).filter (fun x => (k + 2) ∣ x + n)) \ A).card +
      ((Finset.Ioc (D - 1) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let r := k + 1
  let w := k + 2
  let g := n - r * t
  let B := (Finset.Icc t (D - 1)).filter (fun x => w ∣ x + n)
  have hr : 4 ≤ r := by unfold r; omega
  have hw : 0 < w := Nat.succ_pos _
  obtain ⟨htpos, htmax⟩ := Finset.mem_Icc.mp ht
  have hi : Finset.Ioc (D - 1) (n / 2) = Finset.Icc D h := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hi]
  change (g + r * w - 1) / (r * w) ≤ (B \ A).card +
    ((Finset.Icc D h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card
  by_cases hg : g = 0
  · have hp := Nat.mul_pos (show 0 < r by omega) hw
    rw [Nat.div_eq_of_lt (show g + r * w - 1 < r * w by omega)]
    exact Nat.zero_le _
  have hgpos : 0 < g := Nat.pos_of_ne_zero hg
  have hng : n = r * t + g := by unfold g at *; omega
  have hgap : 4 * r^2 * g ≤ n := by
    change n * (4 * r^2) ≤ 4 * r^2 * r * t + n at hnear
    have hm := congrArg ((4 * r^2) * ·) hng
    linarith only [hm, hnear]
  have hmargin : 4 * (r * g) ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    calc
      k * (4 * (r * g)) ≤ r * (4 * (r * g)) := Nat.mul_le_mul_right _ (Nat.le_succ k)
      _ = 4 * r^2 * g := by ring
      _ ≤ k * D := hgap.trans hn.le
  have hrg : 0 < r * g := Nat.mul_pos (by omega) hgpos
  have hsmall : g < t := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    have hD : D ≤ n := (Nat.le_mul_of_pos_left D (by omega : 0 < k)).trans hn.ge
    have := Nat.le_mul_of_pos_left g (by omega : 0 < r)
    omega
  have hmax : t + g < D := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    have hD : r * D = n + D := by unfold r; rw [Nat.succ_mul, hn]
    rw [Nat.mul_add]
    omega
  have hstart : D ≤ 2 * t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    have := Nat.mul_le_mul_right t (show 2 ≤ k by omega)
    rw [Nat.mul_left_comm]
    unfold r at hng
    rw [Nat.succ_mul] at hng
    omega
  have hodd : ¬ 2 ∣ w := by
    intro h
    have h2 := Nat.dvd_gcd (show 2 ∣ n by omega) h
    rw [hcop.gcd_eq_one] at h2
    omega
  have hr2 : 2 ∣ r := by unfold r; unfold w at hodd; omega
  have hg2 : 2 ∣ g := Nat.dvd_sub (by omega) (dvd_mul_of_dvd_left hr2 t)
  have hgw : w ∣ g := by
    have hs : t + n = w * t + g := by rw [show w = r + 1 from rfl, Nat.succ_mul]; omega
    rw [hs] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_right w t)).mp hdiv
  have hB (j : ℕ) (_hj : 0 < j) (hjg : j < g) (hjw : w ∣ j) : t + j ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_right_comm]
    exact dvd_add hdiv hjw
  rcases complement_mixed_offsets hr hw hgpos hgw hodd hg2 with hoff | ⟨heq, hd⟩
  · have h := band_high_middle_offsets hr he hng hw hgw hoff hsmall hB hstart ha hta
    exact h.trans (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset_filter _
      Finset.Ico_subset_Icc_self)) _)
  · rw [heq] at hng
    exact hd.trans (band_high_middle_two_offsets hr (even_iff_two_dvd.mpr hr2)
      he hng hw htpos (hB w hw (by omega) (dvd_refl _)) hstart ha hta)

end Erdos361.Reciprocal
