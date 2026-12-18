module

public import Erdos361.UpperBound.Outer.Bands.TopReserveBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Excluding an accessible top support of three or four classes -/

@[expose] public section

namespace Erdos361

/-- The projected support includes zero, and its other labels are exactly the occupied
positive prefix labels. -/
def IsTopLabelSupport {d : ℕ} (P : Finset (ZMod d)) (S : AddSubmonoid ℕ) (E : ℕ) : Prop :=
  ∀ r : ZMod d, r ∈ P ↔ r = 0 ∨ (labelMembers S E d r).Nonempty

/-- Summing the finite deficits of the occupied top support recovers the full prefix count. -/
theorem sum_topLabelDeficit_add {d E : ℕ} {S : AddSubmonoid ℕ} {P : Finset (ZMod d)}
    (hd : 0 < d) (hP : IsTopLabelSupport P S E) :
    (∑ r ∈ P, topLabelDeficit S E d r) + d * semigroupPrefixCard S E = P.card * (E + d) := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  have hcount : ∑ r ∈ P, (labelMembers S E d r).card = semigroupPrefixCard S E := by
    rw [← sum_labelMembers_card (e := d)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    by_contra! h
    exact hr ((hP r).mpr (Or.inr (Finset.card_pos.mp (Nat.pos_of_ne_zero h))))
  rw [← hcount, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc ∑ r ∈ P, (topLabelDeficit S E d r + d * (labelMembers S E d r).card)
      = ∑ _r ∈ P, (E + d) := by
          apply Finset.sum_congr rfl
          intro r _
          apply Nat.sub_add_cancel
          have h := card_mul_le_of_same_label hd (labelMembers S E d r) r (lo := 0) (hi := E)
            fun z hz => ⟨Nat.zero_le _, (mem_labelMembers.mp hz).2.1, (mem_labelMembers.mp hz).2.2.2⟩
          simpa using h
    _ = _ := by simp

/-- An accessible least-deficit nonzero label excludes a three-class or tested four-class
top. The rounding error is one positive prefix point per label. -/
theorem semigroupPrefixCard_le_of_accessibleTopReserve {S : AddSubmonoid ℕ} {n x k d : ℕ}
    {s : ℝ} {P : Finset (ZMod d)} {a : ZMod d} (hk : 10 ≤ k) (hs : 0 ≤ s)
    (hn : n ∉ S) (hx : 0 < x) (hxS : x ∈ S) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdx : d ∣ x) (hdn : ¬ d ∣ n) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hrank : k * (P.card - 1) + 2 ≤ d)
    (hj : P.card = 3 ∨ (P.card = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k))
    (hP : IsTopLabelSupport P S ⌊s * n⌋₊) (ha : a ∈ P.erase 0)
    (hcheap : ∀ u ∈ P.erase 0, topLabelDeficit S ⌊s * n⌋₊ d a ≤ topLabelDeficit S ⌊s * n⌋₊ d u)
    (haccess : ∃ t : ℕ, t • a = (n : ZMod d)) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * bandBase k s + P.card := by
  classical
  let E := ⌊s * n⌋₊
  let j := P.card
  let Y := topLabelDeficit S E d
  let H := ∑ r ∈ P, Y r
  have hd : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hj3 : 3 ≤ j := by rcases hj with h | ⟨h, _⟩ <;> dsimp [j] <;> omega
  have hjd : j ≤ d := by simpa [j, ZMod.card] using Finset.card_le_univ P
  have h0P : 0 ∈ P := (hP 0).mpr (Or.inl rfl)
  have ha0 := (Finset.mem_erase.mp ha).1
  have haP := (Finset.mem_erase.mp ha).2
  let Q := (P.erase 0).erase a
  have hQ : Q.card = j - 2 := by
    simp only [Q, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem h0P, j]
    omega
  obtain ⟨b, hb, hmin⟩ := Q.exists_min_image Y (Finset.card_pos.mp (by omega))
  have hbP0 := (Finset.mem_erase.mp hb).2
  have hb0 := (Finset.mem_erase.mp hbP0).1
  have hbA := (Finset.mem_erase.mp hb).1
  have hab : Y a ≤ Y b := hcheap _ hbP0
  let r := if Y 0 ≤ Y a then (0 : ZMod d) else a
  have hr : r = 0 ∨ r = a := by dsimp [r]; split <;> simp
  have hrmin (u : ZMod d) (hu : u ∈ P) : Y r ≤ Y u := by
    by_cases hu0 : u = 0
    · subst u
      dsimp [r]; split <;> omega
    · have h := hcheap u (Finset.mem_erase.mpr ⟨hu0, hu⟩)
      change Y a ≤ Y u at h
      dsimp [r]; split <;> omega
  have hR : j * Y r ≤ H := by
    simpa [j, H] using Finset.sum_le_sum (s := P) (f := fun _ => Y r) hrmin
  have hrest : Y a + (j - 2) * Y b ≤ H := by
    have hsum : (j - 2) * Y b ≤ ∑ u ∈ Q, Y u := by
      simpa only [Finset.sum_const, smul_eq_mul, hQ] using
        Finset.sum_le_sum (s := Q) (f := fun _ => Y b) hmin
    have hsa := Finset.sum_erase_add (P.erase 0) Y ha
    have hs0 := Finset.sum_erase_add P Y h0P
    change (∑ u ∈ Q, Y u) + Y a = _ at hsa
    change _ = H at hs0
    omega
  have hsum := sum_topLabelDeficit_add (by omega : 0 < d) hP
  change H + d * semigroupPrefixCard S E = j * (E + d) at hsum
  have hsumR : (H : ℝ) + d * semigroupPrefixCard S E = j * ((E : ℝ) + d) := by exact_mod_cast hsum
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg _))
  by_contra! hoff
  have hexc : (n : ℝ) * bandBase k s + j < semigroupPrefixCard S E := hoff
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hH : (H : ℝ) < j * (E : ℝ) - d * (n * bandBase k s) := by
    nlinarith [mul_lt_mul_of_pos_left hexc hdR]
  have hbudget : (H : ℝ) < n * topHoleBudget k j d := calc
    _ < j * (E : ℝ) - d * (n * bandBase k s) := hH
    _ ≤ n * (j * s - d * bandBase k s) := by
      nlinarith [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg j)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_mul_bandBase_le_topHoleBudget hjd s) (Nat.cast_nonneg _)
  have hdouble : j * (k + 3) ≤ 2 * d := by
    change P.card * (k + 3) ≤ 2 * d
    rcases hj with h | ⟨h, _⟩ <;> rw [h] at hrank ⊢ <;> omega
  have hB : 0 ≤ bandBase k s := (by positivity : 0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))).trans
    (le_max_left _ _)
  have hdblR : j * ((k : ℝ) + 3) ≤ 2 * d := by exact_mod_cast hdouble
  have hscale : (j : ℝ) * s ≤ 2 * d * bandBase k s := calc
    _ ≤ j * (((k : ℝ) + 3) * bandBase k s) :=
      mul_le_mul_of_nonneg_left (le_mul_bandBase k s) (Nat.cast_nonneg _)
    _ ≤ _ := by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hdblR hB
  have hRH : (j : ℝ) * Y r ≤ H := by exact_mod_cast hR
  have hden : 2 * Y r ≤ E := by
    have hscl : (j : ℝ) * E ≤ n * (2 * d * bandBase k s) := by
      nlinarith [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg j),
        mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n)]
    by_contra! h
    have hjR : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have h' : (E : ℝ) < 2 * Y r := by exact_mod_cast h
    nlinarith [mul_lt_mul_of_pos_left h' hjR]
  obtain ⟨t, ht⟩ := haccess
  have hres : ∃ t' : ℕ, t' • a = (n : ZMod d) - (r + r) := by
    rcases hr with hr | hr
    · exact ⟨t, by simpa [hr] using ht⟩
    · let v : ZMod d := (t : ZMod d) - 2
      refine ⟨v.val, ?_⟩
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hr, ← ht, nsmul_eq_mul]
      dsimp [v]
      ring
  have haOcc := ((hP a).mp haP).resolve_left ha0
  have hfirst := lt_single_word_topLabelReserve_of_notMem (by omega) hdx hx hxS hxmin hn
    hden haOcc hres
  let D : Finset (ZMod d) := {0, a, b}
  have hzero : 0 ∈ D := by simp [D]
  have hA : a ∈ D := by simp [D]
  have hthree : 3 ≤ D.card := by
    simp [D, ha0.symm, hb0.symm, hbA.symm]
  have hcl : (n : ZMod d) - (r + r) ∈ AddSubgroup.closure (D : Set (ZMod d)) := by
    obtain ⟨t', ht'⟩ := hres
    rw [← ht']
    exact (AddSubgroup.closure _).nsmul_mem (AddSubgroup.subset_closure hA) _
  have hsecond := lt_half_word_topLabelReserve_of_notMem hd hdx hx hxS hxmin hn hden hzero hthree
    (Y := Y b) (fun u hu => by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> subst u
      · exact Or.inl rfl
      · exact Or.inr ⟨haOcc, hab⟩
      · exact Or.inr ⟨((hP b).mp (Finset.mem_erase.mp hbP0).2).resolve_left hb0, le_rfl⟩) hcl
  exact hbudget.not_ge <| topReserve_budget_le_deficit hd (by omega) hR hrest hfirst.le hsecond.le
    (topReserve_le hk hdiv hdn hrank hj)

end Erdos361
