module

public import Erdos361.UpperBound.Outer.Bands.TopReserveAccessible
public import Erdos361.UpperBound.Outer.Bands.TopReservePacking
public import Erdos361.UpperBound.Outer.Bands.TopReserveInaccessible
import Erdos361.UpperBound.Outer.Bands.CandidateBounds
import Erdos361.UpperBound.Outer.Dense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite physical exclusion for small top supports -/

@[expose] public section

namespace Erdos361

/-- The projected Apéry row gives exactly the physical top-label support. -/
theorem isTopLabelSupport_image_rowResidues {S : AddSubmonoid ℕ} {x E d : ℕ} (hdx : d ∣ x) :
    IsTopLabelSupport ((rowResidues S x E).image (ZMod.cast : ZMod x → ZMod d)) S E := by
  classical
  intro r
  constructor
  · intro hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hmE, hmS⟩ := Finset.mem_filter.mp hm
    rw [ZMod.cast_natCast hdx]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl (Nat.cast_zero)
    · exact Or.inr ⟨m, mem_labelMembers.mpr ⟨hm, by have := Finset.mem_range.mp hmE; omega,
        hmS, rfl⟩⟩
  · rintro (rfl | ⟨m, hm⟩)
    · simpa using Finset.mem_image_of_mem (ZMod.cast : ZMod x → ZMod d) (zero_mem_rowResidues S x E)
    · obtain ⟨_, hmE, hmS, rfl⟩ := mem_labelMembers.mp hm
      exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hmS hmE, ZMod.cast_natCast hdx m⟩

/-- Missing proper divisors and finite label packing control the inaccessible alternative
with a loss of at most two positive members per top class. -/
theorem semigroupPrefixCard_le_of_inaccessibleTopReserve {S : AddSubmonoid ℕ} {n x d k : ℕ}
    {s : ℝ} {P : Finset (ZMod d)} {a : ZMod d}
    (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hx : 0 < x) (hxS : x ∈ S) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdx : d ∣ x) (hdn : ¬ d ∣ n) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hrank : k * (P.card - 1) + 2 ≤ d)
    (hj : P.card = 3 ∨ (P.card = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k))
    (hP : IsTopLabelSupport P S ⌊s * n⌋₊) (ha : a ∈ P.erase 0)
    (hmiss : ¬ ∃ t : ℕ, t • a = (n : ZMod d))
    (hsp : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 2 * P.card := by
  classical
  let E := ⌊s * n⌋₊
  let C (r : ZMod d) := (labelMembers S E d r).card
  let j := P.card
  let m := semigroupPrefixCard S E
  have hd2 : 2 * (k + 1) ≤ d := by
    rcases hj with h | ⟨h, _⟩ <;> rw [h] at hrank <;> omega
  have hd : 0 < d := by omega
  have : NeZero d := ⟨hd.ne'⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := (by positivity : 0 < 1 / ((k : ℝ) + 1)).trans_le hs
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : s ≤ 1 / 2 := hs'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hB := bandBase_le_lowCutoffCandidate (by omega : 1 ≤ k) hs hs' hs2 n
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs0.le hnR.le)
  have hc (r : ZMod d) : d * C r ≤ E + d := by
    simpa [C] using card_mul_le_of_same_label hd (labelMembers S E d r) r (lo := 0) (hi := E)
      fun z hz => ⟨Nat.zero_le _, (mem_labelMembers.mp hz).2.1, (mem_labelMembers.mp hz).2.2.2⟩
  have hcount : ∑ r ∈ P, C r = m := by
    dsimp only [m]
    rw [← sum_labelMembers_card (e := d) S E]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    by_contra! h
    exact hr ((hP r).mpr (Or.inr (Finset.card_pos.mp (Nat.pos_of_ne_zero h))))
  -- Remove up to two lattice steps from each class, then normalize by the target.
  let F (r : ZMod d) : ℝ := max 0 ((d : ℝ) * C r - 2 * d) / n
  let M := ∑ r ∈ P, F r
  have hF (r : ZMod d) : F r ≤ s := by
    apply (div_le_iff₀ hnR).mpr
    have hr : (d : ℝ) * C r ≤ E + d := by exact_mod_cast hc r
    exact max_le (by positivity) (by linarith)
  have hM : (d : ℝ) * (m - 2 * (j : ℝ)) ≤ n * M := by
    have hi (r : ZMod d) : (d : ℝ) * C r - 2 * d ≤ n * F r := by
      dsimp [F]
      rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hnR.ne']
      exact le_max_right _ _
    have h := Finset.sum_le_sum (s := P) fun r _ => hi r
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, ← Nat.cast_sum, hcount] at h
    rw [← Finset.mul_sum] at h
    change _ ≤ (n : ℝ) * M at h
    change _ * (_ - 2 * (P.card : ℝ)) ≤ _
    linarith
  have hmass {v : ℝ} (hv : M ≤ d * v) (hvc : v ≤ lowCutoffCandidate s n) :
      (m : ℝ) ≤ n * lowCutoffCandidate s n + 2 * j := by
    have h : (d : ℝ) * (m - 2 * (j : ℝ)) ≤ d * (n * v) := by
      nlinarith [mul_le_mul_of_nonneg_left hv hnR.le]
    have := le_of_mul_le_mul_left h hdR
    linarith [mul_le_mul_of_nonneg_left hvc hnR.le]
  have hpack : M ≤ (j : ℝ) * s := by
    simpa only [M, j, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := P) (g := fun _ => s) (fun r _ => hF r)
  by_cases hlarge : j * (k + 3) ≤ d
  · apply hmass _ hB
    have h := mul_le_mul_of_nonneg_left (le_mul_bandBase k s) (Nat.cast_nonneg j)
    have hlarge' : (j : ℝ) * (k + 3) ≤ d := by exact_mod_cast hlarge
    have hB0 : 0 ≤ bandBase k s := (by positivity : 0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))).trans
      (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_right hlarge' hB0]
  have hds : d < 4 * (k + 2) := by
    change ¬ P.card * (k + 3) ≤ d at hlarge
    rcases hj with h | ⟨_, _, ht⟩
    · rw [h] at hlarge
      omega
    · omega
  let e := Nat.gcd a.val d
  have ha0 := (Finset.mem_erase.mp ha).1
  have haP := (Finset.mem_erase.mp ha).2
  have hav : 0 < a.val := by
    by_contra! hh
    exact ha0 ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_le_zero hh))
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ hav
  have hed : e ∣ d := Nat.gcd_dvd_right _ _
  have helt : e < d := (Nat.gcd_le_left _ hav).trans_lt (ZMod.val_lt a)
  have hen : ¬ e ∣ n := by
    intro hh
    obtain ⟨t, ht⟩ := exists_mul_modEq_of_gcd_dvd hd hh
    exact hmiss ⟨t, by simpa only [Nat.cast_mul, nsmul_eq_mul, ZMod.natCast_zmod_val] using
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr ht)⟩
  have heord := (topReserve_missing_divisor hn0 hdiv hds he hed helt hen).2
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  let I := P.filter fun r => e ∣ r.val
  let A := P \ I
  have hIA : ∑ r ∈ A, F r + ∑ r ∈ I, F r = M := Finset.sum_sdiff (Finset.filter_subset _ _)
  have h0I : (0 : ZMod d) ∈ I := Finset.mem_filter.mpr ⟨(hP 0).mpr (Or.inl rfl), by simp⟩
  have haI : a ∈ I := Finset.mem_filter.mpr ⟨haP, Nat.gcd_dvd_left _ _⟩
  have hI2 : 2 ≤ I.card := Finset.one_lt_card.mpr ⟨0, h0I, a, haI, ha0.symm⟩
  have hAcard : A.card ≤ j - 2 := by
    change (P \ I).card ≤ P.card - 2
    have hIP : I ⊆ P := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hIP]
    omega
  have hIcount := sum_labelMembers_le_coarse_zero (S := S) (E := E) hed I fun r hr =>
    (Finset.mem_filter.mp hr).2
  have hIpack {v : ℝ} (hv : (d : ℝ) * (labelMembers S E e 0).card ≤ v * n) :
      ∑ r ∈ I, F r ≤ v := by
    have hle : ∑ r ∈ I, F r ≤ ∑ r ∈ I, ((d : ℝ) * C r / n) := by
      apply Finset.sum_le_sum
      intro r _
      change max 0 ((d : ℝ) * C r - 2 * d) / n ≤ ((d : ℝ) * C r) / n
      apply div_le_div_of_nonneg_right _ hnR.le
      exact max_le (mul_nonneg hdR.le (Nat.cast_nonneg _)) (sub_le_self _ (by positivity))
    apply hle.trans
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
    apply (div_le_iff₀ hnR).mpr
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hIcount) hdR.le).trans hv
  have hrec : 1 / ((d : ℝ) + 1) ≤ s := by
    apply le_trans _ hs
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k + 1 ≤ d + 1 by omega))
  have hout (r : ZMod d) (hr : r ∈ A) : F r ≤ s - 1 / (d + 1) := by
    obtain ⟨hrP, hrI⟩ := Finset.mem_sdiff.mp hr
    have herv : ¬ e ∣ r.val := fun h => hrI (Finset.mem_filter.mpr ⟨hrP, h⟩)
    have hr0 : r ≠ 0 := by rintro rfl; exact hrI h0I
    have hacc := topReserve_accessible_of_not_dvd (by omega) hn0 hdiv hds he hed helt hen r herv
    have hcost := le_topLabelDeficit_of_accessible hn hx hxS hxmin hdx hd2 hs
      (((hP r).mp hrP).resolve_left hr0) hacc
    change _ ≤ ((E + d - d * C r : ℕ) : ℝ) at hcost
    rw [Nat.cast_sub (hc r), Nat.cast_add, Nat.cast_mul] at hcost
    apply (div_le_iff₀ hnR).mpr
    apply max_le (mul_nonneg (sub_nonneg.mpr hrec) hnR.le)
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    rw [sub_mul, one_div_mul_eq_div]
    linarith
  have hprice : M ≤ (d : ℝ) * (s / e) ∨ M ≤ j * s - 1 / (d + 1) := by
    rcases A.eq_empty_or_nonempty with hem | ⟨b, hb⟩
    · left
      rw [hem, Finset.sum_empty, zero_add] at hIA
      rw [← hIA]
      apply hIpack
      have hzero : e * (labelMembers S E e 0).card ≤ E := by
        have hp := card_le_div (T := labelMembers S E e 0) (a := 0) (b := E) he (fun z hz => by
          obtain ⟨hz0, hzE, _, hzr⟩ := mem_labelMembers.mp hz
          exact ⟨hz0, hzE, Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hzr)⟩)
        rw [Nat.sub_zero] at hp
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le he).mp hp
      have hp : (e : ℝ) * (labelMembers S E e 0).card ≤ E := by exact_mod_cast hzero
      have hle : ((labelMembers S E e 0).card : ℝ) ≤ s * n / e :=
        (le_div_iff₀ heR).mpr (by linarith)
      calc _ ≤ d * (s * n / e) := mul_le_mul_of_nonneg_left hle hdR.le
           _ = _ := by ring
    · right
      have hbP := (Finset.mem_sdiff.mp hb).1
      have hbs := Finset.sum_erase_add P F hbP
      have hsum := Finset.sum_le_sum (s := P.erase b) (g := fun _ => s) (fun r _ => hF r)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hbP,
        Nat.cast_sub (Finset.card_pos.mpr ⟨b, hbP⟩), Nat.cast_one] at hsum
      change _ = M at hbs
      change M ≤ (P.card : ℝ) * s - _
      linarith [hout b hb]
  have hhalf (heJ : e < 2 * k - 2) :
      M ≤ (d : ℝ) / e * s / 2 + (j - 2 : ℕ) * (s - 1 / (d + 1)) := by
    have h0 := two_mul_labelMembers_le_of_sparsePhases hx hxmin he (hed.trans hdx) hen heJ hsp 0
    have h0' : 2 * ((labelMembers S E e 0).card : ℝ) * e ≤ E := by exact_mod_cast h0
    have hle : ((labelMembers S E e 0).card : ℝ) ≤ (s * n) / (2 * e) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hIupper : ∑ r ∈ I, F r ≤ d / e * s / 2 := by
      apply hIpack
      calc _ ≤ d * ((s * n) / (2 * e)) := mul_le_mul_of_nonneg_left hle hdR.le
           _ = _ := by ring
    have hAupper := Finset.sum_le_sum (s := A) hout
    rw [Finset.sum_const, nsmul_eq_mul] at hAupper
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAcard : (A.card : ℝ) ≤ (j - 2 : ℕ))
      (sub_nonneg.mpr hrec)]
  rcases topReserve_le_of_inaccessible hk hs' he hdiv hdn hrank hj heord hpack hprice hhalf
    with h | h
  · exact hmass h hB
  · exact hmass h (div_le_lowCutoffCandidate hs0 hs2 hn0 he hen)

/-- A missing projected top order satisfying the pure rank bound excludes three labels
and every tested four-label support at all bands `k ≥ 10`, with an error of eight members. -/
theorem semigroupPrefixCard_le_of_smallTopReserve {S : AddSubmonoid ℕ} {n x d k : ℕ} {s : ℝ}
    (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hx : 0 < x) (hxS : x ∈ S) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdx : d ∣ x) (hdn : ¬ d ∣ n) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hrank : k * (((rowResidues S x ⌊s * n⌋₊).image (ZMod.cast : ZMod x → ZMod d)).card - 1)
      + 2 ≤ d)
    (hsmall : let j := ((rowResidues S x ⌊s * n⌋₊).image (ZMod.cast : ZMod x → ZMod d)).card
      j = 3 ∨ (j = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k)) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 8 := by
  classical
  let E := ⌊s * n⌋₊
  let P := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod d)
  have hP : IsTopLabelSupport P S E := isTopLabelSupport_image_rowResidues hdx
  change k * (P.card - 1) + 2 ≤ d at hrank
  change P.card = 3 ∨ (P.card = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k) at hsmall
  have h0 : 0 ∈ P := (hP 0).mpr (Or.inl rfl)
  have hc : 2 ≤ P.card := by rcases hsmall with h | ⟨h, _⟩ <;> omega
  have h4 : (P.card : ℝ) ≤ 4 := by
    exact_mod_cast (show P.card ≤ 4 by rcases hsmall with h | ⟨h, _⟩ <;> omega)
  obtain ⟨a, ha, hcheap⟩ := (P.erase 0).exists_min_image (topLabelDeficit S E d)
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega))
  have hs0 : 0 < s := (by positivity : 0 < 1 / ((k : ℝ) + 1)).trans_le hs
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : s ≤ 1 / 2 := hs'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  by_cases hacc : ∃ t : ℕ, t • a = (n : ZMod d)
  · have h := semigroupPrefixCard_le_of_accessibleTopReserve hk hs0.le hn hx hxS hxmin hdx hdn
      hdiv hrank hsmall hP ha hcheap hacc
    linarith [mul_le_mul_of_nonneg_left (bandBase_le_lowCutoffCandidate (by omega : 1 ≤ k)
      hs hs' hs2 n) (Nat.cast_nonneg n)]
  by_cases hsp : SparsePhases S n x E (2 * k - 2)
  · have h := semigroupPrefixCard_le_of_inaccessibleTopReserve hk hs hs' hn hx hxS hxmin hdx
      hdn hdiv hrank hsmall hP ha hacc hsp
    linarith
  obtain ⟨ha0, haP⟩ := Finset.mem_erase.mp ha
  obtain ⟨z, hz⟩ := ((hP a).mp haP).resolve_left ha0
  obtain ⟨hz0, hzE, hzS, _⟩ := mem_labelMembers.mp hz
  have h := semigroupPrefixCard_le_of_not_sparsePhases (by omega : 5 ≤ k) hs hs' hn hxS hx
    ((hxmin z hzS hz0).trans hzE) hdiv hsp
  linarith

end Erdos361
