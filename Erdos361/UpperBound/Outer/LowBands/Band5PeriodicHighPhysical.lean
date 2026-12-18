module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.Certificates.LowBandsDense.Band5PeriodicHigh
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicStripBounds
import Erdos361.UpperBound.Outer.LowBands.Band5PrimeCertificate
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sparse half-strip bounds from checked onset counts -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense
open Certificates.LowBandsDense.Band5PeriodicHigh

/-- The checked count of labels with an absent pure word agrees with the finite set of
physical labels having such a word. -/
private theorem band5_absentBy_length {d : ℕ} [NeZero d] {A : Finset (ZMod d)} (h0 : 0 ∈ A)
    {bound : ℕ} (hb : 2 ≤ bound) :
    (absentBy d bound (0 :: labelList A)).length =
      (A.filter fun i => ∃ h ∈ Finset.Icc 2 bound, h • i ∉ A).card := by
  classical
  let B := A.filter fun i => ∃ h ∈ Finset.Icc 2 bound, h • i ∉ A
  have hn : (0 :: labelList A).Nodup := List.nodup_cons.mpr
    ⟨fun h => (Nat.lt_irrefl 0) (labelList_range h).1, (labelList_pairwise A).nodup⟩
  unfold absentBy
  rw [← List.toFinset_card_of_nodup (hn.filter _), ← Finset.card_image_of_injective B (ZMod.val_injective d)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.any_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, Finset.mem_image, B, Finset.mem_filter]
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hm (h : ℕ) : ((h * i) % d : ZMod d) = h • (i : ZMod d) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, nsmul_eq_mul]
  have hmem (h : ℕ) : (h * i) % d ∈ 0 :: labelList A ↔ h • (i : ZMod d) ∈ A := by
    rw [← hm h]
    simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ hd)] using
      (mem_iff_val h0 (((h * i) % d : ℕ) : ZMod d)).symm
  constructor
  · rintro ⟨hi, h, hh, hmiss⟩
    obtain ⟨hiA, hid⟩ := cast_mem h0 hi
    have hhi := List.mem_range'_1.mp hh
    exact ⟨(i : ZMod d), ⟨hiA, h, Finset.mem_Icc.mpr (by omega), fun hp => hmiss ((hmem h).mpr hp)⟩,
      ZMod.val_natCast_of_lt hid⟩
  · rintro ⟨i', ⟨hi', h, hh, hmiss⟩, rfl⟩
    have hi := (mem_iff_val h0 i').mp hi'
    refine ⟨hi, h, List.mem_range'_1.mpr ?_, ?_⟩
    · have := Finset.mem_Icc.mp hh
      omega
    · exact fun hp => hmiss (by simpa only [ZMod.natCast_zmod_val] using (hmem h).mp hp)

/-- A fixed sparse support fits whenever the certified number of absent doubles gives the
required half-strip total. -/
private theorem band5_periodic_le_of_absent_doubles {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    {d k : ℕ} [NeZero d] {A : Finset (ZMod d)} (h0 : 0 ∈ A)
    (hk : k ≤ (absentBy d 2 (0 :: labelList A)).length) (hkA : 2 * k ≤ A.card)
    (hcap : 2 * (2 * A.card - k) ≤ d)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / d) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  let B := A.filter fun i => ∃ h ∈ Finset.Icc 2 2, h • i ∉ A
  have hkB : k ≤ B.card := (band5_absentBy_length h0 le_rfl) ▸ hk
  obtain ⟨Z, hZ, hZcard⟩ := Finset.exists_subset_card_eq hkB
  have hz (i : ZMod d) (hi : i ∈ Z) : i ∈ A ∧ i + i ∉ A := by
    obtain ⟨hi, h, hh, habs⟩ := Finset.mem_filter.mp (hZ hi)
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hh
    obtain rfl : h = 2 := by omega
    exact ⟨hi, by simpa only [two_nsmul] using habs⟩
  refine (profile_le_of_halfStrips hP.toIsProfile (by norm_num) hz (by omega) hrow).trans ?_
  have hdR : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [hZcard, div_le_iff₀ (by positivity)]
  have hcapR : 2 * ((2 * A.card - k : ℕ) : ℝ) ≤ d := by exact_mod_cast hcap
  linarith

/-- **Sparse order eighteen.** The checked absent doubles and the half strips settle
the proper missing quotient of this order. -/
theorem band5_periodic_eighteen_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {r : ZMod 18}
    (hn : ∀ᶠ n : ℕ in U, 6 ∣ n ∧ ¬ 18 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 18 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 18 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 18 3 (rowResidues (S n) 18 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 18 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 18) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 18,
      2 * (windowFiber (S n) (leastPositive (S n)) 18 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 18) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 18 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, ⟨hn6, hn18⟩, ⟨-, -, hr, hS, hW⟩, hAn⟩ := (hn.and (hrow.and hA)).exists
  rw [hAn] at hr hS hW
  have hb : n % 18 = 6 ∨ n % 18 = 12 := by omega
  have hshape : shapeOK 18 (0 :: labelList A) = true := by
    rw [← ZMod.natCast_mod] at hW
    rcases hb with h | h
    · rw [h] at hW
      exact shape_of_support checked_eighteen.1 hS hr hW
    · rw [h] at hW
      exact shape_of_support checked_eighteen.2 hS hr hW
  have hlen := labelList_length hS.zero_mem
  simp only [shapeOK, decide_eq_true_eq, List.length_cons] at hshape
  rcases hshape with h | ⟨hm, hk⟩ | ⟨hm, hk⟩
  · refine (profile_le_of_sparse (m := 4) hP.toIsProfile ht (by norm_num : 0 < 18) ?_).trans
      (by norm_num)
    exact (hrow.and (hA.and hhalf)).mono fun _ hn =>
      ⟨hn.1.1, hn.1.2.1, hn.2.1.symm ▸ (by omega : A.card ≤ 4), hn.2.2⟩
  · exact band5_periodic_le_of_absent_doubles hP hS.zero_mem hk (by omega) (by omega)
      ((hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩)
  · exact band5_periodic_le_of_absent_doubles hP hS.zero_mem hk (by omega) (by omega)
      ((hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩)

/-- An absent pure word forces every member of its label above the cutoff divided by
the length of the word. -/
private theorem labelMember_gt_div_of_absent {S : AddSubmonoid ℕ} {E d h y : ℕ}
    {c : ZMod d} (hy : y ∈ labelMembers S E d c) (_hh : 0 < h)
    (habs : h • c ∉ rowResidues S d E) : E / h < y := by
  obtain ⟨-, -, hyS, hyc⟩ := mem_labelMembers.mp hy
  by_contra! hle
  have hyh := (Nat.mul_le_mul_right h hle).trans (Nat.div_mul_le_self E h)
  have hmem := natCast_mem_rowResidues (x := d) (S.nsmul_mem hyS h)
    (show h • y ≤ E by simpa [smul_eq_mul, mul_comm] using hyh)
  apply habs
  rw [smul_eq_mul, Nat.cast_mul, hyc, ← nsmul_eq_mul] at hmem
  exact hmem

/-- **Sparse order sixteen with one absent double.** Two more labels have absent words
of at most three copies. The exact strip comparison then bounds a five-label row. -/
private theorem band5_periodic_sixteen_le_of_absent_triples {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    {A : Finset (ZMod 16)} (hA0 : 0 ∈ A) (hcard : A.card = 5)
    (hdouble : 1 ≤ (absentBy 16 2 (0 :: labelList A)).length)
    (htriple : 3 ≤ (absentBy 16 3 (0 :: labelList A)).length)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 16 ∣ leastPositive (S n) ∧
      rowResidues (S n) 16 ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod 16, 2 * (windowFiber (S n) (leastPositive (S n)) 16 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 16) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  let D := A.filter fun i => ∃ h ∈ Finset.Icc 2 2, h • i ∉ A
  let T := A.filter fun i => ∃ h ∈ Finset.Icc 2 3, h • i ∉ A
  have hd : 1 ≤ D.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 2)) ▸ hdouble
  obtain ⟨c, hc⟩ : D.Nonempty := Finset.card_pos.mp hd
  obtain ⟨hcA, h, hh, habs⟩ := Finset.mem_filter.mp hc
  obtain rfl : h = 2 := by have := Finset.mem_Icc.mp hh; omega
  have hcT : c ∈ T := Finset.mem_filter.mpr ⟨hcA, 2, by decide, habs⟩
  have ht : 3 ≤ T.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 3)) ▸ htriple
  have ht' : 2 ≤ (T.erase c).card := by
    have := Finset.card_erase_add_one hcT
    omega
  obtain ⟨Z, hZT, hZcard⟩ := Finset.exists_subset_card_eq ht'
  have hcZ : c ∉ Z := fun h => Finset.notMem_erase c T (hZT h)
  have hZA : Z ⊆ A := fun i hi => Finset.mem_of_mem_filter i (Finset.mem_of_mem_erase (hZT hi))
  let R := A \ insert c Z
  have hRcard : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hcA hZA),
      Finset.card_insert_of_notMem hcZ, hZcard, hcard]
  refine profile_le_of_eventually_card_le hP.toIsProfile (C := 5) ?_
  filter_upwards [hrow] with n ⟨hx, hdx, hAn, hfib⟩
  set x := leastPositive (S n)
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  let F (c : ZMod 16) := labelMembers (S n) E 16 c
  have hxS : x ∈ S n := leastPositive_mem hx
  have hpos (c : ZMod 16) (y : ℕ) (hy : y ∈ F c) : x ≤ y :=
    Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩
  have hnat : 2 * (16 * semigroupPrefixCard (S n) E) ≤ 4 * E + 160 := by
    rcases lt_or_ge E x with hxE | hxE
    · have hzero : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := 16)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy =>
            (not_le_of_gt hxE) ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1))
      rw [hzero]
      omega
    have hminc (y : ℕ) (hy : y ∈ F c) : max x (E - E / 2) ≤ y := by
      have h := labelMember_gt_div_of_absent (h := 2) hy (by norm_num) (by rwa [hAn])
      exact max_le (hpos c y hy) (by omega)
    have hminz (i : ZMod 16) (hi : i ∈ Z) (y : ℕ) (hy : y ∈ F i) :
        max x (E - 2 * E / 3) ≤ y := by
      obtain ⟨-, h, hh, hiabs⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase (hZT hi))
      obtain ⟨hh2, hh3⟩ := Finset.mem_Icc.mp hh
      have hlow := labelMember_gt_div_of_absent (h := h) hy (by omega) (by rwa [hAn])
      refine max_le (hpos i y hy) ?_
      have hcases : h = 2 ∨ h = 3 := by omega
      rcases hcases with rfl | rfl <;> omega
    have hsumc := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx hminc (hfib c)
    rw [show E - max x (E - E / 2) = min (E - x) (E / 2) by omega] at hsumc
    have hsumz (i : ZMod 16) (hi : i ∈ Z) :
        2 * (16 * (F i).card) ≤ halfStripLength x (min (E - x) (2 * E / 3)) + 32 := by
      have h := card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx (hminz i hi) (hfib i)
      rwa [show E - max x (E - 2 * E / 3) = min (E - x) (2 * E / 3) by omega] at h
    have hsumR := Finset.sum_le_sum fun i (_ : i ∈ R) =>
      card_labelMembers_le_exact_halfStrip hxS hx (by norm_num) hdx (hpos i) (hfib i)
    have hsumZ := Finset.sum_le_sum hsumz
    rw [Finset.sum_const, smul_eq_mul, hRcard] at hsumR
    rw [Finset.sum_const, smul_eq_mul, hZcard] at hsumZ
    have hAcount : semigroupPrefixCard (S n) E = ∑ i ∈ A, (F i).card := by
      rw [← sum_labelMembers_card (e := 16)]
      exact (Finset.sum_subset (Finset.subset_univ A) fun i _ hi =>
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact hi (hAn ▸ hyc ▸ natCast_mem_rowResidues hyS hyE))).symm
    have hs := Finset.sum_sdiff (Finset.insert_subset hcA hZA) (f := fun i => 2 * (16 * (F i).card))
    rw [Finset.sum_insert hcZ] at hs
    rw [hAcount, Finset.mul_sum, Finset.mul_sum, ← hs]
    linarith only [hsumc, hsumZ, hsumR, halfStripLength_band5_sixteen_le hx hxE]
  have hreal : (2 : ℝ) * (16 * semigroupPrefixCard (S n) E) ≤ 4 * E + 160 := by exact_mod_cast hnat
  have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  linarith

/-- **Sparse order sixteen.** A compatible target is a multiple of four. The checked
absent-word counts supply either the usual half strips or the exact five-label bound. -/
theorem band5_periodic_sixteen_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {r : ZMod 16}
    (hn : ∀ᶠ n : ℕ in U, 4 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 16 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 16 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 16 3 (rowResidues (S n) 16 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 16 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 16) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 16,
      2 * (windowFiber (S n) (leastPositive (S n)) 16 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 16) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 16 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, hn4, ⟨-, -, hr, hS, hW⟩, hAn⟩ := (hn.and (hrow.and hA)).exists
  rw [hAn] at hr hS hW
  have hb : n % 16 = 0 ∨ n % 16 = 4 ∨ n % 16 = 8 ∨ n % 16 = 12 := by omega
  have hshape : shapeOK 16 (0 :: labelList A) = true := by
    rw [← ZMod.natCast_mod] at hW
    rcases hb with h | h | h | h
    · rw [h] at hW
      exact shape_of_support checked_sixteen.1 hS hr hW
    · rw [h] at hW
      exact shape_of_support checked_sixteen.2.1 hS hr hW
    · rw [h] at hW
      exact shape_of_support checked_sixteen.2.2.1 hS hr hW
    · rw [h] at hW
      exact shape_of_support checked_sixteen.2.2.2 hS hr hW
  have hlen := labelList_length hS.zero_mem
  have hcard := hS.card
  have hsparse : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 16 ∣ leastPositive (S n) ∧
      rowResidues (S n) 16 ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod 16, 2 * (windowFiber (S n) (leastPositive (S n)) 16 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 16 :=
    (hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
  by_cases hsmall : A.card ≤ 4
  · refine (profile_le_of_sparse (m := 4) hP.toIsProfile ht (by norm_num : 0 < 16) ?_).trans
      (by norm_num)
    exact hsparse.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1.symm ▸ hsmall, h.2.2.2⟩
  have hcard5 : A.card = 5 := by omega
  simp only [shapeOK, decide_eq_true_eq, List.length_cons] at hshape
  rcases hshape with h | hk | ⟨hk, ht⟩
  · omega
  · exact band5_periodic_le_of_absent_doubles hP hS.zero_mem hk (by omega) (by omega) hsparse
  · exact band5_periodic_sixteen_le_of_absent_triples hP hS.zero_mem hcard5 hk ht hsparse

/-- Counts of absent words are unchanged under an additive relabeling. -/
private theorem absentBy_image_length {d : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (h0 : 0 ∈ A) (σ : ZMod d ≃+ ZMod d) {k : ℕ} (hk : 2 ≤ k) :
    (absentBy d k (0 :: labelList (A.image σ))).length = (absentBy d k (0 :: labelList A)).length := by
  classical
  have hσ0 : (0 : ZMod d) ∈ A.image σ := by simpa using Finset.mem_image_of_mem σ h0
  rw [band5_absentBy_length hσ0 hk, band5_absentBy_length h0 hk]
  have hfilter : (A.image σ).filter (fun i => ∃ h ∈ Finset.Icc 2 k, h • i ∉ A.image σ) =
      (A.filter fun i => ∃ h ∈ Finset.Icc 2 k, h • i ∉ A).image σ := by
    rw [Finset.filter_image]
    congr 1
    ext i
    have hmem (j : ℕ) : j • σ i ∈ A.image σ ↔ j • i ∈ A := by
      rw [← map_nsmul]
      refine ⟨fun h => ?_, Finset.mem_image_of_mem σ⟩
      obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h
      exact σ.injective heq ▸ hc
    simp only [Finset.mem_filter, hmem]
  rw [hfilter, Finset.card_image_of_injective _ σ.injective]

/-- The strip width from an absent-word bound, with the whole cutoff available at zero. -/
private def sparsePureWidth (E h : ℕ) : ℕ := if h = 0 then E else (h - 1) * E / h

/-- A feasible sum of exact strips passes to the profile. The onset supplied for each
label can be the minimum element or a lower bound from one of its absent pure words. -/
private theorem band5_periodic_le_of_exactStrips {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    {d : ℕ} [NeZero d] {A : Finset (ZMod d)} (bound : ZMod d → ℕ)
    (hbound : ∀ c ∈ A, bound c = 0 ∨ ∃ j ∈ Finset.Icc 2 (bound c), j • c ∉ A)
    (hbudget : ∀ x E : ℕ, 0 < x → x ≤ E →
      4 * (∑ c ∈ A, halfStripLength x (min (E - x) (sparsePureWidth E (bound c)))) ≤ d * E)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / d) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine profile_le_of_eventually_card_le hP.toIsProfile (C := A.card) ?_
  filter_upwards [hrow] with n ⟨hx, hdx, hA, hfib⟩
  set x := leastPositive (S n)
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  let F (c : ZMod d) := labelMembers (S n) E d c
  have hxS : x ∈ S n := leastPositive_mem hx
  have hpos (c : ZMod d) (y : ℕ) (hy : y ∈ F c) : x ≤ y :=
    Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩
  have hnat : 8 * d * semigroupPrefixCard (S n) E ≤ d * E + 8 * d * A.card := by
    rcases lt_or_ge E x with hxE | hxE
    · have hzero : semigroupPrefixCard (S n) E = 0 := by
        rw [← sum_labelMembers_card (e := d)]
        exact Finset.sum_eq_zero fun c _ => Finset.card_eq_zero.mpr
          (Finset.eq_empty_of_forall_notMem fun y hy =>
            (not_le_of_gt hxE) ((hpos c y hy).trans (mem_labelMembers.mp hy).2.1))
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    have hwidth (c : ZMod d) (hc : c ∈ A) (y : ℕ) (hy : y ∈ F c) :
        max x (E - sparsePureWidth E (bound c)) ≤ y := by
      refine max_le (hpos c y hy) ?_
      rcases hbound c hc with hz | ⟨j, hj, habs⟩
      · simp [sparsePureWidth, hz]
      obtain ⟨hj2, hjle⟩ := Finset.mem_Icc.mp hj
      have hh : 0 < bound c := by omega
      have hlow := labelMember_gt_div_of_absent (h := j) hy (by omega) (by rwa [hA])
      have hyj : E ≤ j * y := by
        have hp := (Nat.div_lt_iff_lt_mul (by omega : 0 < j)).mp hlow
        simpa only [Nat.mul_comm] using hp.le
      have hyh := hyj.trans (Nat.mul_le_mul_right y hjle)
      have hdiv : E - y ≤ (bound c - 1) * E / bound c := (Nat.le_div_iff_mul_le hh).mpr (by
        calc
          (E - y) * bound c = E * bound c - y * bound c := Nat.sub_mul _ _ _
          _ ≤ E * bound c - E := Nat.sub_le_sub_left (by simpa only [Nat.mul_comm] using hyh) _
          _ = (bound c - 1) * E := by rw [Nat.sub_mul, Nat.one_mul, mul_comm E (bound c)])
      rw [sparsePureWidth, ite_eq_right hh.ne']
      omega
    have hcount (c : ZMod d) (hc : c ∈ A) :
        2 * (d * (F c).card) ≤ halfStripLength x (min (E - x) (sparsePureWidth E (bound c))) + 2 * d := by
      have h := card_labelMembers_le_exact_halfStrip hxS hx hd hdx (hwidth c hc) (hfib c)
      rwa [show E - max x (E - sparsePureWidth E (bound c)) =
        min (E - x) (sparsePureWidth E (bound c)) by omega] at h
    have hsum := Finset.sum_le_sum hcount
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hAcount : semigroupPrefixCard (S n) E = ∑ c ∈ A, (F c).card := by
      rw [← sum_labelMembers_card (e := d)]
      exact (Finset.sum_subset (Finset.subset_univ A) fun c _ hc =>
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨-, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact hc (hA ▸ hyc ▸ natCast_mem_rowResidues hyS hyE))).symm
    rw [← hAcount] at hsum
    calc
      8 * d * semigroupPrefixCard (S n) E = 4 * (2 * (d * semigroupPrefixCard (S n) E)) := by ring
      _ ≤ 4 * ((∑ c ∈ A, halfStripLength x (min (E - x) (sparsePureWidth E (bound c)))) +
          A.card * (2 * d)) := Nat.mul_le_mul_left 4 hsum
      _ = 4 * (∑ c ∈ A, halfStripLength x (min (E - x) (sparsePureWidth E (bound c)))) +
          8 * d * A.card := by ring
      _ ≤ d * E + 8 * d * A.card := Nat.add_le_add_right (hbudget x E hx hxE) _
  have hreal : (8 : ℝ) * d * semigroupPrefixCard (S n) E ≤ d * E + 8 * d * A.card := by exact_mod_cast hnat
  have hE := mul_le_mul_of_nonneg_left (Nat.floor_le (show (0 : ℝ) ≤ (4 / 21 : ℝ) * n by positivity)) hdR.le
  have hscaled : (8 * d : ℝ) * semigroupPrefixCard (S n) E ≤
      (8 * d : ℝ) * (n * (1 / 42) + A.card) := by nlinarith only [hreal, hE]
  exact le_of_mul_le_mul_left hscaled (by positivity)


/-- The exact five-label comparison when the shorter absent words overlap. -/
private theorem band5_periodic_seventeen_five_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    {A : Finset (ZMod 17)} (hA0 : 0 ∈ A) (hcard : A.card = 5)
    (h₂ : 1 ≤ (absentBy 17 2 (0 :: labelList A)).length)
    (h₃ : 4 ≤ (absentBy 17 3 (0 :: labelList A)).length)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 17 ∣ leastPositive (S n) ∧
      rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod 17, 2 * (windowFiber (S n) (leastPositive (S n)) 17 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 17) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  let D := A.filter fun i => ∃ h ∈ Finset.Icc 2 2, h • i ∉ A
  let T := A.filter fun i => ∃ h ∈ Finset.Icc 2 3, h • i ∉ A
  have hd : 1 ≤ D.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 2)) ▸ h₂
  obtain ⟨c, hc⟩ : D.Nonempty := Finset.card_pos.mp hd
  obtain ⟨hcA, j, hj, hjabs⟩ := Finset.mem_filter.mp hc
  have hcT : c ∈ T := Finset.mem_filter.mpr ⟨hcA, j,
    Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), hjabs⟩
  have ht : 4 ≤ T.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 3)) ▸ h₃
  have ht' : 3 ≤ (T.erase c).card := by
    have := Finset.card_erase_add_one hcT
    omega
  obtain ⟨Z, hZT, hZ⟩ := Finset.exists_subset_card_eq ht'
  have hcZ : c ∉ Z := fun h => Finset.notMem_erase c T (hZT h)
  have hZA : Z ⊆ A := fun i hi => Finset.mem_of_mem_filter i (Finset.mem_of_mem_erase (hZT hi))
  have hsub : insert c Z ⊆ A := Finset.insert_subset hcA hZA
  let R := A \ insert c Z
  have hR : R.card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hcZ, hZ, hcard]
  let k (i : ZMod 17) : ℕ := if i = c then 2 else if i ∈ Z then 3 else 0
  refine band5_periodic_le_of_exactStrips hP k ?_ ?_ hrow
  · intro i _
    by_cases hi : i = c
    · subst i
      exact Or.inr ⟨j, by simpa [k] using hj, hjabs⟩
    · by_cases hiZ : i ∈ Z
      · obtain ⟨-, h, hh, hmiss⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase (hZT hiZ))
        exact Or.inr ⟨h, by simpa [k, hi, hiZ] using hh, hmiss⟩
      · exact Or.inl (by simp [k, hi, hiZ])
  · intro x E hx hxE
    let F (i : ZMod 17) : ℕ := halfStripLength x (min (E - x) (sparsePureWidth E (k i)))
    have hs := Finset.sum_sdiff hsub (f := F)
    rw [Finset.sum_insert hcZ] at hs
    have hcF : F c = halfStripLength x (min (E - x) (E / 2)) := by simp [F, k, sparsePureWidth]
    have hZF : ∑ i ∈ Z, F i = 3 * halfStripLength x (min (E - x) (2 * E / 3)) := by
      rw [Finset.sum_congr rfl (g := fun _ => halfStripLength x (min (E - x) (2 * E / 3))) (fun i hi => by
        have hi' : i ≠ c := by rintro rfl; exact hcZ hi
        simp [F, k, hi, hi', sparsePureWidth]),
        Finset.sum_const, smul_eq_mul, hZ]
    have hRF : ∑ i ∈ R, F i = halfStripLength x (E - x) := by
      rw [Finset.sum_congr rfl (g := fun _ => halfStripLength x (E - x)) (fun i hi => by
        obtain ⟨-, hi⟩ := Finset.mem_sdiff.mp hi
        simp only [Finset.mem_insert, not_or] at hi
        simp [F, k, sparsePureWidth, hi.1, hi.2]),
        Finset.sum_const, smul_eq_mul, hR, Nat.one_mul]
    change 4 * (∑ i ∈ A, F i) ≤ 17 * E
    rw [← hs, hcF, hZF, hRF]
    linarith only [halfStripLength_band5_seventeen_five_le hx hxE]

/-- The exact six-label comparison using three doubles and two other absent pure words. -/
private theorem band5_periodic_seventeen_six_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    {A : Finset (ZMod 17)} (hA0 : 0 ∈ A) (hcard : A.card = 6)
    (h₂ : 3 ≤ (absentBy 17 2 (0 :: labelList A)).length)
    (h₃ : 4 ≤ (absentBy 17 3 (0 :: labelList A)).length)
    (h₆ : 5 ≤ (absentBy 17 6 (0 :: labelList A)).length)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 17 ∣ leastPositive (S n) ∧
      rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod 17, 2 * (windowFiber (S n) (leastPositive (S n)) 17 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 17) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  let D := A.filter fun i => ∃ h ∈ Finset.Icc 2 2, h • i ∉ A
  let T := A.filter fun i => ∃ h ∈ Finset.Icc 2 3, h • i ∉ A
  let V := A.filter fun i => ∃ h ∈ Finset.Icc 2 6, h • i ∉ A
  have hd : 3 ≤ D.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 2)) ▸ h₂
  have ht : 4 ≤ T.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 3)) ▸ h₃
  have hv : 5 ≤ V.card := (band5_absentBy_length hA0 (by norm_num : 2 ≤ 6)) ▸ h₆
  have hDT : D ⊆ T := by
    intro i hi
    obtain ⟨hiA, j, hj, hmiss⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiA, j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), hmiss⟩
  have hTV : T ⊆ V := by
    intro i hi
    obtain ⟨hiA, j, hj, hmiss⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiA, j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), hmiss⟩
  obtain ⟨Z, hZD, hZ⟩ := Finset.exists_subset_card_eq hd
  have hZT := hZD.trans hDT
  obtain ⟨c, hc⟩ : (T \ Z).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hZT, hZ]
    omega)
  obtain ⟨hcT, hcZ⟩ := Finset.mem_sdiff.mp hc
  have hcsub := Finset.insert_subset (hTV hcT) (hZT.trans hTV)
  obtain ⟨q, hq⟩ : (V \ insert c Z).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hcsub, Finset.card_insert_of_notMem hcZ, hZ]
    omega)
  obtain ⟨hqV, hqZ'⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hqc, hqZ⟩ : q ≠ c ∧ q ∉ Z := by simpa only [Finset.mem_insert, not_or] using hqZ'
  have hQV : insert q (insert c Z) ⊆ V := Finset.insert_subset hqV hcsub
  have hsub : insert q (insert c Z) ⊆ A := hQV.trans (Finset.filter_subset _ A)
  let R := A \ insert q (insert c Z)
  have hR : R.card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hqZ',
      Finset.card_insert_of_notMem hcZ, hZ, hcard]
  let k (i : ZMod 17) : ℕ := if i = q then 6 else if i = c then 3 else if i ∈ Z then 2 else 0
  refine band5_periodic_le_of_exactStrips hP k ?_ ?_ hrow
  · intro i _
    by_cases hiq : i = q
    · subst i
      obtain ⟨-, j, hj, hmiss⟩ := Finset.mem_filter.mp hqV
      exact Or.inr ⟨j, by simpa [k] using hj, hmiss⟩
    · by_cases hic : i = c
      · subst i
        obtain ⟨-, j, hj, hmiss⟩ := Finset.mem_filter.mp hcT
        exact Or.inr ⟨j, by simpa [k, hiq] using hj, hmiss⟩
      · by_cases hiZ : i ∈ Z
        · obtain ⟨-, j, hj, hmiss⟩ := Finset.mem_filter.mp (hZD hiZ)
          exact Or.inr ⟨j, by simpa [k, hiq, hic, hiZ] using hj, hmiss⟩
        · exact Or.inl (by simp [k, hiq, hic, hiZ])
  · intro x E hx hxE
    let F (i : ZMod 17) : ℕ := halfStripLength x (min (E - x) (sparsePureWidth E (k i)))
    have hs := Finset.sum_sdiff hsub (f := F)
    rw [Finset.sum_insert hqZ', Finset.sum_insert hcZ] at hs
    have hqF : F q = halfStripLength x (min (E - x) (5 * E / 6)) := by simp [F, k, sparsePureWidth]
    have hcF : F c = halfStripLength x (min (E - x) (2 * E / 3)) := by
      simp [F, k, hqc.symm, sparsePureWidth]
    have hZF : ∑ i ∈ Z, F i = 3 * halfStripLength x (min (E - x) (E / 2)) := by
      rw [Finset.sum_congr rfl (g := fun _ => halfStripLength x (min (E - x) (E / 2))) (fun i hi => by
        have hiq : i ≠ q := by rintro rfl; exact hqZ hi
        have hic : i ≠ c := by rintro rfl; exact hcZ hi
        simp [F, k, hi, hiq, hic, sparsePureWidth]), Finset.sum_const, smul_eq_mul, hZ]
    have hRF : ∑ i ∈ R, F i = halfStripLength x (E - x) := by
      rw [Finset.sum_congr rfl (g := fun _ => halfStripLength x (E - x)) (fun i hi => by
        obtain ⟨-, hi⟩ := Finset.mem_sdiff.mp hi
        simp only [Finset.mem_insert, not_or] at hi
        simp [F, k, hi.1, hi.2.1, hi.2.2, sparsePureWidth]),
        Finset.sum_const, smul_eq_mul, hR, Nat.one_mul]
    change 4 * (∑ i ∈ A, F i) ≤ 17 * E
    rw [← hs, hqF, hcF, hZF, hRF]
    linarith only [halfStripLength_band5_seventeen_six_le hx hxE]

/-- **Sparse order seventeen.** Normalize the nonzero target and use the checked short
absent words to bound the physical strips. -/
theorem band5_periodic_seventeen_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {r : ZMod 17}
    (hn : ∀ᶠ n : ℕ in U, ¬ 17 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 17 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 17 3 (rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 17) - (r + r)))
    (hhalf : ∀ᶠ n : ℕ in U, ∀ c : ZMod 17,
      2 * (windowFiber (S n) (leastPositive (S n)) 17 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 17) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, hn17, ⟨-, -, hr, hS, hW⟩, hAn⟩ := (hn.and (hrow.and hA)).exists
  rw [hAn] at hr hS hW
  obtain ⟨σ, hσ⟩ := exists_band5_target_normalization (by decide : Nat.Prime 17) hn17
  have hnorm : ¬ WordSum (A.image σ) 3 ((1 : ZMod 17) - (σ r + σ r)) := by
    rwa [← map_add, ← hσ, ← map_sub, wordSum_image_iff]
  have hS' := hS.image σ
  have hshape := shape_of_support checked_seventeen hS' (Finset.mem_image_of_mem σ hr) hnorm
  have hlen := labelList_length hS'.zero_mem
  rw [Finset.card_image_of_injective _ σ.injective] at hlen
  simp only [shapeOK, decide_eq_true_eq, List.length_cons,
    absentBy_image_length hS.zero_mem σ (by norm_num : 2 ≤ 2),
    absentBy_image_length hS.zero_mem σ (by norm_num : 2 ≤ 3),
    absentBy_image_length hS.zero_mem σ (by norm_num : 2 ≤ 6)] at hshape
  have hsparse : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 17 ∣ leastPositive (S n) ∧
      rowResidues (S n) 17 ⌊(4 / 21 : ℝ) * n⌋₊ = A ∧
      ∀ c : ZMod 17, 2 * (windowFiber (S n) (leastPositive (S n)) 17 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 17 :=
    (hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
  rcases hshape with h | ⟨h, hd | ⟨hd, ht⟩⟩ | ⟨h, hd, ht, hv⟩
  · refine (profile_le_of_sparse (m := 4) hP.toIsProfile ht (by norm_num : 0 < 17) ?_).trans
      (by norm_num)
    exact hsparse.mono fun _ h' => ⟨h'.1, h'.2.1, h'.2.2.1.symm ▸ (by omega : A.card ≤ 4), h'.2.2.2⟩
  · exact band5_periodic_le_of_absent_doubles hP hS.zero_mem hd (by omega) (by omega) hsparse
  · exact band5_periodic_seventeen_five_le hP hS.zero_mem (by omega) hd ht hsparse
  · exact band5_periodic_seventeen_six_le hP hS.zero_mem (by omega) hd ht hv hsparse

end Erdos361
