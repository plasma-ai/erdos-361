module

public import Erdos361.Certificates.T4Generator.Splits
public import Erdos361.Certificates.T4Generator.Sound
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Soundness of the word split checker

`pairTableOK_sound` turns a checked rank table into a dominating pair for the normalized ranks of
supports `0 ∈ D ⊆ A` modulo an order `e ∤ 420` below 65 with the closure `J D ⊆ A`, Kneser's
credit and the omission of a target class `n ≢ 0` with `420 ∣ n`; `tripleTableOK_sound` does the
same for three supports. A unit relabeling first sends the target class to a proper divisor of
`e`. `pairSplitOK_sound` and `tripleSplitOK_sound` read a recognized split's parameters and
real facts, and `optionsCover_some` and `tripleOptionsCover_some` pick the option of a
dominating pair or triple. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Generator

open T4Receivers (maskSet mem_maskSet maskSet_or maskSet_oneBit)
open T4Exclusion (maskSum countMask maskSet_maskSum card_maskSet)

/-! ### Multiples in sumsets -/

section Multiples

variable {G : Type} [AddCommMonoid G] [DecidableEq G]

/-- If `X` holds the multiples `m • d` for `m ≤ M`, then `h • X` holds `j • d` for `j ≤ h M`. -/
theorem nsmul_mem_of_multiples {X : Finset G} {d : G} {M : ℕ} (hX : ∀ m ≤ M, m • d ∈ X) :
    ∀ h j : ℕ, j ≤ h * M → j • d ∈ h • X
  | 0, j, hj => by
    rw [Nat.zero_mul, Nat.le_zero] at hj
    rw [hj, zero_nsmul, zero_nsmul]
    exact Finset.mem_zero.mpr rfl
  | h + 1, j, hj => by
    rw [Nat.succ_mul] at hj
    obtain ⟨j₁, j₂, rfl, h₁, h₂⟩ : ∃ j₁ j₂, j = j₁ + j₂ ∧ j₁ ≤ h * M ∧ j₂ ≤ M :=
      ⟨min j (h * M), j - min j (h * M), by omega, min_le_right _ _, by omega⟩
    rw [succ_nsmul, add_nsmul]
    exact Finset.add_mem_add (nsmul_mem_of_multiples hX h j₁ h₁) (hX j₂ h₂)

omit [DecidableEq G] in
/-- A set holding `0` and `d` holds the multiples `m • d` for `m ≤ 1`. -/
theorem multiples_one {X : Finset G} {d : G} (h0 : 0 ∈ X) (hd : d ∈ X) : ∀ m ≤ 1, m • d ∈ X := by
  intro m hm
  interval_cases m
  · simpa using h0
  · simpa using hd

/-- If `0 ∈ D` and `J • D ⊆ A`, then `A` holds `m • d` for `d ∈ D` and `m ≤ J`. -/
theorem multiples_closure {A D : Finset G} {J : ℕ} (h0 : 0 ∈ D) (hJ : J • D ⊆ A) {d : G}
    (hd : d ∈ D) : ∀ m ≤ J, m • d ∈ A :=
  fun m hm => hJ (nsmul_mem_of_multiples (multiples_one h0 hd) J m (by omega))

/-- Two bounds on multiples add in a sumset. -/
theorem nsmul_mem_add {X Y : Finset G} {d : G} {a b : ℕ} (hX : ∀ j ≤ a, j • d ∈ X)
    (hY : ∀ j ≤ b, j • d ∈ Y) {j : ℕ} (hj : j ≤ a + b) : j • d ∈ X + Y := by
  obtain ⟨j₁, j₂, rfl, h₁, h₂⟩ : ∃ j₁ j₂, j = j₁ + j₂ ∧ j₁ ≤ a ∧ j₂ ≤ b :=
    ⟨min j a, j - min j a, by omega, min_le_right _ _, by omega⟩
  rw [add_nsmul]
  exact Finset.add_mem_add (hX j₁ h₁) (hY j₂ h₂)

end Multiples

/-! ### Unary counts and normalization -/

section Normal

variable {e : ℕ} [NeZero e]

/-- A support whose labels have no multiple `j u = b` for `1 ≤ j ≤ m` has at most
`unaryCount e b m` labels. -/
theorem card_le_unaryCount {b m : ℕ} {C : Finset (ZMod e)}
    (hC : ∀ u ∈ C, ∀ j, 1 ≤ j → j ≤ m → j • u ≠ (b : ZMod e)) : C.card ≤ unaryCount e b m := by
  classical
  unfold unaryCount
  have hnd : ((List.range e).filter fun u =>
      (List.range' 1 m).all fun j => (j * u) % e != b).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn (fun u => u.val) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
      List.all_eq_true, List.mem_range'_1, bne_iff_ne, ne_eq]
    refine ⟨ZMod.val_lt u, fun j hj heq => hC u hu j hj.1 (by omega) ?_⟩
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ← ZMod.natCast_mod, heq]
  · intro u _ w _ h
    exact ZMod.val_injective e h

/-- A unit relabeling sends a target class `n ≢ 0` with `420 ∣ n` to a proper divisor `d` of `e`
that is a multiple of `gcd 420 e`. -/
theorem exists_unit_normal {n : ℕ} (hn : 420 ∣ n) (hb : (n : ZMod e) ≠ 0) :
    ∃ (u : ZMod e) (d : ℕ), IsUnit u ∧ u * (n : ZMod e) = d ∧ d ≠ 0 ∧ d < e ∧ e % d = 0 ∧
      d % Nat.gcd 420 e = 0 := by
  have he := NeZero.pos e
  obtain ⟨d, hde, w, hw, hnd⟩ := ZMod.eq_unit_mul_divisor (n : ZMod e)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact he.ne' (Nat.eq_zero_of_zero_dvd hde)
  have hde' : d ≠ e := by
    rintro rfl
    exact hb (by rw [hnd, ZMod.natCast_self, mul_zero])
  have hdlt : d < e := lt_of_le_of_ne (Nat.le_of_dvd he hde) hde'
  set u : ZMod e := ↑hw.unit⁻¹ with hu
  have hun : u * (n : ZMod e) = d := by
    rw [hnd, hu, ← mul_assoc, hw.val_inv_mul, one_mul]
  refine ⟨u, d, (hw.unit⁻¹).isUnit, hun, hd0, hdlt, Nat.mod_eq_zero_of_dvd hde, ?_⟩
  have hmod : d = (u.val * n) % e := by
    have h1 : ((u.val * n : ℕ) : ZMod e) = (d : ZMod e) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hun]
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdlt, eq_comm] at h2
  rw [hmod]
  exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (Nat.gcd_dvd_right 420 e)).mpr
    (Dvd.dvd.mul_left ((Nat.gcd_dvd_left 420 e).trans hn) _))

omit [NeZero e] in
/-- Multiplication by a unit carries sumsets to sumsets. -/
theorem image_nsmul_mulLeft (u : ZMod e) (X : Finset (ZMod e)) (m : ℕ) :
    (m • X).image (u * ·) = m • X.image (u * ·) :=
  Finset.image_nsmul (AddMonoidHom.mulLeft u) X m

omit [NeZero e] in
/-- Multiplication by a unit carries sums of sets to sums. -/
theorem image_add_mulLeft (u : ZMod e) (X Y : Finset (ZMod e)) :
    (X + Y).image (u * ·) = X.image (u * ·) + Y.image (u * ·) :=
  Finset.image_add (AddMonoidHom.mulLeft u)

end Normal

/-! ### The literal search -/

section Literal

variable {e : ℕ} [NeZero e]

omit [NeZero e] in
/-- A label of least value in a nonempty set. -/
private theorem exists_min_val {X : Finset (ZMod e)} (hX : X.Nonempty) :
    ∃ x ∈ X, ∀ y ∈ X, x.val ≤ y.val := by
  obtain ⟨x, hx, hmin⟩ := X.exists_min_image ZMod.val hX
  exact ⟨x, hx, hmin⟩

/-- The mask of `a` with the bit of `x` added. -/
private theorem maskSet_insert {a : ℕ} (x : ZMod e) :
    maskSet e (a ||| 2 ^ x.val) = insert x (maskSet e a) := by
  rw [maskSet_or, maskSet_oneBit (ZMod.val_lt x), ZMod.natCast_zmod_val, Finset.union_comm,
    Finset.singleton_union]

/-- A completion of the mask `a` to a set `A` whose `h`-fold sumset plus the mask `kd` misses
`b`, by labels from `next` on, makes `litExtend` false. -/
theorem litExtend_false {b h kd : ℕ} (hb : b < e) {A : Finset (ZMod e)}
    (hmiss : (b : ZMod e) ∉ h • A + maskSet e kd) :
    ∀ (left next a : ℕ), maskSet e a ⊆ A → (A \ maskSet e a).card = left →
      (∀ x ∈ A \ maskSet e a, next ≤ x.val) → litExtend e b h kd left next a = false
  | 0, _, _, _, _, _ => rfl
  | left + 1, next, a, hsub, hcard, hnext => by
    classical
    obtain ⟨x, hx, hmin⟩ := exists_min_val
      (Finset.card_pos.mp (by omega : 0 < (A \ maskSet e a).card))
    have hxA := (Finset.mem_sdiff.mp hx).1
    have hxa := (Finset.mem_sdiff.mp hx).2
    have hsub' : maskSet e (a ||| 2 ^ x.val) ⊆ A := by
      rw [maskSet_insert]
      exact Finset.insert_subset hxA hsub
    have hrest : litExtend e b h kd left (x.val + 1) (a ||| 2 ^ x.val) = false := by
      refine litExtend_false hb hmiss left _ _ hsub' ?_ ?_
      · rw [maskSet_insert, Finset.sdiff_insert, Finset.card_erase_of_mem hx, hcard,
          Nat.add_sub_cancel]
      · intro y hy
        rw [maskSet_insert] at hy
        have hy' : y ∈ A \ maskSet e a := by
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy ⊢
          exact ⟨hy.1, hy.2.2⟩
        have hne : y ≠ x := by
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
          exact hy.2.1
        have hle := hmin y hy'
        have hval : y.val ≠ x.val := fun h => hne (ZMod.val_injective e h)
        omega
    rw [litExtend, Bool.eq_false_iff, ne_eq, List.all_eq_true, not_forall]
    refine ⟨x.val, ?_⟩
    simp only [List.mem_range'_1, Bool.or_eq_true, not_imp, not_or, hrest, Bool.false_eq_true,
      not_false_eq_true, and_true]
    refine ⟨⟨hnext x hx, by have := ZMod.val_lt x; omega⟩, ?_, ?_⟩
    · rw [testBit_iff_mem (ZMod.val_lt x), ZMod.natCast_zmod_val]
      exact hxa
    · rw [testBit_iff_mem hb, maskSet_maskSum, maskSet_maskNsmul]
      exact fun hm => hmiss (Finset.add_subset_add (Finset.nsmul_subset_nsmul_left hsub')
        subset_rfl hm)

/-- A short support `D ⊇ d ∋ 0` with a long support `A ⊇ J D` of `r` labels whose sumset
`h A + k D` misses `b`, completing `d` by labels from `next ≥ 1` on, makes `litShort` false. -/
theorem litShort_false {b h k J r : ℕ} (hb : b < e) {A D : Finset (ZMod e)} (h0 : 0 ∈ D)
    (hJ : J • D ⊆ A) (hA : A.card = r) (hmiss : (b : ZMod e) ∉ h • A + k • D) :
    ∀ (left next d : ℕ), maskSet e d ⊆ D → 0 ∈ maskSet e d → (D \ maskSet e d).card = left →
      (∀ x ∈ D \ maskSet e d, next ≤ x.val) → litShort e b h k J r left next d = false := by
  classical
  -- The pruning test fails on every subset of `D`.
  have hprune (d : ℕ) (hd : maskSet e d ⊆ D) :
      litPrune e b h r (maskNsmul e d J) (maskNsmul e d k) = false := by
    have hJd : J • maskSet e d ⊆ A := (Finset.nsmul_subset_nsmul_left hd).trans hJ
    rw [litPrune, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq, not_lt, ← card_maskSet, maskSet_maskNsmul, ← hA]
      exact Finset.card_le_card hJd
    · rw [Bool.eq_false_iff, ne_eq, testBit_iff_mem hb]
      simp only [maskSet_maskSum, maskSet_maskNsmul]
      exact fun hm => hmiss (Finset.add_subset_add (Finset.nsmul_subset_nsmul_left hJd)
        (Finset.nsmul_subset_nsmul_left hd) hm)
  intro left
  induction left with
  | zero =>
    intro next d hd hd0 hcard _
    have hdD : maskSet e d = D := by
      refine Finset.Subset.antisymm hd fun x hx => ?_
      by_contra hxd
      exact (Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxd⟩⟩).ne' hcard
    rw [litShort, hprune d hd, Bool.false_or]
    have hJD : maskSet e (maskNsmul e d J) = J • D := by rw [maskSet_maskNsmul, hdD]
    refine litExtend_false hb (A := A) ?_ _ 1 _ ?_ ?_ ?_
    · rwa [maskSet_maskNsmul, hdD]
    · rw [hJD]
      exact hJ
    · rw [hJD, Finset.card_sdiff_of_subset hJ, hA, ← card_maskSet, hJD]
    · intro x hx
      rw [hJD] at hx
      refine Nat.one_le_iff_ne_zero.mpr fun hx0 => (Finset.mem_sdiff.mp hx).2 ?_
      rw [show x = 0 from (ZMod.val_eq_zero x).mp hx0]
      exact Finset.zero_mem_nsmul h0
  | succ left ih =>
    intro next d hd hd0 hcard hnext
    rw [litShort, hprune d hd, Bool.false_or]
    obtain ⟨x, hx, hmin⟩ := exists_min_val
      (Finset.card_pos.mp (by omega : 0 < (D \ maskSet e d).card))
    have hxD := (Finset.mem_sdiff.mp hx).1
    have hsub' : maskSet e (d ||| 2 ^ x.val) ⊆ D := by
      rw [maskSet_insert]
      exact Finset.insert_subset hxD hd
    have hrest : litShort e b h k J r left (x.val + 1) (d ||| 2 ^ x.val) = false := by
      refine ih _ _ hsub' (by rw [maskSet_insert]; exact Finset.mem_insert_of_mem hd0) ?_ ?_
      · rw [maskSet_insert, Finset.sdiff_insert, Finset.card_erase_of_mem hx, hcard,
          Nat.add_sub_cancel]
      · intro y hy
        rw [maskSet_insert] at hy
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
        have hle := hmin y (Finset.mem_sdiff.mpr ⟨hy.1, hy.2.2⟩)
        have hval : y.val ≠ x.val := fun h => hy.2.1 (ZMod.val_injective e h)
        omega
    rw [Bool.eq_false_iff, ne_eq, List.all_eq_true, not_forall]
    refine ⟨x.val, ?_⟩
    simp only [List.mem_range'_1, not_imp, hrest, Bool.false_eq_true, not_false_eq_true,
      and_true]
    exact ⟨hnext x hx, by have := ZMod.val_lt x; omega⟩

/-- **Literal refutation.** If `litRefuted` passes, no supports `0 ∈ D` of `(v - 1) + 1`
labels and `A ⊇ J D` of `r` labels have `b ∉ h A + k D`. -/
theorem litRefuted_sound {b h k J r v : ℕ} (hb : b < e) (href : litRefuted e b h k J r v = true)
    {A D : Finset (ZMod e)} (h0 : 0 ∈ D) (hD : D.card = v - 1 + 1) (hA : A.card = r)
    (hJ : J • D ⊆ A) (hmiss : (b : ZMod e) ∉ h • A + k • D) : False := by
  classical
  have h1 : maskSet e 1 = {0} := by
    simpa using maskSet_oneBit (e := e) (NeZero.pos e)
  have hfalse := litShort_false hb h0 hJ hA hmiss (v - 1) 1 1 (by rw [h1]; simpa using h0)
    (by rw [h1]; exact Finset.mem_singleton_self 0)
    (by rw [h1, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h0, hD,
      Nat.add_sub_cancel])
    (by
      intro x hx
      rw [h1] at hx
      refine Nat.one_le_iff_ne_zero.mpr fun hx0 => (Finset.mem_sdiff.mp hx).2 ?_
      rw [show x = 0 from (ZMod.val_eq_zero x).mp hx0]
      exact Finset.mem_singleton_self 0)
  rw [litRefuted] at href
  rw [href] at hfalse
  exact Bool.noConfusion hfalse

end Literal

/-! ### Rank tables -/

section Tables

variable {e : ℕ} [NeZero e]

/-- The value of the normalized rank `r/e`. -/
theorem val_rank (r : ℕ) : ((⟨r, e - 1⟩ : NQ).val : ℝ) = r / e := by
  have he := NeZero.pos e
  simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
  push_cast
  rfl

/-- A dominated rank pair gives real bounds for every smaller pair. -/
theorem pairDominated_sound {r v r' v' : ℕ} {table : List (NQ × NQ)}
    (h : pairDominated e r v table = true) (hr : r' ≤ r) (hv : v' ≤ v) :
    ∃ p ∈ table, (r' : ℝ) / e ≤ p.1.val ∧ (v' : ℝ) / e ≤ p.2.val := by
  have he : (0 : ℝ) < e := by exact_mod_cast NeZero.pos e
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hpv
  have h1 := cast_le hpv.1
  have h2 := cast_le hpv.2
  rw [val_rank] at h1 h2
  refine ⟨p, hp, le_trans ?_ h1, le_trans ?_ h2⟩ <;>
    exact div_le_div_of_nonneg_right (by exact_mod_cast ‹_›) he.le

omit [NeZero e] in
/-- The unary facts of nested supports: labels of `A` avoid `b` up to `h` multiples, and labels
of `D` up to `J h + k`. -/
theorem pair_unary {h k J : ℕ} {b : ZMod e} {A D : Finset (ZMod e)} (h0 : 0 ∈ D) (hDA : D ⊆ A)
    (hJ : J • D ⊆ A) (hmiss : b ∉ h • A + k • D) :
    (∀ u ∈ A, ∀ j, 1 ≤ j → j ≤ h → j • u ≠ b) ∧
      ∀ u ∈ D, ∀ j, 1 ≤ j → j ≤ J * h + k → j • u ≠ b := by
  classical
  refine ⟨fun u hu j _ hj heq => hmiss ?_, fun u hu j _ hj heq => hmiss ?_⟩
  · rw [← heq, ← add_zero (j • u)]
    exact Finset.add_mem_add (nsmul_mem_of_multiples (multiples_one (hDA h0) hu) h j
      (by omega)) (Finset.zero_mem_nsmul h0)
  · rw [← heq]
    refine nsmul_mem_add (fun j hj => nsmul_mem_of_multiples (multiples_closure h0 hJ hu) h j
      (by rw [Nat.mul_comm]; exact hj))
      (fun j hj => nsmul_mem_of_multiples (multiples_one h0 hu) k j (by omega)) hj

/-- **Pair table at a normalized target.** At a target `b < e` where `pairTargetOK` passes,
nested supports with the closure, the omission and Kneser's credit have normalized ranks
dominated by a pair of the table. -/
theorem pairTarget_sound {t : PairTable} {b : ℕ} (hb : b < e)
    (ht : pairTargetOK t.h t.k t.J e b t.table t.refs = true) (hh : 1 ≤ t.h) (hk : 1 ≤ t.k)
    {A D : Finset (ZMod e)} (h0 : 0 ∈ D) (hDA : D ⊆ A) (hJ : t.J • D ⊆ A)
    (hmiss : (b : ZMod e) ∉ t.h • A + t.k • D)
    (hrank : t.h * (A.card - 1) + t.k * (D.card - 1) ≤ rankCredit t.h t.k e) :
    ∃ p ∈ t.table, (A.card : ℝ) / e ≤ p.1.val ∧ (D.card : ℝ) / e ≤ p.2.val := by
  classical
  obtain ⟨hAu, hDu⟩ := pair_unary h0 hDA hJ hmiss
  have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, hDA h0⟩
  have hD1 : 1 ≤ D.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hDA' : D.card ≤ A.card := Finset.card_le_card hDA
  have hAun := card_le_unaryCount hAu
  have hDun := card_le_unaryCount hDu
  have hAcr : A.card ≤ 1 + rankCredit t.h t.k e / t.h := by
    have := (Nat.le_div_iff_mul_le hh).mpr (show (A.card - 1) * t.h ≤ rankCredit t.h t.k e by
      rw [Nat.mul_comm]; omega)
    omega
  have hDcr : D.card ≤ 1 + (rankCredit t.h t.k e - t.h * (A.card - 1)) / t.k := by
    have := (Nat.le_div_iff_mul_le hk).mpr
      (show (D.card - 1) * t.k ≤ rankCredit t.h t.k e - t.h * (A.card - 1) by
        rw [Nat.mul_comm]; omega)
    omega
  have hr := List.all_eq_true.mp ht A.card (List.mem_range'_1.mpr ⟨hA1, by omega⟩)
  simp only [pairRankOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  rcases hr with hdom | ⟨x, -, ⟨⟨⟨⟨hxe, hxb⟩, hxr⟩, hxv⟩, hlit⟩⟩
  · exact pairDominated_sound hdom le_rfl (le_min hDA' (le_min hDun hDcr))
  · by_cases hlt : D.card ≤ x.v - 1
    · rcases hxv with hxv | hxv
      · omega
      · exact pairDominated_sound hxv le_rfl hlt
    · obtain ⟨D', h0D', hD'D, hD'⟩ := Finset.exists_subsuperset_card_eq
        (Finset.singleton_subset_iff.mpr h0) (by rw [Finset.card_singleton]; omega)
        (by omega : x.v - 1 + 1 ≤ D.card)
      exact (litRefuted_sound hb hlit (Finset.singleton_subset_iff.mp h0D') hD' rfl
        ((Finset.nsmul_subset_nsmul_left hD'D).trans hJ)
        fun hm => hmiss (Finset.add_subset_add subset_rfl
          (Finset.nsmul_subset_nsmul_left hD'D) hm)).elim

/-- **Pair table.** For a checked table, nested supports `0 ∈ D ⊆ A` modulo an order
`8 ≤ e < 65` with `e ∤ 420`, with the closure `J D ⊆ A`, Kneser's credit and the omission of a
target class `n ≢ 0` with `420 ∣ n`, have normalized ranks dominated by a pair of the table. -/
theorem pairTableOK_sound {t : PairTable} (ht : pairTableOK t = true) (he8 : 8 ≤ e)
    (he : e < 65) (h420 : ¬ e ∣ 420) {n : ℕ} (hn : 420 ∣ n) (hb : (n : ZMod e) ≠ 0)
    {A D : Finset (ZMod e)} (h0 : 0 ∈ D) (hDA : D ⊆ A) (hJ : t.J • D ⊆ A)
    (hmiss : (n : ZMod e) ∉ t.h • A + t.k • D)
    (hrank : t.h * (A.card - 1) + t.k * (D.card - 1) ≤ rankCredit t.h t.k e) :
    ∃ p ∈ t.table, (A.card : ℝ) / e ≤ p.1.val ∧ (D.card : ℝ) / e ≤ p.2.val := by
  classical
  simp only [pairTableOK, Bool.and_eq_true, Nat.ble_eq] at ht
  obtain ⟨⟨⟨hh, hk⟩, -⟩, horders⟩ := ht
  have hord := List.all_eq_true.mp horders e (List.mem_range'_1.mpr ⟨he8, by omega⟩)
  simp only [pairOrderOK, Bool.or_eq_true, beq_iff_eq] at hord
  rcases hord with h0e | hord
  · exact absurd (Nat.dvd_of_mod_eq_zero h0e) h420
  obtain ⟨u, d, hu, hud, hd0, hde, hed, hdg⟩ := exists_unit_normal hn hb
  have hdt := List.all_eq_true.mp hord d (List.mem_range.mpr hde)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hd0, hed, hdg, not_true_eq_false,
    or_false, false_or] at hdt
  have hinj : Function.Injective (u * · : ZMod e → ZMod e) := hu.mul_right_injective
  obtain ⟨p, hp, hpA, hpD⟩ := pairTarget_sound (A := A.image (u * ·)) (D := D.image (u * ·))
    hde hdt hh hk (Finset.mem_image.mpr ⟨0, h0, mul_zero u⟩) (Finset.image_subset_image hDA)
    (by rw [← image_nsmul_mulLeft]; exact Finset.image_subset_image hJ)
    (by
      rw [← image_nsmul_mulLeft, ← image_nsmul_mulLeft, ← image_add_mulLeft, ← hud]
      intro hm
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
      exact hmiss (hinj hxe ▸ hx))
    (by rwa [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj])
  rw [Finset.card_image_of_injective _ hinj] at hpA hpD
  exact ⟨p, hp, hpA, hpD⟩

end Tables

/-! ### Pair splits -/

/-- The real value of a window width: `min (u, (v - (q + 1) l)₊)`. -/
theorem splitWidth_val (cutoff lo hi : NQ) (q : ℕ) :
    ((splitWidth cutoff lo hi q).val : ℝ) =
      min (hi.val : ℝ) (max ((cutoff.val : ℝ) - (q + 1) * lo.val) 0) := by
  rw [splitWidth, NQ.val_min, NQ.val_tsub, NQ.val_nsmul]
  push_cast
  rfl

/-- The real value of an option cap of a pair split. -/
theorem pairOptionCap_val (cutoff lo hi trim : NQ) (i j : ℕ) (p : NQ × NQ) (q : ℕ) :
    ((pairOptionCap cutoff lo hi trim i j p q).val : ℝ) =
      if q < i then ((splitWidth cutoff lo hi q).val : ℝ)
      else if q = i then (splitWidth cutoff lo hi q).val * p.1.val +
        trim.val * max (1 - (p.1.val : ℝ)) 0
      else if q < j then (splitWidth cutoff lo hi q).val * p.1.val
      else (splitWidth cutoff lo hi q).val * p.2.val := by
  unfold pairOptionCap
  by_cases hqi : q < i
  · simp [hqi]
  · by_cases hq : q = i
    · subst hq
      simp only [Nat.blt_eq, lt_irrefl, ↓reduceIte, beq_self_eq_true,
        NQ.val_add, NQ.val_mul, NQ.val_tsub, NQ.val_ofNat]
      push_cast
      rfl
    · have hq' : (q == i) = false := by simpa using hq
      by_cases hqj : q < j
      · simp [hqi, hq', hq, hqj, NQ.val_mul]
      · simp [hqi, hq', hq, hqj, NQ.val_mul]

/-- **Option of a dominating pair.** If the options cover the table and the masses are within
the caps of a pair of the table, some option holds. -/
theorem optionsCover_some {f : NQ × NQ → ℕ → NQ} {size : ℕ} {z : ℕ → ℝ} {p : NQ × NQ}
    (hz : ∀ q < size, z q ≤ (f p q).val) :
    ∀ (table : List (NQ × NQ)) (options : Branches), optionsCover f table options = true →
      p ∈ table → options.Some size z
  | [], _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, .nil, h, _ => by simp [optionsCover] at h
  | p' :: ps, .cons caps _ rest, h, hp => by
    simp only [optionsCover, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · refine Or.inl fun q hq hqs => ?_
      have hcap : ∀ (m : ℕ) (cs : List NQ), capsCover (f p) m cs = true →
          ∀ r (hr : r < cs.length), m + r < size → z (m + r) ≤ (cs[r]'hr).val := by
        intro m cs
        induction cs generalizing m with
        | nil => intro _ r hr; simp at hr
        | cons c cs ih =>
          intro hc r hr hrs
          simp only [capsCover, Bool.and_eq_true] at hc
          cases r with
          | zero => exact (hz m (by omega)).trans (cast_le hc.1)
          | succ r =>
            have := ih (m + 1) hc.2 r (by simpa using hr) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 r] using this
      simpa using hcap 0 caps h.1 q hq (by simpa using hqs)
    · exact Or.inr (optionsCover_some hz ps rest h.2 hp)

/-- The facts of a recognized pair split `(g, i, j, h, k)` with trim `τ` and closure count `J`,
in the reals. -/
structure PairSplitFacts (cutoff lo hi : NQ) (size : ℕ) (word : List ℕ) (rhs : NQ)
    (i j g h k J : ℕ) (trim : NQ) : Prop where
  /-- The word. -/
  word : word = makeWord size i j g h k
  /-- The windows per input. -/
  one_le_g : 1 ≤ g
  /-- The multiplicity of the longer input. -/
  one_le_h : 1 ≤ h
  /-- The multiplicity of the shorter input. -/
  one_le_k : 1 ≤ k
  /-- The closure count. -/
  one_le_J : 1 ≤ J
  /-- The order of the inputs. -/
  lt : i < j
  /-- The shorter cutoff is nonnegative at the greatest scale. -/
  top : (j : ℝ) * hi.val ≤ cutoff.val
  /-- The budget with the trim. -/
  budget : (h : ℝ) * (cutoff.val - i * lo.val - trim.val) + k * (cutoff.val - j * lo.val) ≤
    1 + g * lo.val
  /-- The trim is at most a third of the least scale. -/
  trim_third : 3 * (trim.val : ℝ) ≤ lo.val
  /-- The trim is at most the width of the window `i`. -/
  trim_width : (trim.val : ℝ) ≤ (splitWidth cutoff lo hi i).val
  /-- The trim is at most the longer cutoff at the greatest scale. -/
  trim_top : (trim.val : ℝ) ≤ cutoff.val - i * hi.val
  /-- The right side of the word row. -/
  rhs : (g : ℝ) * hi.val * ((63 + h + k) / 65) + h * trim.val ≤ rhs.val
  /-- The closure count fits. -/
  reps : J = 1 ∨ (J : ℝ) * (cutoff.val - j * lo.val) ≤ cutoff.val - i * hi.val - trim.val

/-- **Pair split.** A recognized pair split has the facts `PairSplitFacts` and a table for its
`(h, k, J)` whose pairs its options cover. -/
theorem pairSplitOK_sound {tables : List PairTable} {cutoff lo hi : NQ} {size : ℕ}
    {word : List ℕ} {rhs : NQ} {options : Branches} (hlohi : (lo.val : ℝ) ≤ hi.val)
    (hok : pairSplitOK tables cutoff lo hi size word rhs options = true) :
    ∃ (i j g h k J : ℕ) (trim : NQ), PairSplitFacts cutoff lo hi size word rhs i j g h k J trim ∧
      ∃ t ∈ tables, t.h = h ∧ t.k = k ∧ t.J = J ∧
        optionsCover (pairOptionCap cutoff lo hi trim i j) t.table options = true := by
  simp only [pairSplitOK, List.any_eq_true] at hok
  obtain ⟨g, -, j, -, hw⟩ := hok
  generalize firstNonzero word = i at hw
  generalize word.getD i 0 = h at hw
  generalize (word.getD j 0 - if Nat.blt j (i + g) then h else 0) = k at hw
  simp only [pairSplitWith, pairSplitTrim, pairSplitReps, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, Nat.blt_eq, Bool.or_eq_true, List.any_eq_true] at hw
  generalize pairTrim cutoff lo i j g h k = trim at hw
  have hJ1 : 1 ≤ pairReps cutoff lo hi trim i j := Nat.le_max_left _ _
  generalize pairReps cutoff lo hi trim i j = J at hw hJ1
  obtain ⟨⟨⟨⟨⟨⟨hword, hg⟩, hh⟩, hk⟩, hij⟩, htop⟩, ⟨⟨⟨⟨⟨hbud, h3⟩, hwid⟩, htt⟩, hrhs⟩,
    hJ, t, ht, ⟨⟨⟨hth, htk⟩, htJ⟩, hcov⟩⟩⟩ := hw
  have hlo : (0 : ℝ) ≤ lo.val := by exact_mod_cast NQ.val_nonneg _
  have htr : (0 : ℝ) ≤ trim.val := by exact_mod_cast NQ.val_nonneg _
  have htop' := cast_le htop
  rw [NQ.val_nsmul] at htop'
  push_cast at htop'
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hjlo : (j : ℝ) * lo.val ≤ j * hi.val := mul_le_mul_of_nonneg_left hlohi (by positivity)
  have hihi : (i : ℝ) * hi.val ≤ j * hi.val :=
    mul_le_mul_of_nonneg_right (by linarith) (hlo.trans hlohi)
  have hilo : (i : ℝ) * lo.val ≤ j * lo.val := mul_le_mul_of_nonneg_right (by linarith) hlo
  have htt' := cast_le htt
  rw [NQ.val_tsub, NQ.val_nsmul] at htt'
  push_cast at htt'
  rw [max_eq_left (by linarith)] at htt'
  refine ⟨i, j, g, h, k, J, trim, ⟨hword, hg, hh, hk, hJ1, hij, htop', ?_, ?_, cast_le hwid,
    htt', ?_, ?_⟩, t, ht, hth, htk, htJ, hcov⟩
  · have hb := cast_le hbud
    simp only [NQ.val_add, NQ.val_nsmul, NQ.val_tsub, NQ.val_ofNat] at hb
    push_cast at hb
    have h1 : (h : ℝ) * (cutoff.val - i * lo.val - trim.val) ≤
        h * max (max ((cutoff.val : ℝ) - i * lo.val) 0 - trim.val) 0 :=
      mul_le_mul_of_nonneg_left (le_trans (by linarith [le_max_left ((cutoff.val : ℝ) - i * lo.val) 0])
        (le_max_left _ _)) (by positivity)
    have h2 : (k : ℝ) * (cutoff.val - j * lo.val) ≤ k * max ((cutoff.val : ℝ) - j * lo.val) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith
  · have h3' := cast_le h3
    rw [NQ.val_nsmul] at h3'
    push_cast at h3'
    exact h3'
  · have hr := cast_le hrhs
    simp only [pairWordBound, NQ.val_add, NQ.val_mul, NQ.val_nsmul] at hr
    have hq : ((⟨63 + h + k, 64⟩ : NQ).val : ℝ) = (63 + h + k) / 65 := by
      simp only [NQ.val, NQ.den]
      push_cast
      norm_num
    push_cast at hr hq ⊢
    rw [hq] at hr
    linarith
  · rcases hJ with hJ | hJ
    · exact Or.inl hJ
    · right
      have hJ' := cast_le hJ
      simp only [NQ.val_nsmul, NQ.val_tsub] at hJ'
      push_cast at hJ'
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ cutoff.val - j * lo.val),
        max_eq_left (by linarith : (0 : ℝ) ≤ cutoff.val - i * hi.val),
        max_eq_left (by linarith : (0 : ℝ) ≤ cutoff.val - i * hi.val - trim.val)] at hJ'
      exact hJ'

/-! ### Three-input splits -/

section Triples

variable {e : ℕ} [NeZero e]

omit [NeZero e] in
/-- The unary facts of three nested supports with their closures. -/
theorem triple_unary {h₀ h₁ h₂ J₀₁ J₀₂ J₁₂ : ℕ} {b : ZMod e} {A D₁ D₂ : Finset (ZMod e)}
    (h0 : 0 ∈ D₂) (h21 : D₂ ⊆ D₁) (h10 : D₁ ⊆ A) (hJ01 : J₀₁ • D₁ ⊆ A) (hJ02 : J₀₂ • D₂ ⊆ A)
    (hJ12 : J₁₂ • D₂ ⊆ D₁) (hmiss : b ∉ h₀ • A + h₁ • D₁ + h₂ • D₂) :
    (∀ u ∈ A, ∀ j, 1 ≤ j → j ≤ h₀ → j • u ≠ b) ∧
      (∀ u ∈ D₁, ∀ j, 1 ≤ j → j ≤ h₀ * J₀₁ + h₁ → j • u ≠ b) ∧
        ∀ u ∈ D₂, ∀ j, 1 ≤ j → j ≤ h₀ * J₀₂ + h₁ * J₁₂ + h₂ → j • u ≠ b := by
  classical
  have h01 : (0 : ZMod e) ∈ D₁ := h21 h0
  have h00 : (0 : ZMod e) ∈ A := h10 h01
  refine ⟨fun u hu j _ hj heq => hmiss ?_, fun u hu j _ hj heq => hmiss ?_,
    fun u hu j _ hj heq => hmiss ?_⟩
  · rw [← heq, ← add_zero (j • u), ← add_zero (j • u)]
    exact Finset.add_mem_add (Finset.add_mem_add (nsmul_mem_of_multiples (multiples_one h00 hu)
      h₀ j (by omega)) (Finset.zero_mem_nsmul h01)) (Finset.zero_mem_nsmul h0)
  · rw [← heq, ← add_zero (j • u)]
    exact Finset.add_mem_add (nsmul_mem_add
      (fun j hj => nsmul_mem_of_multiples (multiples_closure h01 hJ01 hu) h₀ j hj)
      (fun j hj => nsmul_mem_of_multiples (multiples_one h01 hu) h₁ j (by omega)) hj)
      (Finset.zero_mem_nsmul h0)
  · rw [← heq]
    refine nsmul_mem_add (fun j hj => nsmul_mem_add
      (fun j hj => nsmul_mem_of_multiples (multiples_closure h0 hJ02 hu) h₀ j hj)
      (fun j hj => nsmul_mem_of_multiples (multiples_closure h0 hJ12 hu) h₁ j hj) hj)
      (fun j hj => nsmul_mem_of_multiples (multiples_one h0 hu) h₂ j (by omega)) hj

/-- **Triple table at a normalized target.** -/
theorem tripleTarget_sound {t : TripleTable} {b : ℕ} (ht : tripleTargetOK t e b = true)
    (hh₀ : 1 ≤ t.h₀) (hh₁ : 1 ≤ t.h₁) (hh₂ : 1 ≤ t.h₂) {A D₁ D₂ : Finset (ZMod e)}
    (h0 : 0 ∈ D₂) (h21 : D₂ ⊆ D₁) (h10 : D₁ ⊆ A) (hJ01 : t.J₀₁ • D₁ ⊆ A)
    (hJ02 : t.J₀₂ • D₂ ⊆ A) (hJ12 : t.J₁₂ • D₂ ⊆ D₁)
    (hmiss : (b : ZMod e) ∉ t.h₀ • A + t.h₁ • D₁ + t.h₂ • D₂)
    (hrank : t.h₀ * (A.card - 1) + t.h₁ * (D₁.card - 1) + t.h₂ * (D₂.card - 1) ≤
      tripleCredit t e) :
    ∃ p ∈ t.table, (A.card : ℝ) / e ≤ p.1.val ∧ (D₁.card : ℝ) / e ≤ p.2.1.val ∧
      (D₂.card : ℝ) / e ≤ p.2.2.val := by
  classical
  have he : (0 : ℝ) < e := by exact_mod_cast NeZero.pos e
  obtain ⟨hAu, hD₁u, hD₂u⟩ := triple_unary h0 h21 h10 hJ01 hJ02 hJ12 hmiss
  have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, h10 (h21 h0)⟩
  have hD₁1 : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨0, h21 h0⟩
  have hD₂1 : 1 ≤ D₂.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hc₁ : D₁.card ≤ A.card := Finset.card_le_card h10
  have hc₂ : D₂.card ≤ D₁.card := Finset.card_le_card h21
  have hAun := card_le_unaryCount hAu
  have hD₁un := card_le_unaryCount hD₁u
  have hD₂un := card_le_unaryCount hD₂u
  have hAcr : A.card ≤ 1 + tripleCredit t e / t.h₀ := by
    have := (Nat.le_div_iff_mul_le hh₀).mpr (show (A.card - 1) * t.h₀ ≤ tripleCredit t e by
      rw [Nat.mul_comm]; omega)
    omega
  have hD₁cr : D₁.card ≤ 1 + (tripleCredit t e - t.h₀ * (A.card - 1)) / t.h₁ := by
    have := (Nat.le_div_iff_mul_le hh₁).mpr
      (show (D₁.card - 1) * t.h₁ ≤ tripleCredit t e - t.h₀ * (A.card - 1) by
        rw [Nat.mul_comm]; omega)
    omega
  have hD₂cr : D₂.card ≤
      1 + (tripleCredit t e - t.h₀ * (A.card - 1) - t.h₁ * (D₁.card - 1)) / t.h₂ := by
    have := (Nat.le_div_iff_mul_le hh₂).mpr
      (show (D₂.card - 1) * t.h₂ ≤
          tripleCredit t e - t.h₀ * (A.card - 1) - t.h₁ * (D₁.card - 1) by
        rw [Nat.mul_comm]; omega)
    omega
  have hr := List.all_eq_true.mp ht A.card (List.mem_range'_1.mpr ⟨hA1, by omega⟩)
  have hv := List.all_eq_true.mp hr D₁.card (List.mem_range'_1.mpr ⟨hD₁1, by omega⟩)
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hv
  simp only [Bool.and_eq_true] at hpv
  have h1 := cast_le hpv.1.1
  have h2 := cast_le hpv.1.2
  have h3 := cast_le hpv.2
  rw [val_rank] at h1 h2 h3
  refine ⟨p, hp, h1, h2, le_trans ?_ h3⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast (le_min hc₂ (le_min hD₂un hD₂cr))) he.le

/-- **Three-input table.** For a checked table, nested supports `0 ∈ D₂ ⊆ D₁ ⊆ A` modulo an
order `8 ≤ e < 65` with `e ∤ 420`, with the closures, Kneser's credit and the omission of a
target class `n ≢ 0` with `420 ∣ n`, have normalized ranks dominated by a triple of the
table. -/
theorem tripleTableOK_sound {t : TripleTable} (ht : tripleTableOK t = true) (he8 : 8 ≤ e)
    (he : e < 65) (h420 : ¬ e ∣ 420) {n : ℕ} (hn : 420 ∣ n) (hb : (n : ZMod e) ≠ 0)
    {A D₁ D₂ : Finset (ZMod e)} (h0 : 0 ∈ D₂) (h21 : D₂ ⊆ D₁) (h10 : D₁ ⊆ A)
    (hJ01 : t.J₀₁ • D₁ ⊆ A) (hJ02 : t.J₀₂ • D₂ ⊆ A) (hJ12 : t.J₁₂ • D₂ ⊆ D₁)
    (hmiss : (n : ZMod e) ∉ t.h₀ • A + t.h₁ • D₁ + t.h₂ • D₂)
    (hrank : t.h₀ * (A.card - 1) + t.h₁ * (D₁.card - 1) + t.h₂ * (D₂.card - 1) ≤
      tripleCredit t e) :
    ∃ p ∈ t.table, (A.card : ℝ) / e ≤ p.1.val ∧ (D₁.card : ℝ) / e ≤ p.2.1.val ∧
      (D₂.card : ℝ) / e ≤ p.2.2.val := by
  classical
  simp only [tripleTableOK, Bool.and_eq_true, Nat.ble_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hh₀⟩, hh₁⟩, hh₂⟩, -⟩, -⟩, -⟩, horders⟩ := ht
  have hord := List.all_eq_true.mp horders e (List.mem_range'_1.mpr ⟨he8, by omega⟩)
  simp only [tripleOrderOK, Bool.or_eq_true, beq_iff_eq] at hord
  rcases hord with h0e | hord
  · exact absurd (Nat.dvd_of_mod_eq_zero h0e) h420
  obtain ⟨u, d, hu, hud, hd0, hde, hed, hdg⟩ := exists_unit_normal hn hb
  have hdt := List.all_eq_true.mp hord d (List.mem_range.mpr hde)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hd0, hed, hdg, not_true_eq_false,
    or_false, false_or] at hdt
  have hinj : Function.Injective (u * · : ZMod e → ZMod e) := hu.mul_right_injective
  have himg {X Y : Finset (ZMod e)} {m : ℕ} (h : m • X ⊆ Y) :
      m • X.image (u * ·) ⊆ Y.image (u * ·) := by
    rw [← image_nsmul_mulLeft]
    exact Finset.image_subset_image h
  obtain ⟨p, hp, hpA, hpD₁, hpD₂⟩ := tripleTarget_sound (A := A.image (u * ·))
    (D₁ := D₁.image (u * ·)) (D₂ := D₂.image (u * ·)) hdt hh₀ hh₁ hh₂
    (Finset.mem_image.mpr ⟨0, h0, mul_zero u⟩) (Finset.image_subset_image h21)
    (Finset.image_subset_image h10) (himg hJ01) (himg hJ02) (himg hJ12)
    (by
      rw [← image_nsmul_mulLeft, ← image_nsmul_mulLeft, ← image_nsmul_mulLeft,
        ← image_add_mulLeft, ← image_add_mulLeft, ← hud]
      intro hm
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
      exact hmiss (hinj hxe ▸ hx))
    (by simpa only [Finset.card_image_of_injective _ hinj] using hrank)
  simp only [Finset.card_image_of_injective _ hinj] at hpA hpD₁ hpD₂
  exact ⟨p, hp, hpA, hpD₁, hpD₂⟩

end Triples

/-- The real value of an option cap of a three-input split. -/
theorem tripleOptionCap_val (cutoff lo hi : NQ) (t : TripleTable) (p : NQ × NQ × NQ) (q : ℕ) :
    ((tripleOptionCap cutoff lo hi t p q).val : ℝ) =
      if q < t.i₀ then ((splitWidth cutoff lo hi q).val : ℝ)
      else if q < t.i₁ then (splitWidth cutoff lo hi q).val * p.1.val
      else if q < t.i₂ then (splitWidth cutoff lo hi q).val * p.2.1.val
      else (splitWidth cutoff lo hi q).val * p.2.2.val := by
  unfold tripleOptionCap
  by_cases h₀ : q < t.i₀
  · simp [h₀]
  · by_cases h₁ : q < t.i₁
    · simp [h₀, h₁, NQ.val_mul]
    · by_cases h₂ : q < t.i₂
      · simp [h₀, h₁, h₂, NQ.val_mul]
      · simp [h₀, h₁, h₂, NQ.val_mul]

/-- The caps of a list cover a function from the window `m` on. -/
private theorem capsCover_holds {f : ℕ → NQ} {size : ℕ} {z : ℕ → ℝ}
    (hz : ∀ q < size, z q ≤ (f q).val) : ∀ (m : ℕ) (cs : List NQ), capsCover f m cs = true →
      ∀ r (hr : r < cs.length), m + r < size → z (m + r) ≤ (cs[r]'hr).val := by
  intro m cs
  induction cs generalizing m with
  | nil => intro _ r hr; simp at hr
  | cons c cs ih =>
    intro hc r hr hrs
    simp only [capsCover, Bool.and_eq_true] at hc
    cases r with
    | zero => exact (hz m (by omega)).trans (cast_le hc.1)
    | succ r =>
      have := ih (m + 1) hc.2 r (by simpa using hr) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 r] using this

/-- **Option of a dominating triple.** -/
theorem tripleOptionsCover_some {f : NQ × NQ × NQ → ℕ → NQ} {size : ℕ} {z : ℕ → ℝ}
    {p : NQ × NQ × NQ} (hz : ∀ q < size, z q ≤ (f p q).val) :
    ∀ (table : List (NQ × NQ × NQ)) (options : Branches),
      tripleOptionsCover f table options = true → p ∈ table → options.Some size z
  | [], _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, .nil, h, _ => by simp [tripleOptionsCover] at h
  | p' :: ps, .cons caps _ rest, h, hp => by
    simp only [tripleOptionsCover, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl fun q hq hqs => by simpa using capsCover_holds hz 0 caps h.1 q hq (by simpa using hqs)
    · exact Or.inr (tripleOptionsCover_some hz ps rest h.2 hp)

/-- The facts of a recognized three-input split, in the reals. -/
structure TripleSplitFacts (cutoff lo hi : NQ) (size : ℕ) (word : List ℕ) (rhs : NQ)
    (t : TripleTable) : Prop where
  /-- The word. -/
  word : word = makeTripleWord size t
  /-- The order of the inputs. -/
  lt₀₁ : t.i₀ < t.i₁
  /-- The order of the inputs. -/
  lt₁₂ : t.i₁ < t.i₂
  /-- The shortest cutoff is nonnegative at the greatest scale. -/
  top : (t.i₂ : ℝ) * hi.val ≤ cutoff.val
  /-- The budget. -/
  budget : (t.h₀ : ℝ) * (cutoff.val - t.i₀ * lo.val) + t.h₁ * (cutoff.val - t.i₁ * lo.val) +
    t.h₂ * (cutoff.val - t.i₂ * lo.val) ≤ 1 + t.g * lo.val
  /-- The right side of the word row. -/
  rhs : (t.g : ℝ) * hi.val * ((63 + t.h₀ + t.h₁ + t.h₂) / 65) ≤ rhs.val
  /-- The closure counts fit. -/
  reps₀₁ : t.J₀₁ = 1 ∨ (t.J₀₁ : ℝ) * (cutoff.val - t.i₁ * lo.val) ≤ cutoff.val - t.i₀ * hi.val
  /-- The closure counts fit. -/
  reps₀₂ : t.J₀₂ = 1 ∨ (t.J₀₂ : ℝ) * (cutoff.val - t.i₂ * lo.val) ≤ cutoff.val - t.i₀ * hi.val
  /-- The closure counts fit. -/
  reps₁₂ : t.J₁₂ = 1 ∨ (t.J₁₂ : ℝ) * (cutoff.val - t.i₂ * lo.val) ≤ cutoff.val - t.i₁ * hi.val

/-- A checked closure count in the reals. -/
private theorem closureOK_sound {cutoff lo hi : NQ} {i j J : ℕ} (hlohi : (lo.val : ℝ) ≤ hi.val)
    (hij : i ≤ j) (htop : (j : ℝ) * hi.val ≤ cutoff.val) (h : closureOK cutoff lo hi i j J = true) :
    J = 1 ∨ (J : ℝ) * (cutoff.val - j * lo.val) ≤ cutoff.val - i * hi.val := by
  simp only [closureOK, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    have hlo : (0 : ℝ) ≤ lo.val := by exact_mod_cast NQ.val_nonneg _
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : (j : ℝ) * lo.val ≤ j * hi.val := mul_le_mul_of_nonneg_left hlohi (by positivity)
    have h2 : (i : ℝ) * hi.val ≤ j * hi.val := mul_le_mul_of_nonneg_right hij' (hlo.trans hlohi)
    have h' := cast_le h
    simp only [NQ.val_nsmul, NQ.val_tsub] at h'
    push_cast at h'
    rwa [max_eq_left (by linarith), max_eq_left (by linarith)] at h'

/-- **Three-input split.** A recognized three-input split has a listed table with the facts
`TripleSplitFacts` whose triples its options cover. -/
theorem tripleSplitOK_sound {tables : List TripleTable} {cutoff lo hi : NQ} {size : ℕ}
    {word : List ℕ} {rhs : NQ} {options : Branches} (hlohi : (lo.val : ℝ) ≤ hi.val)
    (hok : tripleSplitOK tables cutoff lo hi size word rhs options = true) :
    ∃ t ∈ tables, TripleSplitFacts cutoff lo hi size word rhs t ∧
      tripleOptionsCover (tripleOptionCap cutoff lo hi t) t.table options = true := by
  simp only [tripleSplitOK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hok
  obtain ⟨t, ht, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hword, h01⟩, h12⟩, htop⟩, hbud⟩, hrhs⟩, hc01⟩, hc02⟩, hc12⟩, hcov⟩⟩ := hok
  have hlo : (0 : ℝ) ≤ lo.val := by exact_mod_cast NQ.val_nonneg _
  have htop' := cast_le htop
  rw [NQ.val_nsmul] at htop'
  push_cast at htop'
  have hle (i : ℕ) (hi' : i ≤ t.i₂) : (0 : ℝ) ≤ cutoff.val - i * lo.val := by
    have h1 : (i : ℝ) * lo.val ≤ t.i₂ * lo.val :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hlo
    have h2 : (t.i₂ : ℝ) * lo.val ≤ t.i₂ * hi.val :=
      mul_le_mul_of_nonneg_left hlohi (by positivity)
    linarith
  have htop₁ : (t.i₁ : ℝ) * hi.val ≤ cutoff.val :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h12.le) (hlo.trans hlohi)) htop'
  refine ⟨t, ht, ⟨hword, h01, h12, htop', ?_, ?_, closureOK_sound hlohi h01.le htop₁ hc01,
    closureOK_sound hlohi (h01.trans h12).le htop' hc02, closureOK_sound hlohi h12.le htop' hc12⟩,
    hcov⟩
  · have hb := cast_le hbud
    simp only [NQ.val_add, NQ.val_nsmul, NQ.val_tsub, NQ.val_ofNat] at hb
    push_cast at hb
    rwa [max_eq_left (hle _ (h01.trans h12).le), max_eq_left (hle _ h12.le),
      max_eq_left (hle _ le_rfl)] at hb
  · have hr := cast_le hrhs
    simp only [NQ.val_mul, NQ.val_nsmul] at hr
    have hq : ((⟨63 + t.h₀ + t.h₁ + t.h₂, 64⟩ : NQ).val : ℝ) = (63 + t.h₀ + t.h₁ + t.h₂) / 65 := by
      simp only [NQ.val, NQ.den]
      push_cast
      norm_num
    push_cast at hr hq ⊢
    rw [hq] at hr
    linarith

/-! ### Trees -/

mutual
  /-- The donor leaves of a tree bound the total whenever their context rows hold. -/
  def Tree.Receivers (size : ℕ) (z : ℕ → ℝ) (B : ℝ) : List Row → Tree → Prop
    | _, .leaf _ => True
    | ctx, .receiver _ => (∀ r ∈ ctx, r.Holds size z) → ∑ q ∈ Finset.range size, z q ≤ B
    | ctx, .split word rhs child options =>
      child.Receivers size z B (ctx ++ [wordRow word rhs]) ∧ options.Receivers size z B ctx
  /-- The donor leaves of every option branch. -/
  def Branches.Receivers (size : ℕ) (z : ℕ → ℝ) (B : ℝ) : List Row → Branches → Prop
    | _, .nil => True
    | ctx, .cons caps child rest =>
      child.Receivers size z B (ctx ++ capRows caps) ∧ rest.Receivers size z B ctx
end

mutual
  /-- If every split that `ok` accepts has its word row or one option, a tree whose splits pass
  `ok` is covered once its donor leaves are. -/
  theorem Tree.covered_of_splits {size : ℕ} {z : ℕ → ℝ} {B : ℝ}
      {ok : List ℕ → NQ → Branches → Bool}
      (hok : ∀ word rhs options, ok word rhs options = true →
        (wordRow word rhs).Holds size z ∨ options.Some size z) :
      ∀ (ctx : List Row) (t : Tree), treeSplitsOK ok t = true → t.Receivers size z B ctx →
        t.Covered size z B ctx
    | _, .leaf _, _, _ => trivial
    | _, .receiver _, _, h => h
    | ctx, .split word rhs child options, h, hr => by
      simp only [treeSplitsOK, Bool.and_eq_true] at h
      exact ⟨hok word rhs options h.1.1,
        Tree.covered_of_splits hok _ child h.1.2 hr.1,
        Branches.covered_of_splits hok ctx options h.2 hr.2⟩
  /-- The option branches of a split are covered once their donor leaves are. -/
  theorem Branches.covered_of_splits {size : ℕ} {z : ℕ → ℝ} {B : ℝ}
      {ok : List ℕ → NQ → Branches → Bool}
      (hok : ∀ word rhs options, ok word rhs options = true →
        (wordRow word rhs).Holds size z ∨ options.Some size z) :
      ∀ (ctx : List Row) (bs : Branches), branchSplitsOK ok bs = true →
        bs.Receivers size z B ctx → bs.Covered size z B ctx
    | _, .nil, _, _ => trivial
    | ctx, .cons caps child rest, h, hr => by
      simp only [branchSplitsOK, Bool.and_eq_true] at h
      exact ⟨Tree.covered_of_splits hok _ child h.1 hr.1,
        Branches.covered_of_splits hok ctx rest h.2 hr.2⟩
end

end Erdos361.Certificates.T4Generator
