module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Padding, windows and word omission

A positive member `y` of a submonoid `S` pads: adding `y` keeps members in `S`, so each residue
class modulo `y` meets `S` in a final segment. The residues of the members up to `T` (the
projected prefix) are therefore represented exactly once in the last window `(T - y, T]`, and a
word of cutoffs whose total stays below `τ + y` cannot reach a non-member `τ` modulo `y`. Along
a profile the projected prefixes have the window mass as their limit. Inside one window, fibers
of a label with few holes add up to a run of a full period, which padding turns into a filled
tail. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Shared

open OpenMathAgents (sumFinset)

/-! ## Padding and the last window -/

/-- **Padding.** -/
theorem padding : Padding := by
  intro S y z w hy hz hzw hmod
  have hmod' := (ZMod.natCast_eq_natCast_iff' w z y).mp hmod
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod')
  have hpad : z + q * y ∈ S := S.add_mem hz (by simpa [smul_eq_mul] using S.nsmul_mem hy q)
  rwa [show z + q * y = w by rw [Nat.mul_comm, ← hq]; omega] at hpad

/-- Membership in the last window `(T - y, T]`. -/
theorem mem_lastWindow {y T z : ℕ} : z ∈ lastWindow y T ↔ z ≤ T ∧ T < z + y := by
  simp [lastWindow]

/-- A member up to `T` pads to a member of the last window with the same residue. -/
theorem exists_mem_lastWindow {S : AddSubmonoid ℕ} {y T z : ℕ} (hy : y ∈ S) (hy0 : 0 < y)
    (hz : z ∈ S) (hzT : z ≤ T) : ∃ z' ∈ lastWindow y T, z' ∈ S ∧ (z' : ZMod y) = z := by
  have hdiv := Nat.div_add_mod (T - z) y
  have hmod := Nat.mod_lt (T - z) hy0
  refine ⟨z + y * ((T - z) / y), mem_lastWindow.mpr ⟨by omega, by omega⟩,
    S.add_mem hz (by simpa [smul_eq_mul, Nat.mul_comm] using S.nsmul_mem hy ((T - z) / y)),
    by simp⟩

/-- Two integers of the last window with the same residue are equal. -/
theorem eq_of_mem_lastWindow {y T z z' : ℕ} (hz : z ∈ lastWindow y T)
    (hz' : z' ∈ lastWindow y T) (h : (z : ZMod y) = z') : z = z' := by
  rw [mem_lastWindow] at hz hz'
  have hmod := (ZMod.natCast_eq_natCast_iff' z z' y).mp h
  rcases le_total z z' with hle | hle
  · have hsub := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    rw [Nat.mod_eq_of_lt (by omega)] at hsub
    omega
  · have hsub := Nat.sub_mod_eq_zero_of_mod_eq hmod
    rw [Nat.mod_eq_of_lt (by omega)] at hsub
    omega

/-- **One window representative per occupied phase.** -/
theorem projectedPrefixCard : ProjectedPrefixCard := by
  intro S y T hy hy0
  classical
  have himage : ((lastWindow y T).filter (· ∈ S)).image (fun z : ℕ => (z : ZMod y)) =
      rowResidues S y T := by
    ext r
    simp only [rowResidues, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨z, ⟨hzW, hzS⟩, rfl⟩
      exact ⟨z, ⟨by have := (mem_lastWindow.mp hzW).1; omega, hzS⟩, rfl⟩
    · rintro ⟨z, ⟨hzT, hzS⟩, rfl⟩
      obtain ⟨z', hz'W, hz'S, hz'⟩ := exists_mem_lastWindow (T := T) hy hy0 hzS (by omega)
      exact ⟨z', ⟨hz'W, hz'S⟩, hz'⟩
  have hinj : Set.InjOn (fun z : ℕ => (z : ZMod y)) ((lastWindow y T).filter (· ∈ S)) :=
    fun z hz z' hz' h =>
      eq_of_mem_lastWindow (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1 h
  refine ⟨?_, fun r hr => ?_⟩
  · rw [← himage, Finset.card_image_of_injOn hinj]
  · rw [← himage] at hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hzW, hzS⟩ := Finset.mem_filter.mp hz
    exact ⟨z, ⟨hzW, hzS, rfl⟩, fun z' ⟨hz'W, _, h⟩ => eq_of_mem_lastWindow hz'W hzW h⟩

/-- The projected prefix in prefix counts: `|R(T)| = |S ∩ [1, T]| - |S ∩ [1, T - y]| + [T < y]`,
where the last term counts `0`. -/
theorem card_rowResidues_add {S : AddSubmonoid ℕ} {y T : ℕ} (hy : y ∈ S) (hy0 : 0 < y) :
    (rowResidues S y T).card + semigroupPrefixCard S (T - y) =
      semigroupPrefixCard S T + if T < y then 1 else 0 := by
  classical
  rw [(projectedPrefixCard S y T hy hy0).1]
  split_ifs with hTy
  · rw [Nat.sub_eq_zero_of_le hTy.le, semigroupPrefixCard_zero,
      semigroupPrefixCard_eq_add S (Nat.zero_le T), semigroupPrefixCard_zero]
    have hset : (lastWindow y T).filter (· ∈ S) = insert 0 ((Finset.Ioc 0 T).filter (· ∈ S)) := by
      ext z
      simp only [Finset.mem_filter, mem_lastWindow, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hzT, -⟩, hzS⟩
        rcases Nat.eq_zero_or_pos z with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hz, hzT⟩, hzS⟩
      · rintro (rfl | ⟨⟨-, hzT⟩, hzS⟩)
        · exact ⟨⟨Nat.zero_le T, by omega⟩, S.zero_mem⟩
        · exact ⟨⟨hzT, by omega⟩, hzS⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
    omega
  · rw [semigroupPrefixCard_eq_add S (Nat.sub_le T y)]
    have hset : (lastWindow y T).filter (· ∈ S) = (Finset.Ioc (T - y) T).filter (· ∈ S) := by
      ext z
      simp only [Finset.mem_filter, mem_lastWindow, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hzT, hTz⟩, hzS⟩
        exact ⟨⟨by omega, hzT⟩, hzS⟩
      · rintro ⟨⟨hTz, hzT⟩, hzS⟩
        exact ⟨⟨hzT, by omega⟩, hzS⟩
    rw [hset]
    omega

/-! ## Word omission -/

/-- **Word omission.** -/
theorem wordOmission : WordOmission := by
  intro S τ y h T hτ hy hy0 hsum hmem
  classical
  obtain ⟨f, hf, hfsum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hmem
  have hlift (i : Fin h) : ∃ z, (z ≤ T i ∧ z ∈ S) ∧ (z : ZMod y) = f i := by
    obtain ⟨z, hz, hzf⟩ := Finset.mem_image.mp (hf i)
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    exact ⟨z, ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT), hzS⟩, hzf⟩
  choose g hg hgf using hlift
  have hZS : ∑ i, g i ∈ S := S.sum_mem fun i _ => (hg i).2
  have hZT : ∑ i, g i ≤ ∑ i, T i := Finset.sum_le_sum fun i _ => (hg i).1
  have hZτ : ((∑ i, g i : ℕ) : ZMod y) = τ := by
    rw [← hfsum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hgf i
  rcases le_or_gt (∑ i, g i) τ with hle | hgt
  · exact hτ (padding S y _ τ hy hZS hle hZτ.symm)
  · have hmod := (ZMod.natCast_eq_natCast_iff' _ τ y).mp hZτ
    have hdvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Two sets in a finite group whose sizes add up to more than the group sum to every element. -/
theorem exists_add_eq_of_card_lt {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (h : Fintype.card G < A.card + B.card) (x : G) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  have hmeet : ¬ Disjoint A (B.image (fun b => x - b)) := by
    intro hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    rw [Finset.card_image_of_injective _ sub_right_injective] at hunion
    have := Finset.card_le_univ (A ∪ B.image (fun b => x - b))
    omega
  obtain ⟨a, haA, ha⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨x - b, haA, b, hb, sub_add_cancel x b⟩

/-! ## Limits of projected prefixes -/

/-- The real value of a truncated difference of naturals. -/
theorem natCast_sub_eq_max (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

/-- **Limit of the normalized projected prefix.** -/
theorem projectedPrefixLimit : ProjectedPrefixLimit := by
  intro l S P y Y hP hy T t hT
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hpos : ∀ᶠ n in l, 0 < y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn0
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  -- The lower cutoff `T n - y n` has the limit `max (t - Y) 0`.
  have hsub : Tendsto (fun n => ((T n - y n : ℕ) : ℝ) / n) l (𝓝 (max (t - Y) 0)) := by
    have hlim := (hT.sub hy.tendsto).max (tendsto_const_nhds (x := (0 : ℝ)))
    refine hlim.congr fun n => ?_
    rw [natCast_sub_eq_max, ← max_div_div_right (Nat.cast_nonneg n), zero_div, sub_div]
  have hupper := profileAlongCutoffs l S P hP T t hT
  have hlower := profileAlongCutoffs l S P hP _ _ hsub
  have hzero : P (max (t - Y) 0) = P (t - Y) := by
    rcases le_total (t - Y) 0 with h | h
    · rw [max_eq_right h, profile_of_nonpos hP h, profile_of_nonpos hP le_rfl]
    · rw [max_eq_left h]
  -- The count of `0` is negligible.
  have hind : Tendsto (fun n => ((if T n < y n then 1 else 0 : ℕ) : ℝ) / n) l (𝓝 0) := by
    refine tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop (Eventually.of_forall fun n => ?_)
    split_ifs <;> simp
  have heq : ∀ᶠ n in l, (semigroupPrefixCard (S n) (T n) : ℝ) / n -
      (semigroupPrefixCard (S n) (T n - y n) : ℝ) / n +
        ((if T n < y n then 1 else 0 : ℕ) : ℝ) / n =
      ((rowResidues (S n) (y n) (T n)).card : ℝ) / n := by
    filter_upwards [hy.mem, hpos] with n hyn hy0
    have hcount := card_rowResidues_add (T := T n) hyn hy0
    have hcount' : ((rowResidues (S n) (y n) (T n)).card : ℝ) +
        semigroupPrefixCard (S n) (T n - y n) =
        semigroupPrefixCard (S n) (T n) + ((if T n < y n then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hcount
    rw [← sub_div, ← add_div]
    congr 1
    linarith
  rw [windowMass, ← hzero]
  simpa using ((hupper.sub hlower).add hind).congr' heq

/-- **Window mass bounds.** -/
theorem windowMassBounds : WindowMassBounds := by
  intro l _ S P y Y hP hy
  have hfloor (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) l (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht))
  have hlim (t : ℝ) (ht : 0 ≤ t) := projectedPrefixLimit l S P y Y hP hy _ t (hfloor t ht)
  have hzero (t : ℝ) (ht : t ≤ 0) : windowMass P Y t = 0 := by
    rw [windowMass, profile_of_nonpos hP ht, profile_of_nonpos hP (by linarith [hy.pos]),
      sub_zero]
  have hnonneg (t : ℝ) : 0 ≤ windowMass P Y t :=
    sub_nonneg.mpr (profile_monotone hP (by linarith [hy.pos]))
  refine ⟨fun t t' htt' => ?_, fun t t' htt' => ?_, fun t => ⟨hnonneg t, ?_⟩⟩
  · rcases le_total t 0 with ht | ht
    · rw [hzero t ht]
      exact hnonneg t'
    · refine le_of_tendsto_of_tendsto' (hlim t ht) (hlim t' (ht.trans htt')) fun n => ?_
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact_mod_cast Finset.card_le_card (rowResidues_mono _ _
        (Nat.floor_le_floor (mul_le_mul_of_nonneg_right htt' (Nat.cast_nonneg n))))
  · have h1 := profile_sub_le hP htt'
    have h2 := profile_monotone hP (by linarith : t - Y ≤ t' - Y)
    unfold windowMass
    linarith
  · rcases le_total t 0 with ht | ht
    · rw [hzero t ht]
      exact hy.pos.le
    · refine le_of_tendsto_of_tendsto (hlim t ht) hy.tendsto ?_
      filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
      have hy0 : 0 < y n := by
        by_contra h
        rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hn
        exact lt_irrefl _ hn
      have : NeZero (y n) := ⟨hy0.ne'⟩
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact_mod_cast (Finset.card_le_univ _).trans (ZMod.card (y n)).le

/-- A shared inward trim preserves cutoff inheritance under every integer multiplicity. -/
theorem inwardTrimWithInheritance (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (y : ℕ → ℕ) (Y : ℝ) (τ : ℕ → ℕ) (τ₀ : ℝ) (h : ℕ) (t : Fin h → ℝ)
    (hP : IsProfile l S P) (hy : IsActualPeriod l S y Y)
    (hτ : Tendsto (fun n => (τ n : ℝ) / n) l (𝓝 τ₀)) (_ : 0 < τ₀ + Y)
    (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i ≤ τ₀ + Y) :
    ∃ T : Fin h → ℕ → ℕ, (∀ i n, (T i n : ℝ) ≤ t i * n) ∧
      (∀ i, Tendsto (fun n => (T i n : ℝ) / n) l (𝓝 (t i))) ∧
      (∀ᶠ n in l, ∑ i, T i n + 1 ≤ τ n + y n) ∧
      (∀ i j, t i ≤ t j → ∀ n, T i n ≤ T j n) ∧
      (∀ i, Tendsto (fun n => ((rowResidues (S n) (y n) (T i n)).card : ℝ) / n) l
        (𝓝 (windowMass P Y (t i)))) ∧
      ∀ (i j : Fin h) (k : ℕ), (k : ℝ) * t i ≤ t j → ∀ n, k * T i n ≤ T j n := by
  have hn0 : ∀ᶠ n in l, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hfloor (i : Fin h) : Tendsto (fun n : ℕ => (⌊t i * n⌋₊ : ℝ) / n) l (𝓝 (t i)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (ht i)))
  -- The excess of the floors over the budget.
  set ξ : ℕ → ℕ := fun n => ∑ i, ⌊t i * n⌋₊ + 1 - (τ n + y n) with hξ
  have hξle (n : ℕ) : (ξ n : ℝ) ≤ max 0 ((∑ i, t i) * n + 1 - τ n - y n) := by
    have hfl : ((∑ i, ⌊t i * n⌋₊ : ℕ) : ℝ) ≤ (∑ i, t i) * n := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (ht i) (Nat.cast_nonneg n))
    rw [hξ]
    dsimp only
    rw [natCast_sub_eq_max]
    push_cast at hfl ⊢
    rw [max_comm]
    exact max_le_max le_rfl (by linarith)
  have hξlim : Tendsto (fun n => (ξ n : ℝ) / n) l (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => max 0 ((∑ i, t i) + 1 / (n : ℝ) - τ n / n - y n / n)) l
        (𝓝 (max 0 ((∑ i, t i) + 0 - τ₀ - Y))) :=
      tendsto_const_nhds.max ((((tendsto_const_nhds.add
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop)).sub hτ).sub
          hy.tendsto))
    rw [show max 0 ((∑ i, t i) + 0 - τ₀ - Y) = 0 from max_eq_left (by linarith)] at hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hn0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    refine (hξle n).trans (le_of_eq ?_)
    rw [max_mul_of_nonneg _ _ hn'.le, zero_mul]
    congr 1
    field_simp
  -- The trimmed cutoffs.
  have htrim (i : Fin h) : Tendsto (fun n : ℕ => ((⌊t i * n⌋₊ - ξ n : ℕ) : ℝ) / n) l (𝓝 (t i)) := by
    have hlo : Tendsto (fun n : ℕ => (⌊t i * n⌋₊ : ℝ) / n - (ξ n : ℝ) / n) l (𝓝 (t i)) := by
      simpa using (hfloor i).sub hξlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo (hfloor i) (fun n => ?_) (fun n => ?_)
    · rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      rw [natCast_sub_eq_max ⌊t i * n⌋₊ (ξ n)]
      apply le_max_left
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg n)
  refine ⟨fun i n => ⌊t i * n⌋₊ - ξ n, fun i n => ?_, htrim, ?_, fun i j hij n => ?_,
    fun i => projectedPrefixLimit l S P y Y hP hy _ _ (htrim i), ?_⟩
  · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      (Nat.floor_le (mul_nonneg (ht i) (Nat.cast_nonneg n)))
  · have hypos : ∀ᶠ n in l, 0 < y n := by
      filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hn
      exact lt_irrefl _ hn
    by_cases hall : ∀ i, t i = 0
    · filter_upwards [hypos] with n hn
      simp [hall]
      omega
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hti : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm hi)
    -- Eventually the positive cutoff absorbs the whole excess.
    have hcover : ∀ᶠ n in l, ξ n ≤ ⌊t i * n⌋₊ := by
      have hdiff := (hfloor i).sub hξlim
      rw [sub_zero] at hdiff
      filter_upwards [hdiff.eventually (lt_mem_nhds hti), hn0] with n hn hn'
      have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
      have : 0 < (⌊t i * n⌋₊ : ℝ) / n - (ξ n : ℝ) / n := by linarith
      rw [← sub_div, div_pos_iff_of_pos_right hn'', sub_pos] at this
      exact_mod_cast this.le
    filter_upwards [hcover] with n hn
    have hle : ∑ j, (⌊t j * n⌋₊ - ξ n) + ξ n ≤ ∑ j, ⌊t j * n⌋₊ := by
      have hterm : ∀ j ∈ Finset.univ, (⌊t j * n⌋₊ - ξ n) + (if j = i then ξ n else 0) ≤
          ⌊t j * n⌋₊ := by
        intro j _
        split_ifs with hji
        · subst hji
          omega
        · omega
      have := Finset.sum_le_sum hterm
      rwa [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
        ite_eq_left (Finset.mem_univ i)] at this
    have hξn : ξ n = ∑ j, ⌊t j * n⌋₊ + 1 - (τ n + y n) := rfl
    omega
  · exact Nat.sub_le_sub_right
      (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg n))) _
  · intro i j k hk n
    by_cases hk₀ : k = 0
    · simp [hk₀]
    have hfloor' : k * ⌊t i * n⌋₊ ≤ ⌊t j * n⌋₊ := by
      apply (Nat.le_floor_iff (mul_nonneg (ht j) (Nat.cast_nonneg n))).mpr
      push_cast
      calc (k : ℝ) * (⌊t i * n⌋₊ : ℝ) ≤ k * (t i * n) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (ht i) (Nat.cast_nonneg n)))
              (Nat.cast_nonneg k)
        _ ≤ t j * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg n)
    rw [Nat.mul_sub]
    exact (Nat.sub_le_sub_right hfloor' _).trans
      (Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk₀)) _)

/-- **Inward trim.** -/
theorem inwardTrim : InwardTrim := by
  intro l S P y Y τ τ₀ h t hP hy hτ hpos ht hsum
  obtain ⟨T, hle, hlim, hb, hn, hproj, -⟩ :=
    inwardTrimWithInheritance l S P y Y τ τ₀ h t hP hy hτ hpos ht hsum
  exact ⟨T, hle, hlim, hb, hn, hproj⟩

/-- **Two slots.** -/
theorem twoSlots : TwoSlots := by
  intro l _ S P a y Y hP hy u v hu hv huv
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, -, hbudget, -, hcard⟩ := inwardTrim l S P y Y (fun n => n) 1 2 ![u, v]
    hP.toIsProfile hy hone (by linarith [hy.pos]) (fun i => by fin_cases i <;> simpa)
    (by simpa [Fin.sum_univ_two] using huv)
  have hle : ∀ᶠ n in l, ((rowResidues (S n) (y n) (T 0 n)).card : ℝ) / n +
      ((rowResidues (S n) (y n) (T 1 n)).card : ℝ) / n ≤ (y n : ℝ) / n := by
    filter_upwards [hbudget, hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)]
      with n hb hn hyn hYn
    have hy0 : 0 < y n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hYn
      exact lt_irrefl _ hYn
    have : NeZero (y n) := ⟨hy0.ne'⟩
    have hω := wordOmission (S n) n (y n) 2 (fun i => T i n) hn hyn hy0
      (by simpa [Fin.sum_univ_two] using hb)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    by_contra hlt
    push Not at hlt
    have hlt' : Fintype.card (ZMod (y n)) < (rowResidues (S n) (y n) (T 0 n)).card +
        (rowResidues (S n) (y n) (T 1 n)).card := by
      rw [ZMod.card]
      exact_mod_cast hlt
    obtain ⟨c, hc, d, hd, hcd⟩ := exists_add_eq_of_card_lt hlt' (n : ZMod (y n))
    refine hω ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨![c, d], fun i => ?_, ?_⟩)
    · fin_cases i
      · exact hc
      · exact hd
    · simpa [Fin.sum_univ_two] using hcd
  have hlim := le_of_tendsto_of_tendsto ((hcard 0).add (hcard 1)) hy.tendsto hle
  simpa using hlim

/-! ## Filled tails -/

/-- Two sets of naturals below `a` and `b`, missing `d_A` and `d_B` values, sum to every integer
of `[D, a + b - 2 - D]`, where `D = d_A + d_B` is below both `a` and `b`: each such integer has
more than `D` representations by pairs below `a` and `b`, and each missing value spoils at most
one. -/
theorem exists_add_eq_of_holes {A B : Finset ℕ} {a b g : ℕ} (hA : A ⊆ Finset.range a)
    (hB : B ⊆ Finset.range b) (ha : a - A.card + (b - B.card) < a)
    (hb : a - A.card + (b - B.card) < b) (hg : a - A.card + (b - B.card) ≤ g)
    (hg' : g + (a - A.card + (b - B.card)) + 2 ≤ a + b) : ∃ i ∈ A, ∃ j ∈ B, i + j = g := by
  classical
  set I := Finset.Icc (g + 1 - b) (min (a - 1) g) with hI
  have hIcard : a - A.card + (b - B.card) < I.card := by
    rw [hI, Nat.card_Icc]
    omega
  have hAc : (Finset.range a \ A).card = a - A.card := by
    rw [Finset.card_sdiff_of_subset hA, Finset.card_range]
  have hBc : (Finset.range b \ B).card = b - B.card := by
    rw [Finset.card_sdiff_of_subset hB, Finset.card_range]
  have hbad₁ : (I.filter (· ∉ A)).card ≤ a - A.card := by
    rw [← hAc]
    refine Finset.card_le_card fun i hi => ?_
    simp only [hI, Finset.mem_filter, Finset.mem_Icc] at hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hi.2⟩
  have hbad₂ : (I.filter (fun i => g - i ∉ B)).card ≤ b - B.card := by
    rw [← hBc]
    refine Finset.card_le_card_of_injOn (fun i => g - i) (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · simp only [hI, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (show g - i < b by omega), hi.2⟩
    · simp only [hI, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi hj
      simp only at hij
      omega
  obtain ⟨i, hiI, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := I.filter (· ∉ A) ∪ I.filter (fun i => g - i ∉ B)) (t := I)
    (by have := Finset.card_union_le (I.filter (· ∉ A)) (I.filter (fun i => g - i ∉ B)); omega)
  simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hi
  have hig : i ≤ g := by
    simp only [hI, Finset.mem_Icc] at hiI
    omega
  exact ⟨i, hi.1 hiI, g - i, hi.2 hiI, by omega⟩

/-- **Run of two fibers.** Two subsets of `[0, φ)` with `d₀ + d₁` missing values, where
`2(d₀ + d₁) < φ`, sum to every integer of `[d₀ + d₁, d₀ + d₁ + φ)`. -/
theorem run_two {G₀ G₁ : Finset ℕ} {φ r : ℕ} (h₀ : G₀ ⊆ Finset.range φ)
    (h₁ : G₁ ⊆ Finset.range φ) (hD : 2 * (φ - G₀.card + (φ - G₁.card)) + 1 ≤ φ) (hr : r < φ) :
    ∃ i ∈ G₀, ∃ j ∈ G₁, i + j = φ - G₀.card + (φ - G₁.card) + r :=
  exists_add_eq_of_holes h₀ h₁ (by omega) (by omega) (by omega) (by omega)

/-- **Run of three fibers.** Three subsets of `[0, φ)` with `d₀ + d₁ + d₂ < φ` missing values sum
to every integer of `[d₀ + d₁ + d₂, d₀ + d₁ + d₂ + φ)`. The first two cover the interval
`[d₀ + d₁, 2φ - 2 - d₀ - d₁]`, and the third has no gap long enough to escape it. -/
theorem run_three {G₀ G₁ G₂ : Finset ℕ} {φ r : ℕ} (h₀ : G₀ ⊆ Finset.range φ)
    (h₁ : G₁ ⊆ Finset.range φ) (h₂ : G₂ ⊆ Finset.range φ)
    (hD : φ - G₀.card + (φ - G₁.card) + (φ - G₂.card) + 1 ≤ φ) (hr : r < φ) :
    ∃ i ∈ G₀, ∃ j ∈ G₁, ∃ k ∈ G₂,
      i + j + k = φ - G₀.card + (φ - G₁.card) + (φ - G₂.card) + r := by
  set D := φ - G₀.card + (φ - G₁.card)
  obtain ⟨m, hm, k, hk, hmk⟩ := exists_add_eq_of_holes (A := Finset.range (2 * φ - 1 - 2 * D))
    (g := φ - G₂.card + r) le_rfl h₂ (by rw [Finset.card_range]; omega)
    (by rw [Finset.card_range]; omega) (by rw [Finset.card_range]; omega)
    (by rw [Finset.card_range]; omega)
  have hm' := Finset.mem_range.mp hm
  obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := D + m) h₀ h₁ (by omega)
    (by omega) (by omega) (by omega)
  exact ⟨i, hi, j, hj, k, hk, by omega⟩

/-- The fiber of a label in a window injects into the offsets `g < y / e` with `w + e g ∈ S`,
where `w` is the least integer of that label in the window. -/
theorem card_windowFiber_le {S : AddSubmonoid ℕ} {y e T : ℕ} {α : ZMod e} {w : ℤ}
    {G : Finset ℕ} (he : 0 < e) (hey : e ∣ y)
    (hw : ((w : ℤ) : ZMod e) = α ∧ (T : ℤ) - y < w ∧ w ≤ (T : ℤ) - y + e)
    (hG : ∀ g < y / e, (∃ m ∈ S, (m : ℤ) = w + e * g) → g ∈ G) :
    (windowFiber S y e T α).card ≤ G.card := by
  obtain ⟨hwα, hlo, hhi⟩ := hw
  obtain ⟨φ, hφ⟩ : ∃ φ, y / e = φ := ⟨_, rfl⟩
  rw [hφ] at hG
  have hyφ : (e : ℤ) * φ = y := by
    rw [← hφ]
    exact_mod_cast Nat.mul_div_cancel' hey
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  -- Each element of the fiber is `w + e q` with `0 ≤ q < y / e`.
  have hkey (z : ℕ) (hz : z ∈ windowFiber S y e T α) :
      ∃ q : ℤ, (z : ℤ) = w + e * q ∧ 0 ≤ q ∧ q < φ ∧ z ∈ S := by
    simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
    obtain ⟨⟨hzT, hTz⟩, hzα, hzS⟩ := hz
    have hdvd : (e : ℤ) ∣ (z : ℤ) - w := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hwα, Int.cast_natCast, hzα]
    obtain ⟨q, hq⟩ := hdvd
    have hzT' : (z : ℤ) ≤ T := by exact_mod_cast hzT
    have hTz' : (T : ℤ) < z + y := by exact_mod_cast hTz
    refine ⟨q, by linarith, ?_, ?_, hzS⟩
    · have : (e : ℤ) * (-1) < e * q := by linarith
      have := lt_of_mul_lt_mul_left this he'.le
      omega
    · have : (e : ℤ) * q < e * φ := by linarith
      exact lt_of_mul_lt_mul_left this he'.le
  choose! q hq using hkey
  refine Finset.card_le_card_of_injOn (fun z => (q z).toNat) (fun z hz => ?_)
    (fun z hz z' hz' h => ?_)
  · obtain ⟨hzq, hq0, hqφ, hzS⟩ := hq z hz
    have htoNat := Int.toNat_of_nonneg hq0
    exact hG _ (show (q z).toNat < φ by omega) ⟨z, hzS, by rw [htoNat, hzq]⟩
  · obtain ⟨hzq, hq0, -, -⟩ := hq z hz
    obtain ⟨hzq', hq0', -, -⟩ := hq z' hz'
    have h' : q z = q z' := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h
      simp only [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg hq0'] at this
      exact this
    have : (z : ℤ) = z' := by rw [hzq, hzq', h']
    exact_mod_cast this

/-- A run of a full period from `w + e D` fills the tail: every integer `z ≥ w + e D` with
`z ≡ w` modulo `e` is in `S`, by padding with `y = e φ`. -/
theorem mem_of_run {S : AddSubmonoid ℕ} {y e φ D : ℕ} {W : ℤ} (hy : y ∈ S) (hyφ : e * φ = y)
    (hφ : 0 < φ) (he : 0 < e) (hrun : ∀ r < φ, ∃ M ∈ S, (M : ℤ) = W + e * (D + r)) {z : ℕ}
    (hz : (e : ℤ) ∣ z - W) (hzW : W + e * D ≤ z) : z ∈ S := by
  obtain ⟨q, hq⟩ := hz
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hqD : (D : ℤ) ≤ q := by
    have : (e : ℤ) * D ≤ e * q := by linarith
    exact le_of_mul_le_mul_left this he'
  obtain ⟨M, hMS, hM⟩ := hrun ((q - D).toNat % φ) (Nat.mod_lt _ hφ)
  have hsplit := Nat.mod_add_div (q - D).toNat φ
  have htoNat := Int.toNat_of_nonneg (sub_nonneg.mpr hqD)
  have hzM : z = M + (q - D).toNat / φ * y := by
    have hcast : ((q - D).toNat % φ : ℤ) + φ * ((q - D).toNat / φ : ℕ) = q - D := by
      rw [← htoNat]
      exact_mod_cast hsplit
    have hyφ' : (e : ℤ) * φ = y := by exact_mod_cast hyφ
    zify
    rw [← hyφ']
    push_cast at hcast hM ⊢
    linear_combination hq - hM - e * hcast
  rw [hzM]
  exact S.add_mem hMS (by simpa [smul_eq_mul] using S.nsmul_mem hy _)

/-- **Filled tails from fibers.** -/
theorem filledTails : FilledTails := by
  intro S y e k T α w hy he hey hk hw hholes z hz hzw
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, y / e = φ := ⟨_, rfl⟩
  have hyφ : e * φ = y := hφ ▸ Nat.mul_div_cancel' hey
  -- The offsets of the members of each fiber.
  let G (i : Fin k) : Finset ℕ :=
    (Finset.range φ).filter (fun g : ℕ => ∃ m ∈ S, (m : ℤ) = w i + e * g)
  have hGsub (i : Fin k) : G i ⊆ Finset.range φ := Finset.filter_subset _ _
  have hGholes (i : Fin k) : φ - (G i).card ≤ windowHoles S y e (T i) (α i) := by
    have := card_windowFiber_le (S := S) (T := T i) (G := G i) he hey (hw i)
      fun g hg hm => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hφ ▸ hg), hm⟩
    unfold windowHoles
    omega
  have hmem (i : Fin k) {g : ℕ} (hg : g ∈ G i) : ∃ m ∈ S, (m : ℤ) = w i + e * g :=
    (Finset.mem_filter.mp hg).2
  -- The target is congruent to the least integers.
  have hdvd : (e : ℤ) ∣ (z : ℤ) - ∑ i, w i := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hz, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (hw i).1
  have hD : ∑ i, w i + e * ∑ i, ((φ - (G i).card : ℕ) : ℤ) ≤ z := by
    refine le_trans ?_ hzw
    have : ∑ i, ((φ - (G i).card : ℕ) : ℤ) ≤ ∑ i, (windowHoles S y e (T i) (α i) : ℤ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast hGholes i
    have he' : (0 : ℤ) ≤ e := by positivity
    nlinarith
  rcases hk with rfl | rfl
  · rw [ite_eq_left rfl, Fin.sum_univ_two] at hholes
    have hφ0 : 0 < φ := by
      have := hGholes 0
      have := hGholes 1
      omega
    refine mem_of_run hy hyφ hφ0 he (D := φ - (G 0).card + (φ - (G 1).card)) (fun r hr => ?_)
      hdvd (by simpa [Fin.sum_univ_two] using hD)
    obtain ⟨i, hi, j, hj, hij⟩ := run_two (hGsub 0) (hGsub 1)
      (by have := hGholes 0; have := hGholes 1; omega) hr
    obtain ⟨m₀, hm₀S, hm₀⟩ := hmem 0 hi
    obtain ⟨m₁, hm₁S, hm₁⟩ := hmem 1 hj
    refine ⟨m₀ + m₁, S.add_mem hm₀S hm₁S, ?_⟩
    have hij' : (i : ℤ) + j = ((φ - (G 0).card + (φ - (G 1).card) + r : ℕ) : ℤ) := by
      exact_mod_cast hij
    rw [Fin.sum_univ_two]
    push_cast at hij' ⊢
    linear_combination hm₀ + hm₁ + e * hij'
  · rw [ite_eq_right (by decide), Fin.sum_univ_three] at hholes
    have hφ0 : 0 < φ := by
      have := hGholes 0
      have := hGholes 1
      have := hGholes 2
      omega
    refine mem_of_run hy hyφ hφ0 he
      (D := φ - (G 0).card + (φ - (G 1).card) + (φ - (G 2).card)) (fun r hr => ?_)
      hdvd (by simpa [Fin.sum_univ_three] using hD)
    obtain ⟨i, hi, j, hj, l, hl, hijl⟩ := run_three (hGsub 0) (hGsub 1) (hGsub 2)
      (by have := hGholes 0; have := hGholes 1; have := hGholes 2; omega) hr
    obtain ⟨m₀, hm₀S, hm₀⟩ := hmem 0 hi
    obtain ⟨m₁, hm₁S, hm₁⟩ := hmem 1 hj
    obtain ⟨m₂, hm₂S, hm₂⟩ := hmem 2 hl
    refine ⟨m₀ + m₁ + m₂, S.add_mem (S.add_mem hm₀S hm₁S) hm₂S, ?_⟩
    have hijl' : (i : ℤ) + j + l =
        ((φ - (G 0).card + (φ - (G 1).card) + (φ - (G 2).card) + r : ℕ) : ℤ) := by
      exact_mod_cast hijl
    rw [Fin.sum_univ_three]
    push_cast at hijl' ⊢
    linear_combination hm₀ + hm₁ + hm₂ + e * hijl'

end Erdos361.Shared
