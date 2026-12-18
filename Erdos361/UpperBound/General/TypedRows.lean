module

public import Erdos361.UpperBound.General.RayPhase
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Typed rows on bin masses

Four kinds of rows bound weighted sums of bin masses. The pair rows are the pair cap itself.
This file proves the other three for any profile, actual period and real cutoffs:

* growth: the `h`-fold sums of the members of `(bot, top]`, shifted by `p` periods, are members
  of `(L, U]` with `L = h bot + p Y` and `U = h top + p Y`, and there are at least `h` times as
  many of them less `h - 1`;
* reflect: the reflections of those sums in the omitted target hold no member, so they leave
  room for the members of a second bin only outside `[1 - U, 1 - L)`;
* rank: the projected windows of a word whose cutoffs total at most `1 + Y` miss the target
  modulo the period, and Kneser's theorem in the stabilizer quotient of their sum bounds their
  total by `(e + h - 2) / e` periods, for an index `e` that does not divide the targets.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset)

/-- Floors of a fixed nonnegative multiple of the target, normalized, tend to the multiple. -/
theorem tendsto_floor_mul_div {l : Filter ℕ} (hl : l ≤ atTop) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => (⌊z * n⌋₊ : ℝ) / n) l (𝓝 z) :=
  ((tendsto_nat_floor_mul_div_atTop hz).comp tendsto_natCast_atTop_atTop).mono_left hl

/-- Integer counts clipped at zero, normalized, tend to the clipped limit. -/
theorem tendsto_toNat_div {l : Filter ℕ} {k : ℕ → ℤ} {c : ℝ}
    (hk : Tendsto (fun n => (k n : ℝ) / n) l (𝓝 c)) :
    Tendsto (fun n => ((k n).toNat : ℝ) / n) l (𝓝 (max c 0)) := by
  refine (hk.max tendsto_const_nhds).congr fun n => ?_
  by_cases h : 0 ≤ k n
  · have hcast : ((k n).toNat : ℝ) = (k n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [hcast, max_eq_left (div_nonneg (by exact_mod_cast h) (Nat.cast_nonneg _))]
  · have hcast : (k n).toNat = 0 := by omega
    have hn : (k n : ℝ) ≤ 0 := by exact_mod_cast (show k n ≤ 0 by omega)
    rw [hcast, Nat.cast_zero, zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _))]

/-- A profile rises by at most the positive part of the increase of the cutoff. -/
theorem profile_sub_le_max {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) (z w : ℝ) : P w - P z ≤ max 0 (w - z) := by
  by_cases h : z ≤ w
  · exact (profile_sub_le hP h).trans (le_max_right _ _)
  · have := profile_monotone hP (le_of_not_ge h)
    exact (sub_nonpos.mpr this).trans (le_max_left _ _)

/-! ## Growth and reflect rows -/

open Classical in
/-- The `h`-fold sums of the members of `(A, B]`, shifted by `p` copies of a member `y`, are
members of `(h A + p y, h B + p y]`, and there are at least `h |X| - (h - 1)` of them. -/
private theorem exists_growthSums (S₀ : AddSubmonoid ℕ) {y : ℕ} (hy : y ∈ S₀) {h : ℕ}
    (hh : 1 ≤ h) (p A B : ℕ) :
    ∃ sums : Finset ℕ, h * ((Finset.Ioc A B).filter (· ∈ S₀)).card ≤ sums.card + (h - 1) ∧
      ∀ z ∈ sums, z ∈ S₀ ∧ h * A + p * y < z ∧ z ≤ h * B + p * y := by
  set X := (Finset.Ioc A B).filter (· ∈ S₀)
  rcases X.eq_empty_or_nonempty with hX | hX
  · refine ⟨∅, ?_, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    rw [hX, Finset.card_empty, mul_zero]
    exact Nat.zero_le _
  have hg := sumsetGrowth h (fun _ => X) hh fun _ => hX
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hg
  refine ⟨(sumFinset fun _ : Fin h => X).image (· + p * y), ?_, fun z hz => ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective (p * y))]
    exact hg
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ w).mp hw
  have hfi (i : Fin h) : f i ∈ Finset.Ioc A B ∧ f i ∈ S₀ := Finset.mem_filter.mp (hf i)
  have hlo : h * (A + 1) ≤ ∑ i, f i := by
    calc h * (A + 1) = ∑ _i : Fin h, (A + 1) := by simp
      _ ≤ ∑ i, f i := Finset.sum_le_sum fun i _ => (Finset.mem_Ioc.mp (hfi i).1).1
  have hhi : ∑ i, f i ≤ h * B := by
    calc ∑ i, f i ≤ ∑ _i : Fin h, B :=
          Finset.sum_le_sum fun i _ => (Finset.mem_Ioc.mp (hfi i).1).2
      _ = h * B := by simp
  refine ⟨S₀.add_mem (S₀.sum_mem fun i _ => (hfi i).2) ?_, by nlinarith,
    Nat.add_le_add_right hhi _⟩
  simpa only [smul_eq_mul] using S₀.nsmul_mem hy p

open Classical in
/-- The finite growth count. -/
private theorem growth_count (S₀ : AddSubmonoid ℕ) {y : ℕ} (hy : y ∈ S₀) {h : ℕ} (hh : 1 ≤ h)
    (p A B : ℕ) :
    h * ((Finset.Ioc A B).filter (· ∈ S₀)).card ≤
      ((Finset.Ioc (h * A + p * y) (h * B + p * y)).filter (· ∈ S₀)).card + (h - 1) := by
  obtain ⟨sums, hcard, hmem⟩ := exists_growthSums S₀ hy hh p A B
  refine hcard.trans (Nat.add_le_add_right (Finset.card_le_card fun z hz => ?_) _)
  obtain ⟨hzS, hz₁, hz₂⟩ := hmem z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hz₁, hz₂⟩, hzS⟩

/-- **Growth limit.** The `h`-fold sums of the members of `(bot, top]`, shifted by `p`
periods, are members of the dilated and shifted bin, so its mass is at least `h` times as
large. -/
theorem growthLimit {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod l S y Y) {h : ℕ}
    (hh : 1 ≤ h) (p : ℕ) {bot top : ℝ} (hbot : 0 ≤ bot) (hbt : bot ≤ top) :
    h * (P top - P bot) ≤ P (h * top + p * Y) - P (h * bot + p * Y) := by
  classical
  have hl := hP.le_atTop
  have hcut (z : ℝ) (hz : 0 ≤ z) : Tendsto
      (fun n : ℕ => ((h * ⌊z * n⌋₊ + p * y n : ℕ) : ℝ) / n) l (𝓝 (h * z + p * Y)) := by
    refine (((tendsto_floor_mul_div hl hz).const_mul (h : ℝ)).add
      (hy.tendsto.const_mul (p : ℝ))).congr fun n => ?_
    push_cast
    ring
  have hU := profileAlongCutoffs l S P hP _ _ (hcut top (hbot.trans hbt))
  have hL := profileAlongCutoffs l S P hP _ _ (hcut bot hbot)
  have hX := ((hP.tendsto top).sub (hP.tendsto bot)).const_mul (h : ℝ)
  have hc := (tendsto_const_div_atTop_nhds_zero_nat ((h : ℝ) - 1)).mono_left hl
  have hlim := le_of_tendsto_of_tendsto (hX.add hL) (hU.add hc) ?_
  · rw [add_zero] at hlim
    linarith
  filter_upwards [hy.mem] with n hyn
  have hAB : ⌊bot * n⌋₊ ≤ ⌊top * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hbt n.cast_nonneg)
  have hcount := growth_count (S n) hyn hh p ⌊bot * n⌋₊ ⌊top * n⌋₊
  have e1 := semigroupPrefixCard_eq_add (S n) hAB
  have e2 := semigroupPrefixCard_eq_add (S n)
    (Nat.add_le_add_right (Nat.mul_le_mul_left h hAB) (p * y n))
  have hcountR := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast [Nat.cast_sub hh] at hcountR
  have e1R : (semigroupPrefixCard (S n) ⌊top * n⌋₊ : ℝ) =
      semigroupPrefixCard (S n) ⌊bot * n⌋₊ +
        (((Finset.Ioc ⌊bot * n⌋₊ ⌊top * n⌋₊).filter (· ∈ S n)).card : ℝ) := by
    exact_mod_cast e1
  have e2R : (semigroupPrefixCard (S n) (h * ⌊top * n⌋₊ + p * y n) : ℝ) =
      semigroupPrefixCard (S n) (h * ⌊bot * n⌋₊ + p * y n) +
        (((Finset.Ioc (h * ⌊bot * n⌋₊ + p * y n) (h * ⌊top * n⌋₊ + p * y n)).filter
          (· ∈ S n)).card : ℝ) := by
    exact_mod_cast e2
  unfold prefixDensity
  have hnum : (h : ℝ) * ((semigroupPrefixCard (S n) ⌊top * n⌋₊ : ℝ) -
      semigroupPrefixCard (S n) ⌊bot * n⌋₊) +
        semigroupPrefixCard (S n) (h * ⌊bot * n⌋₊ + p * y n) ≤
      semigroupPrefixCard (S n) (h * ⌊top * n⌋₊ + p * y n) + ((h : ℝ) - 1) := by
    rw [e1R, e2R]
    linarith
  calc (h : ℝ) * ((semigroupPrefixCard (S n) ⌊top * n⌋₊ : ℝ) / n -
        (semigroupPrefixCard (S n) ⌊bot * n⌋₊ : ℝ) / n) +
        (semigroupPrefixCard (S n) (h * ⌊bot * n⌋₊ + p * y n) : ℝ) / n =
        ((h : ℝ) * ((semigroupPrefixCard (S n) ⌊top * n⌋₊ : ℝ) -
          semigroupPrefixCard (S n) ⌊bot * n⌋₊) +
          semigroupPrefixCard (S n) (h * ⌊bot * n⌋₊ + p * y n)) / n := by ring
    _ ≤ ((semigroupPrefixCard (S n) (h * ⌊top * n⌋₊ + p * y n) : ℝ) + ((h : ℝ) - 1)) / n :=
        div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Growth row.** With `L = h bot + p Y` and `U = h top + p Y`,
`h (P top - P bot) - (P t - P b) ≤ (U - t)₊ + (b - L)₊`. -/
theorem growthRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod l S y Y) {h : ℕ}
    (hh : 1 ≤ h) (p : ℕ) {bot top : ℝ} (hbot : 0 ≤ bot) (hbt : bot ≤ top) (b t : ℝ) :
    h * (P top - P bot) - (P t - P b) ≤
      max 0 (h * top + p * Y - t) + max 0 (b - (h * bot + p * Y)) := by
  have hg := growthLimit hP hy hh p hbot hbt
  have h₁ := profile_sub_le_max hP t (h * top + p * Y)
  have h₂ := profile_sub_le_max hP (h * bot + p * Y) b
  linarith

open Classical in
/-- The finite reflect count: the sums of `exists_growthSums` reflect into non-members, which
bounds the members of `(b', t']` by the room left in `[n - U', n - L')` and the parts of
`(b', t']` outside it. -/
private theorem reflect_count {S₀ : AddSubmonoid ℕ} {n y : ℕ} (hn : n ∉ S₀) (hy : y ∈ S₀)
    {h : ℕ} (hh : 1 ≤ h) (p A B : ℕ) (hAB : A ≤ B) (b' t' : ℤ) :
    ((h * ((Finset.Ioc A B).filter (· ∈ S₀)).card : ℕ) : ℤ) - (h - 1 : ℕ) +
      ((Finset.Ioc b' t').filter (MemInt S₀)).card ≤
        (h * B - h * A : ℕ) + ((n : ℤ) - (h * B + p * y : ℕ) - 1 - b').toNat +
          (t' - n + (h * A + p * y : ℕ) + 1).toNat := by
  obtain ⟨sums, hcard, hmem⟩ := exists_growthSums S₀ hy hh p A B
  set L : ℤ := ((h * A + p * y : ℕ) : ℤ)
  set U : ℤ := ((h * B + p * y : ℕ) : ℤ)
  set J : Finset ℤ := Finset.Ico ((n : ℤ) - U) ((n : ℤ) - L)
  have hUL : L ≤ U := by
    simp only [L, U]
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left h hAB) _
  have hJ : (J.card : ℤ) = (h * B - h * A : ℕ) := by
    rw [Int.card_Ico, Int.toNat_of_nonneg (by omega)]
    simp only [L, U]
    push_cast [Nat.mul_le_mul_left h hAB]
    ring
  have hμ : ¬ MemInt S₀ (n : ℤ) := by
    rintro ⟨m, hm, heq⟩
    exact hn (by rwa [show m = n by omega] at hm)
  have hpair := pairCount_int hμ J
  -- The reflected sums are reflected members inside `J`.
  have hrefl : sums.card ≤ (J.filter fun z => MemInt S₀ ((n : ℤ) - z)).card := by
    rw [← Finset.card_image_of_injective sums (f := fun z : ℕ => (n : ℤ) - z)
      fun z w hzw => by simp only at hzw; omega]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hσS, hσ₁, hσ₂⟩ := hmem σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, σ, hσS, by ring⟩
    · have : (σ : ℤ) ≤ U := by simp only [U]; exact_mod_cast hσ₂
      omega
    · have : L < (σ : ℤ) := by simp only [L]; exact_mod_cast hσ₁
      omega
  -- The members of `(b', t']` lie in `J` or outside it.
  have hsplit : ((Finset.Ioc b' t').filter (MemInt S₀)).card ≤ (J.filter (MemInt S₀)).card +
      ((Finset.Ioc b' ((n : ℤ) - U - 1)).card + (Finset.Ioc ((n : ℤ) - L - 1) t').card) := by
    refine (Finset.card_le_card fun z hz => ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hzI
    by_cases hzJ : z ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzJ, hzS⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_Ico] at hzJ
      by_cases hlow : z < (n : ℤ) - U
      · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hz₁, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, hz₂⟩)
  rw [Int.card_Ioc, Int.card_Ioc] at hsplit
  have hcard' : ((h * ((Finset.Ioc A B).filter (· ∈ S₀)).card : ℕ) : ℤ) ≤
      sums.card + (h - 1 : ℕ) := by exact_mod_cast hcard
  have hpair' : ((J.filter (MemInt S₀)).card : ℤ) +
      (J.filter fun z => MemInt S₀ ((n : ℤ) - z)).card ≤ J.card := by exact_mod_cast hpair
  have hrefl' : (sums.card : ℤ) ≤ (J.filter fun z => MemInt S₀ ((n : ℤ) - z)).card := by
    exact_mod_cast hrefl
  have hsplit' : (((Finset.Ioc b' t').filter (MemInt S₀)).card : ℤ) ≤
      (J.filter (MemInt S₀)).card + (((((n : ℤ) - U - 1 - b').toNat : ℕ) : ℤ) +
        (((t' - ((n : ℤ) - L - 1)).toNat : ℕ) : ℤ)) := by exact_mod_cast hsplit
  rw [show t' - ((n : ℤ) - L - 1) = t' - n + L + 1 by ring] at hsplit'
  rw [hJ] at hpair'
  linarith

/-- **Reflect row.** With `L = h bot + p Y` and `U = h top + p Y`,
`h (P top - P bot) + (P t - P b) ≤ (U - L) + (1 - U - b)₊ + (t - 1 + L)₊`. -/
theorem reflectRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) (homits : ∀ᶠ n in l, n ∉ S n) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod l S y Y) {h : ℕ} (hh : 1 ≤ h) (p : ℕ) {bot top b t : ℝ}
    (hbot : 0 ≤ bot) (hbt : bot ≤ top) (hb : 0 ≤ b) (hbt' : b ≤ t) :
    h * (P top - P bot) + (P t - P b) ≤ (h * top + p * Y - (h * bot + p * Y)) +
      max 0 (1 - (h * top + p * Y) - b) + max 0 (t - 1 + (h * bot + p * Y)) := by
  classical
  have hl := hP.le_atTop
  have hfl (z : ℝ) (hz : 0 ≤ z) := tendsto_floor_mul_div hl hz
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hinv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hl
  -- The bin of `(b, t]` as integers.
  let E : ℕ → ℝ := fun r => if r = 0 then t else b
  have hE₀ : E 0 = t := rfl
  have hE₁ : E 1 = b := rfl
  have hbin := tendsto_card_phaseBin hP (E := E) (r := 0) (by simpa [hE₁] using hb)
    (by simpa [hE₀, hE₁] using hbt')
  rw [hE₀, hE₁] at hbin
  -- The limits of the right side.
  have hB := hfl top (hbot.trans hbt)
  have hA := hfl bot hbot
  have hUn : Tendsto (fun n : ℕ => ((h * ⌊top * n⌋₊ + p * y n : ℕ) : ℝ) / n) l
      (𝓝 (h * top + p * Y)) := by
    refine ((hB.const_mul (h : ℝ)).add (hy.tendsto.const_mul (p : ℝ))).congr fun n => ?_
    push_cast
    ring
  have hLn : Tendsto (fun n : ℕ => ((h * ⌊bot * n⌋₊ + p * y n : ℕ) : ℝ) / n) l
      (𝓝 (h * bot + p * Y)) := by
    refine ((hA.const_mul (h : ℝ)).add (hy.tendsto.const_mul (p : ℝ))).congr fun n => ?_
    push_cast
    ring
  have hbfl : Tendsto (fun n : ℕ => ((⌊b * n⌋ : ℤ) : ℝ) / n) l (𝓝 b) :=
    tendsto_div_of_abs_sub_le (K := 1) hl (Eventually.of_forall fun n => by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (b * n), Int.lt_floor_add_one (b * n)])
  have htfl : Tendsto (fun n : ℕ => ((⌊t * n⌋ : ℤ) : ℝ) / n) l (𝓝 t) :=
    tendsto_div_of_abs_sub_le (K := 1) hl (Eventually.of_forall fun n => by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (t * n), Int.lt_floor_add_one (t * n)])
  have hlowk : Tendsto (fun n : ℕ => (((n : ℤ) - (h * ⌊top * n⌋₊ + p * y n : ℕ) - 1 -
      ⌊b * n⌋ : ℤ) : ℝ) / n) l (𝓝 (1 - (h * top + p * Y) - b)) := by
    have := ((hone.sub hUn).sub hinv).sub hbfl
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have hhighk : Tendsto (fun n : ℕ => ((⌊t * n⌋ - n + (h * ⌊bot * n⌋₊ + p * y n : ℕ) + 1 :
      ℤ) : ℝ) / n) l (𝓝 (t - 1 + (h * bot + p * Y))) := by
    have := ((htfl.sub hone).add hLn).add hinv
    rw [add_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have hlow := tendsto_toNat_div hlowk
  have hhigh := tendsto_toNat_div hhighk
  have hX := ((hP.tendsto top).sub (hP.tendsto bot)).const_mul (h : ℝ)
  have hc := (tendsto_const_div_atTop_nhds_zero_nat ((h : ℝ) - 1)).mono_left hl
  have hlhs := (hX.sub hc).add hbin
  have hrhs := (((hB.sub hA).const_mul (h : ℝ)).add hlow).add hhigh
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs ?_
  · simp only [max_comm _ (0 : ℝ)] at hlim
    nlinarith
  filter_upwards [hy.mem, homits] with n hyn hnS
  have hAB : ⌊bot * n⌋₊ ≤ ⌊top * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hbt n.cast_nonneg)
  have hcount := reflect_count hnS hyn hh p ⌊bot * n⌋₊ ⌊top * n⌋₊ hAB ⌊b * n⌋ ⌊t * n⌋
  have hcountR : (h : ℝ) * ((Finset.Ioc ⌊bot * n⌋₊ ⌊top * n⌋₊).filter (· ∈ S n)).card -
      ((h : ℝ) - 1) + ((phaseBin E n 0).filter (MemInt (S n))).card ≤
        (h : ℝ) * (⌊top * n⌋₊ - ⌊bot * n⌋₊ : ℝ) +
          (((n : ℤ) - (h * ⌊top * n⌋₊ + p * y n : ℕ) - 1 - ⌊b * n⌋).toNat : ℝ) +
          ((⌊t * n⌋ - n + (h * ⌊bot * n⌋₊ + p * y n : ℕ) + 1).toNat : ℝ) := by
    have h1 : (phaseBin E n 0) = Finset.Ioc ⌊b * n⌋ ⌊t * n⌋ := by
      simp only [phaseBin, hE₀, hE₁, zero_add]
    rw [h1]
    have := (Int.cast_le (R := ℝ)).mpr hcount
    push_cast [Nat.cast_sub hh, Nat.mul_le_mul_left h hAB] at this ⊢
    linarith
  have e1 := semigroupPrefixCard_eq_add (S n) hAB
  have e1R : (semigroupPrefixCard (S n) ⌊top * n⌋₊ : ℝ) =
      semigroupPrefixCard (S n) ⌊bot * n⌋₊ +
        (((Finset.Ioc ⌊bot * n⌋₊ ⌊top * n⌋₊).filter (· ∈ S n)).card : ℝ) := by
    exact_mod_cast e1
  unfold prefixDensity
  rw [← sub_nonneg]
  have hdiv : 0 ≤ ((h : ℝ) * (⌊top * n⌋₊ - ⌊bot * n⌋₊ : ℝ) +
      (((n : ℤ) - (h * ⌊top * n⌋₊ + p * y n : ℕ) - 1 - ⌊b * n⌋).toNat : ℝ) +
      ((⌊t * n⌋ - n + (h * ⌊bot * n⌋₊ + p * y n : ℕ) + 1).toNat : ℝ) -
      ((h : ℝ) * ((semigroupPrefixCard (S n) ⌊top * n⌋₊ : ℝ) -
        semigroupPrefixCard (S n) ⌊bot * n⌋₊) - ((h : ℝ) - 1) +
        ((phaseBin E n 0).filter (MemInt (S n))).card)) / n := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    rw [e1R]
    linarith
  convert hdiv using 1
  ring

/-! ## Rank rows -/

open Classical in
/-- The finite rank count: projected windows whose sum misses the target modulo the period
hold at most `ρ` periods in total, when `(e + h - 2) ≤ ρ e` for every index `e` that does not
divide `D`, a divisor of the target. -/
private theorem rank_count {S₀ : AddSubmonoid ℕ} {n y D h : ℕ} (hy : 0 < y) (hD : D ∣ n)
    (hh : 1 ≤ h) (T : Fin h → ℕ)
    (hmiss : (n : ZMod y) ∉ sumFinset (fun i => rowResidues S₀ y (T i))) {ρ : ℝ}
    (hrate : ∀ e : ℕ, 0 < e → ¬ e ∣ D → ((e + h - 2 : ℕ) : ℝ) ≤ ρ * e) :
    (∑ i, ((rowResidues S₀ y (T i)).card : ℝ)) ≤ ρ * y := by
  have : NeZero y := ⟨hy.ne'⟩
  obtain ⟨e, hey, he, hiff, -, -, hsum, hcard⟩ := kneserZModQuotient y h
    (fun i => rowResidues S₀ y (T i)) hh fun i => ⟨0, zero_mem_rowResidues _ _ _⟩
  have hsum' := hsum _ hmiss
  -- The index does not divide the targets' divisor.
  have heD : ¬ e ∣ D := by
    intro heD
    have : NeZero e := ⟨he.ne'⟩
    apply hmiss
    rw [hiff, ZMod.cast_natCast hey, (ZMod.natCast_eq_zero_iff n e).mpr (heD.trans hD)]
    refine (OpenMathAgents.mem_sumFinset_iff _ 0).mpr ⟨fun _ => 0, fun i => ?_, by simp⟩
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hrate' := hrate e he heD
  have hlabels : ∑ i, ((rowResidues S₀ y (T i)).image
      (ZMod.cast : ZMod y → ZMod e)).card ≤ e + h - 2 := by omega
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hmul : (∑ i, ((rowResidues S₀ y (T i)).card : ℝ)) * e ≤ ((e + h - 2 : ℕ) : ℝ) * y := by
    rw [Finset.sum_mul]
    calc ∑ i, ((rowResidues S₀ y (T i)).card : ℝ) * e ≤
          ∑ i, (((rowResidues S₀ y (T i)).image (ZMod.cast : ZMod y → ZMod e)).card : ℝ) * y :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast hcard i
      _ = (∑ i, (((rowResidues S₀ y (T i)).image
            (ZMod.cast : ZMod y → ZMod e)).card : ℝ)) * y := by rw [Finset.sum_mul]
      _ ≤ ((e + h - 2 : ℕ) : ℝ) * y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlabels) hy'.le
  have h2 : ((e + h - 2 : ℕ) : ℝ) * y ≤ ρ * e * y := mul_le_mul_of_nonneg_right hrate' hy'.le
  nlinarith

/-- **Rank row.** For an actual period of scale `Y` on targets that a fixed `D` divides, a word
of `h ≥ 1` nonnegative cutoffs has total window mass at most `ρ Y + (∑ t - 1 - Y)₊`, whenever
`e + h - 2 ≤ ρ e` for every `e ≥ 1` not dividing `D`. -/
theorem rankRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) (homits : ∀ᶠ n in l, n ∉ S n) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod l S y Y) {D : ℕ} (hD : ∀ᶠ n in l, D ∣ n) {h : ℕ} (hh : 1 ≤ h)
    (t : Fin h → ℝ) (ht : ∀ i, 0 ≤ t i) {ρ : ℝ}
    (hrate : ∀ e : ℕ, 0 < e → ¬ e ∣ D → ((e + h - 2 : ℕ) : ℝ) ≤ ρ * e) :
    ∑ i, windowMass P Y (t i) ≤ ρ * Y + max 0 (∑ i, t i - 1 - Y) := by
  have hl := hP.le_atTop
  have hY := hy.pos
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  -- Within the budget `∑ t ≤ 1 + Y`.
  have hwithin (t : Fin h → ℝ) (ht : ∀ i, 0 ≤ t i) (hbudget : ∑ i, t i ≤ 1 + Y) :
      ∑ i, windowMass P Y (t i) ≤ ρ * Y := by
    obtain ⟨T, -, -, hbudget', -, hlim⟩ := inwardTrim l S P y Y (fun n => n) 1 h t hP hy hone
      (by linarith) ht hbudget
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => hlim i)
      ((hy.tendsto.const_mul ρ).congr fun n => (mul_div_assoc _ _ _).symm) ?_
    filter_upwards [hy.mem, homits, hD, hbudget', hy.tendsto.eventually (lt_mem_nhds hY)]
      with n hyS hnS hDn hb hyn
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have hmiss := wordOmission (S n) n (y n) h (fun i => T i n) hnS hyS hy0 hb
    have := rank_count hy0 hDn hh (fun i => T i n) hmiss hrate
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
  by_cases hbudget : ∑ i, t i ≤ 1 + Y
  · exact (hwithin t ht hbudget).trans (le_add_of_nonneg_right (le_max_left _ _))
  -- Trim proportionally to the budget; each window loses at most its cutoff's decrease.
  replace hbudget := lt_of_not_ge hbudget
  have hσ : 0 < ∑ i, t i := by linarith
  set c := (1 + Y) / ∑ i, t i with hc
  have hc₀ : 0 ≤ c := by positivity
  have hc₁ : c ≤ 1 := by rw [hc, div_le_one hσ]; linarith
  have hbounds := windowMassBounds l S P y Y hP hy
  have htrim := hwithin (fun i => c * t i) (fun i => mul_nonneg hc₀ (ht i)) (by
    rw [← Finset.mul_sum, hc, div_mul_cancel₀ _ hσ.ne'])
  have hstep (i : Fin h) : windowMass P Y (t i) ≤ windowMass P Y (c * t i) + (t i - c * t i) :=
    by linarith [hbounds.2.1 (c * t i) (t i) (by nlinarith [ht i])]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc,
    div_mul_cancel₀ _ hσ.ne'] at hsum
  have := le_max_right 0 (∑ i, t i - 1 - Y)
  linarith

end Erdos361
