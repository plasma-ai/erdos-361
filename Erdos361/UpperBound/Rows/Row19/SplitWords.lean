module

public import Erdos361.Certificates.T4Generator.SplitsSound
public import Erdos361.UpperBound.Rows.Row19.Generator

import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The word splits

A pair split of a cell tree takes `h` copies of the window of length `Y = g a` at `v - i a` and
`k` copies of the one at `v - j a`. Either the word row holds, or the word keeps a surplus over
`Y` after the inward trim `τ` of the first cutoff. Then `surplusWord` fixes an order
`8 ≤ e` and nested label supports `D ⊆ A ∋ 0` of the two cutoffs, and the word row's right side
puts `e` below 65. The closure count `J` with `J (v - j a) ≤ v - i a - τ` gives `J D ⊆ A`, and
for even multiplicities the fixed points of the half-word reflection add to Kneser's bound. The
checked rank table then has a pair `(α, β)` that dominates `(|A|/e, |D|/e)`. Counting the
members of each window label by label caps window `q` by `α` of its width from `i` on and by
`β` of it from `j` on, with the trimmed part of window `i` counted in full. These are the caps
of the option of `(α, β)`. The three-input split is the same argument with three cutoffs. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator
open OpenMathAgents (sumFinset)
open Shared

/-! ### Slots -/

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- The sumset of `k` copies of one finset is its `k`-fold sumset. -/
private theorem sumFinset_const {G : Type} [AddCommMonoid G] [DecidableEq G] (k : ℕ)
    (A : Finset G) : sumFinset (fun _ : Fin k => A) = k • A := by
  rw [sumFinset_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- The sumset of two families of slots side by side is the sum of their sumsets. -/
private theorem sumFinset_append {G : Type} [AddCommMonoid G] [DecidableEq G] {m k : ℕ}
    (A : Fin m → Finset G) (B : Fin k → Finset G) :
    sumFinset (Fin.append A B) = sumFinset A + sumFinset B := by
  rw [sumFinset_eq_sum, sumFinset_eq_sum, sumFinset_eq_sum, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The slots of three consecutive families. -/
private theorem fin_cases₃ {h₀ h₁ h₂ : ℕ} {motive : Fin (h₀ + h₁ + h₂) → Prop}
    (c₀ : ∀ s, motive (Fin.castAdd h₂ (Fin.castAdd h₁ s)))
    (c₁ : ∀ s, motive (Fin.castAdd h₂ (Fin.natAdd h₀ s)))
    (c₂ : ∀ s, motive (Fin.natAdd (h₀ + h₁) s)) (s : Fin (h₀ + h₁ + h₂)) : motive s :=
  Fin.addCases (motive := motive)
    (fun s => Fin.addCases (motive := fun s => motive (Fin.castAdd h₂ s)) c₀ c₁ s) c₂ s

/-- **Half-word rank.** If the doubled sum of nonempty slots is aperiodic and misses an even
target, Kneser's theorem for the slots and the fixed points of the reflection give
`2 Σ |C s| + f ≤ e + 2 (m - 1)`, with `f = 1` at odd `e` and `f = 2` at even `e`. -/
theorem two_mul_sum_card_le {e : ℕ} [NeZero e] {n m : ℕ} (hn : Even n) (hm : 1 ≤ m)
    (C : Fin m → Finset (ZMod e)) (hC : ∀ s, (C s).Nonempty)
    (hap : Aperiodic (sumFinset C + sumFinset C))
    (hmiss : (n : ZMod e) ∉ sumFinset C + sumFinset C) :
    2 * ∑ s, (C s).card + (if e % 2 = 1 then 1 else 2) ≤ e + 2 * (m - 1) := by
  have hK := sum_card_le_of_aperiodic hm C hC (Aperiodic.of_add hap)
  have hpar := halfWordZMod e n (sumFinset C) hmiss
  split_ifs with he
  · have := hpar.1 (Nat.odd_iff.mpr he)
    omega
  · have := hpar.2 (Nat.even_iff.mpr (by omega)) hn
    omega

/-- **Pair rank.** Supports with an aperiodic word sum `h A + k D` that misses an even target
and Kneser's bound `h |A| + k |D| + 2 ≤ e + h + k` have ranks within `rankCredit`. -/
theorem pairRank_le {e : ℕ} [NeZero e] {n h k : ℕ} (hn : Even n) (hh : 1 ≤ h) (hk : 1 ≤ k)
    {A D : Finset (ZMod e)} (hA : A.Nonempty) (hD : D.Nonempty)
    (hap : Aperiodic (h • A + k • D)) (hmiss : (n : ZMod e) ∉ h • A + k • D)
    (hcard : h * A.card + k * D.card + 2 ≤ e + (h + k)) :
    h * (A.card - 1) + k * (D.card - 1) ≤ rankCredit h k e := by
  have hA1 : 1 ≤ A.card := hA.card_pos
  have hD1 : 1 ≤ D.card := hD.card_pos
  have hsA : h * (A.card - 1) + h = h * A.card := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hA1]
  have hsD : k * (D.card - 1) + k = k * D.card := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hD1]
  unfold rankCredit
  simp only [Bool.and_eq_true, beq_iff_eq]
  by_cases hev : h % 2 = 0 ∧ k % 2 = 0
  · obtain ⟨h', rfl⟩ : ∃ h', h = h' + h' := ⟨h / 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + k' := ⟨k / 2, by omega⟩
    let C : Fin (h' + k') → Finset (ZMod e) := Fin.append (fun _ => A) (fun _ => D)
    have hsum : sumFinset C + sumFinset C = (h' + h') • A + (k' + k') • D := by
      rw [sumFinset_append, sumFinset_const, sumFinset_const, add_nsmul, add_nsmul]
      abel
    have hcardC : ∑ s, (C s).card = h' * A.card + k' * D.card := by
      simp [C, Fin.sum_univ_add]
    have hC : ∀ s, (C s).Nonempty := fun s => Fin.addCases (motive := fun s => (C s).Nonempty)
      (fun _ => by simpa [C] using hA) (fun _ => by simpa [C] using hD) s
    have hhalf := two_mul_sum_card_le hn (by omega) C hC (hsum ▸ hap) (hsum ▸ hmiss)
    rw [hcardC] at hhalf
    have hmA : (h' + h') * A.card = h' * A.card + h' * A.card := Nat.add_mul _ _ _
    have hmD : (k' + k') * D.card = k' * D.card + k' * D.card := Nat.add_mul _ _ _
    split_ifs at hhalf ⊢ <;> omega
  · split_ifs
    omega

/-- **Three-input rank.** Supports with an aperiodic word sum `h₀ A + h₁ D₁ + h₂ D₂` that misses
an even target and Kneser's bound have ranks within `tripleCredit`. -/
theorem tripleRank_le {e : ℕ} [NeZero e] {n : ℕ} (hn : Even n) {t : TripleTable}
    (hh₀ : 1 ≤ t.h₀) (hh₁ : 1 ≤ t.h₁) (hh₂ : 1 ≤ t.h₂) {A D₁ D₂ : Finset (ZMod e)}
    (hA : A.Nonempty) (hD₁ : D₁.Nonempty) (hD₂ : D₂.Nonempty)
    (hap : Aperiodic (t.h₀ • A + t.h₁ • D₁ + t.h₂ • D₂))
    (hmiss : (n : ZMod e) ∉ t.h₀ • A + t.h₁ • D₁ + t.h₂ • D₂)
    (hcard : t.h₀ * A.card + t.h₁ * D₁.card + t.h₂ * D₂.card + 2 ≤ e + (t.h₀ + t.h₁ + t.h₂)) :
    t.h₀ * (A.card - 1) + t.h₁ * (D₁.card - 1) + t.h₂ * (D₂.card - 1) ≤ tripleCredit t e := by
  unfold tripleCredit
  simp only [Bool.and_eq_true, beq_iff_eq]
  generalize t.h₀ = h₀ at *
  generalize t.h₁ = h₁ at *
  generalize t.h₂ = h₂ at *
  have hA1 : 1 ≤ A.card := hA.card_pos
  have hD₁1 : 1 ≤ D₁.card := hD₁.card_pos
  have hD₂1 : 1 ≤ D₂.card := hD₂.card_pos
  have hs₀ : h₀ * (A.card - 1) + h₀ = h₀ * A.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hA1]
  have hs₁ : h₁ * (D₁.card - 1) + h₁ = h₁ * D₁.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hD₁1]
  have hs₂ : h₂ * (D₂.card - 1) + h₂ = h₂ * D₂.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hD₂1]
  by_cases hev : (h₀ % 2 = 0 ∧ h₁ % 2 = 0) ∧ h₂ % 2 = 0
  · obtain ⟨h₀', rfl⟩ : ∃ h', h₀ = h' + h' := ⟨h₀ / 2, by omega⟩
    obtain ⟨h₁', rfl⟩ : ∃ h', h₁ = h' + h' := ⟨h₁ / 2, by omega⟩
    obtain ⟨h₂', rfl⟩ : ∃ h', h₂ = h' + h' := ⟨h₂ / 2, by omega⟩
    let C : Fin (h₀' + h₁' + h₂') → Finset (ZMod e) :=
      Fin.append (Fin.append (fun _ => A) (fun _ => D₁)) (fun _ => D₂)
    have hsum : sumFinset C + sumFinset C =
        (h₀' + h₀') • A + (h₁' + h₁') • D₁ + (h₂' + h₂') • D₂ := by
      rw [sumFinset_append, sumFinset_append, sumFinset_const, sumFinset_const, sumFinset_const,
        add_nsmul, add_nsmul, add_nsmul]
      abel
    have hcardC : ∑ s, (C s).card = h₀' * A.card + h₁' * D₁.card + h₂' * D₂.card := by
      simp [C, Fin.sum_univ_add]
    have hC : ∀ s, (C s).Nonempty := fin_cases₃ (fun _ => by simpa [C] using hA)
      (fun _ => by simpa [C] using hD₁) (fun _ => by simpa [C] using hD₂)
    have hhalf := two_mul_sum_card_le hn (by omega) C hC (hsum ▸ hap) (hsum ▸ hmiss)
    rw [hcardC] at hhalf
    have hm₀ : (h₀' + h₀') * A.card = h₀' * A.card + h₀' * A.card := Nat.add_mul _ _ _
    have hm₁ : (h₁' + h₁') * D₁.card = h₁' * D₁.card + h₁' * D₁.card := Nat.add_mul _ _ _
    have hm₂ : (h₂' + h₂') * D₂.card = h₂' * D₂.card + h₂' * D₂.card := Nat.add_mul _ _ _
    split_ifs at hhalf ⊢ <;> omega
  · split_ifs
    omega

/-! ### Labels -/

/-- A member of the row residues through `T` is the residue of a member through `T`. -/
private theorem exists_of_mem_rowResidues {S : AddSubmonoid ℕ} {y T : ℕ} {r : ZMod y}
    (hr : r ∈ rowResidues S y T) : ∃ z ∈ S, z ≤ T ∧ (z : ZMod y) = r := by
  classical
  unfold rowResidues at hr
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
  exact ⟨z, hzS, Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT), rfl⟩

/-- The members through `T` have their labels modulo `e ∣ y` in the image of the row residues
through `T`. -/
theorem natCast_mem_of_image {S : AddSubmonoid ℕ} {y e T : ℕ} (hey : e ∣ y)
    {X : Finset (ZMod e)} (hX : (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e) = X)
    {z : ℕ} (hz : z ∈ S) (hzT : z ≤ T) : (z : ZMod e) ∈ X := by
  classical
  rw [← hX, ← ZMod.cast_natCast hey z]
  exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)

/-- Sums of `m` labels through `T` are labels of members through `m T`. -/
private theorem exists_of_mem_nsmul_image {S : AddSubmonoid ℕ} {y e : ℕ} (hey : e ∣ y) {T : ℕ} :
    ∀ (m : ℕ) {x : ZMod e}, x ∈ m • (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e) →
      ∃ z ∈ S, z ≤ m * T ∧ (z : ZMod e) = x
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact ⟨0, S.zero_mem, by simp, by simp [hx]⟩
  | m + 1, x, hx => by
    classical
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    obtain ⟨z₁, hz₁S, hz₁, rfl⟩ := exists_of_mem_nsmul_image hey m hx₁
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx₂
    obtain ⟨z₂, hz₂S, hz₂, rfl⟩ := exists_of_mem_rowResidues hr
    refine ⟨z₁ + z₂, S.add_mem hz₁S hz₂S, by rw [Nat.add_mul, one_mul]; omega, ?_⟩
    rw [ZMod.cast_natCast hey]
    push_cast
    rfl

/-- **Closure.** If `J T₂ ≤ T₁`, then `J` labels through `T₂` sum to a label through `T₁`. -/
theorem nsmul_image_subset {S : AddSubmonoid ℕ} {y e : ℕ} (hey : e ∣ y) {T₁ T₂ J : ℕ}
    (hJ : J * T₂ ≤ T₁) :
    J • (rowResidues S y T₂).image (ZMod.cast : ZMod y → ZMod e) ⊆
      (rowResidues S y T₁).image (ZMod.cast : ZMod y → ZMod e) := by
  classical
  intro x hx
  obtain ⟨z, hzS, hz, rfl⟩ := exists_of_mem_nsmul_image hey J hx
  rw [← ZMod.cast_natCast hey z]
  exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hzS (hz.trans hJ))

open Classical in
/-- **Labels of an interval, finite form.** If the members of `S` through `T` have labels in
`A` modulo `e`, then `e` times the number of members of `(L, R]` is at most one label period
per label of `A` on `(L, min R T]`, plus `e (R - T)₊`. -/
theorem mul_card_Ioc_le_of_labels {S : AddSubmonoid ℕ} {e L R T : ℕ} (he : 0 < e)
    {A : Finset (ZMod e)} (hlabel : ∀ z ∈ S, z ≤ T → (z : ZMod e) ∈ A) :
    (e : ℝ) * ((Finset.Ioc L R).filter (· ∈ S)).card ≤
      A.card * (max 0 (min (R : ℝ) T - L) + e) + e * max 0 ((R : ℝ) - T) := by
  classical
  have hsub (m m' : ℕ) : ((m - m' : ℕ) : ℝ) ≤ max 0 ((m : ℝ) - m') := by
    rcases le_total m' m with h | h
    · rw [Nat.cast_sub h]
      exact le_max_right _ _
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact le_max_left _ _
  set X := (Finset.Ioc L R).filter (· ∈ S)
  have hX : X.card = (X.filter (· ≤ T)).card + (X.filter fun z => ¬ z ≤ T).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- The members through `T`, label by label.
  have h₁ : (e : ℝ) * (X.filter (· ≤ T)).card ≤ A.card * (max 0 (min (R : ℝ) T - L) + e) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod e)) (t := A) fun z hz => by
      obtain ⟨hzX, hzT⟩ := Finset.mem_filter.mp hz
      exact hlabel z (Finset.mem_filter.mp hzX).2 hzT]
    push_cast
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun r _ => ?_
    have h := card_mul_le_of_same_label he ((X.filter (· ≤ T)).filter fun z : ℕ => (z : ZMod e) = r)
      r (lo := L + 1) (hi := min R T) fun z hz => by
      obtain ⟨hzX, hzr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzX, hzT⟩ := Finset.mem_filter.mp hzX
      obtain ⟨hzI, -⟩ := Finset.mem_filter.mp hzX
      obtain ⟨hzL, hzR⟩ := Finset.mem_Ioc.mp hzI
      exact ⟨hzL, le_min hzR hzT, hzr⟩
    have h' : (((e * ((X.filter (· ≤ T)).filter fun z : ℕ => (z : ZMod e) = r).card : ℕ)) : ℝ) ≤ ((min R T - (L + 1) : ℕ) : ℝ) + e := by exact_mod_cast h
    push_cast at h'
    have h'' := hsub (min R T) (L + 1)
    rw [Nat.cast_min] at h''
    push_cast at h''
    have : max 0 ((min (R : ℝ) T) - (L + 1)) ≤ max 0 ((min (R : ℝ) T) - L) :=
      max_le_max le_rfl (by linarith)
    linarith
  -- The members past `T`.
  have h₂ : ((X.filter fun z => ¬ z ≤ T).card : ℝ) ≤ max 0 ((R : ℝ) - T) := by
    refine le_trans ?_ (hsub R T)
    have hc : (X.filter fun z => ¬ z ≤ T) ⊆ Finset.Ioc T R := fun z hz => by
      obtain ⟨hzX, hzT⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzI, -⟩ := Finset.mem_filter.mp hzX
      exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Ioc.mp hzI).2⟩
    exact_mod_cast (Finset.card_le_card hc).trans (Nat.card_Ioc T R).le
  rw [hX]
  push_cast
  have he' : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left h₂ he']

/-- **Labels of an interval.** If eventually the members of `S n` through `T n` have labels in
`A` modulo `e`, with `T n / n → t`, then `e (P R - P L) ≤ |A| (min R t - L)₊ + e (R - t)₊`. -/
theorem mul_profile_sub_le_of_labels {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) {e : ℕ} (he : 0 < e) {A : Finset (ZMod e)} {T : ℕ → ℕ}
    {t : ℝ} (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hlabel : ∀ᶠ n in l, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ A) {L R : ℝ} (hL : 0 ≤ L)
    (hLR : L ≤ R) :
    e * (P R - P L) ≤ A.card * max 0 (min R t - L) + e * max 0 (R - t) := by
  have hfloor (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n : ℕ => (⌊x * n⌋₊ : ℝ) / n) l (𝓝 x) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hx))
  have hR0 : 0 ≤ R := hL.trans hLR
  have hcR := profileAlongCutoffs l S P hP _ R (hfloor R hR0)
  have hcL := profileAlongCutoffs l S P hP _ L (hfloor L hL)
  have hsmall : Tendsto (fun n : ℕ => (e : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hrhs : Tendsto (fun n : ℕ => (A.card : ℝ) * (max 0 (min ((⌊R * n⌋₊ : ℝ) / n)
      ((T n : ℝ) / n) - (⌊L * n⌋₊ : ℝ) / n) + (e : ℝ) / n) +
        e * max 0 ((⌊R * n⌋₊ : ℝ) / n - (T n : ℝ) / n)) l
      (𝓝 (A.card * (max 0 (min R t - L) + 0) + e * max 0 (R - t))) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds.max (((hfloor R hR0).min hT).sub
      (hfloor L hL))).add hsmall)).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.max ((hfloor R hR0).sub hT)))
  rw [add_zero] at hrhs
  refine le_of_tendsto_of_tendsto ((hcR.sub hcL).const_mul (e : ℝ)) hrhs ?_
  filter_upwards [hlabel, hP.le_atTop (eventually_gt_atTop 0)] with n hln hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ⌊L * n⌋₊ ≤ ⌊R * n⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hLR hn'.le)
  have hfin := mul_card_Ioc_le_of_labels (L := ⌊L * n⌋₊) (R := ⌊R * n⌋₊) he hln
  have hmax (x : ℝ) : max 0 x / n = max 0 (x / n) := by
    rw [← max_div_div_right hn'.le, zero_div]
  rw [semigroupPrefixCard_eq_add (S n) hle, Nat.cast_add, add_div, add_sub_cancel_left,
    ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hfin hn'.le).trans_eq ?_
  rw [add_div, mul_div_assoc, add_div, hmax, sub_div, ← min_div_div_right hn'.le, mul_div_assoc,
    hmax, sub_div]

/-! ### Windows -/

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A generator window is the profile increase between its ends raised to the minimum scale. -/
theorem generatorWindows_eq (hP : StandingProfile l S P a) (ha : 0 < a) (v : ℝ) (q : ℕ) :
    generatorWindows P a v q = P (max (v - q * a) a) - P (max (v - q * a - a) a) := by
  have hz := profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  have hza : P a = 0 := hz a le_rfl
  rw [generatorWindows, windowMass]
  rcases le_total (v - q * a) a with hR | hR
  · rw [max_eq_right hR, max_eq_right (by linarith), hz _ hR, hz _ (by linarith), hza]
  · rw [max_eq_left hR]
    rcases le_total (v - q * a - a) a with h' | h'
    · rw [max_eq_right h', hz _ h', hza]
    · rw [max_eq_left h']

/-- A generator window holds at most its width above the minimum scale. -/
theorem generatorWindows_le_width (hP : StandingProfile l S P a) (ha : 0 < a) (v : ℝ) (q : ℕ) :
    generatorWindows P a v q ≤ max (v - q * a) a - max (v - q * a - a) a := by
  rw [generatorWindows_eq hP ha]
  exact profile_sub_le hP.toIsProfile (max_le_max (by linarith) le_rfl)

/-- The width of a window above the minimum scale is at most the cell's width `splitWidth`. -/
theorem width_le_splitWidth {cutoff lo hi : NQ} (ha : 0 ≤ a) (hla : (lo.val : ℝ) ≤ a)
    (hah : a ≤ hi.val) (q : ℕ) :
    max ((cutoff.val : ℝ) - q * a) a - max ((cutoff.val : ℝ) - q * a - a) a ≤
      (splitWidth cutoff lo hi q).val := by
  rw [splitWidth_val]
  have hq : ((q : ℝ) + 1) * lo.val ≤ (q + 1) * a := mul_le_mul_of_nonneg_left hla (by positivity)
  have h1 := le_max_left ((cutoff.val : ℝ) - q * a - a) a
  have h2 := le_max_right ((cutoff.val : ℝ) - q * a - a) a
  refine le_min ?_ ?_
  · have : max ((cutoff.val : ℝ) - q * a) a ≤ max ((cutoff.val : ℝ) - q * a - a) a + a :=
      max_le (by linarith) (by linarith)
    linarith
  · rcases le_total ((cutoff.val : ℝ) - q * a) a with hR | hR
    · rw [max_eq_right hR, max_eq_right (by linarith), sub_self]
      exact le_max_right _ _
    · rw [max_eq_left hR]
      exact le_trans (by linarith) (le_max_left _ _)

/-- **Window by labels.** If the members through `T n` have labels in `X` modulo `e`, with
`T n / n → t`, then a generator window of width at most `w` above the minimum scale, which
reaches at most `δ ≤ w` past `t` and has its part below `t` at most `w - δ` long, holds at most
`|X|/e` of `w - δ` plus `δ`. -/
theorem generatorWindows_le_of_labels (hP : StandingProfile l S P a) (ha : 0 < a) {e : ℕ}
    (he : 0 < e) {X : Finset (ZMod e)} {T : ℕ → ℕ} {t : ℝ}
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hlabel : ∀ᶠ n in l, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ X) {v w δ : ℝ} {q : ℕ}
    (hw : max (v - q * a) a - max (v - q * a - a) a ≤ w) (hδ : 0 ≤ δ) (hδw : δ ≤ w)
    (hmin : min (v - q * a) t ≤ v - q * a - δ) (hover : v - q * a - t ≤ δ) :
    generatorWindows P a v q ≤ X.card / e * (w - δ) + δ := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hc : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hrhs : 0 ≤ (X.card : ℝ) / e * (w - δ) + δ := by
    have : 0 ≤ w - δ := by linarith
    positivity
  rw [generatorWindows_eq hP ha]
  rcases le_total (v - q * a) a with hR | hR
  · rw [max_eq_right hR, max_eq_right (by linarith), sub_self]
    exact hrhs
  rw [max_eq_left hR] at hw ⊢
  have hL : 0 ≤ max (v - q * a - a) a := ha.le.trans (le_max_right _ _)
  have hLR : max (v - q * a - a) a ≤ v - q * a := max_le (by linarith) hR
  have h := mul_profile_sub_le_of_labels hP.toIsProfile he hT hlabel hL hLR
  have h1 : max 0 (min (v - q * a) t - max (v - q * a - a) a) ≤ w - δ :=
    max_le (by linarith) (by linarith)
  have h2 : max 0 (v - q * a - t) ≤ δ := max_le hδ hover
  have h3 : (e : ℝ) * (P (v - q * a) - P (max (v - q * a - a) a)) ≤ X.card * (w - δ) + e * δ := by
    linarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 he'.le]
  rw [div_mul_eq_mul_div, div_add' _ _ _ he'.ne', le_div_iff₀ he']
  linarith

/-- Windows past the cell's last window are empty. -/
theorem generatorWindows_eq_zero (hP : StandingProfile l S P a) {cutoff lo : NQ} {size : ℕ}
    (hla : (lo.val : ℝ) ≤ a) (hreach : (cutoff.val : ℝ) ≤ (size + 1) * lo.val) {q : ℕ}
    (hq : size ≤ q) : generatorWindows P a cutoff.val q = 0 := by
  have hz := profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  have hlo0 : (0 : ℝ) ≤ lo.val := by exact_mod_cast NQ.val_nonneg _
  have hq' : (size : ℝ) + 1 ≤ q + 1 := by
    have : (size : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h1 : ((size : ℝ) + 1) * lo.val ≤ (q + 1) * a :=
    mul_le_mul hq' hla hlo0 (by positivity)
  rw [generatorWindows, windowMass, hz _ (by linarith), hz _ (by linarith), sub_self]

/-- The windows of length `g a` are sums of `g` generator windows. -/
theorem sum_Ico_generatorWindows (P : ℝ → ℝ) (a v : ℝ) (i g : ℕ) :
    ∑ q ∈ Finset.Ico i (i + g), generatorWindows P a v q = windowMass P (g * a) (v - i * a) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift (k : ℕ) : generatorWindows P a v (i + k) = windowMass P a (v - i * a - k * a) := by
    rw [generatorWindows]
    congr 1
    push_cast
    ring
  simp only [hshift]
  rw [sum_windowMass_range, windowMass]

/-- A run of windows is the sum over the cell's windows of its indicator, when the windows past
the cell's last one are empty. -/
private theorem sum_Ico_eq_sum_range {z : ℕ → ℝ} {size : ℕ} (hz : ∀ q, size ≤ q → z q = 0)
    (i g : ℕ) : ∑ q ∈ Finset.Ico i (i + g), z q =
      ∑ q ∈ Finset.range size, if q ∈ Finset.Ico i (i + g) then z q else 0 := by
  rw [Finset.sum_ite_mem]
  refine (Finset.sum_subset Finset.inter_subset_right fun q hq hq' => hz q ?_).symm
  by_contra hlt
  exact hq' (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)

/-- The pair word sums `h` copies of the windows from `i` and `k` of those from `j`, when the
windows past the cell's last one are empty. -/
theorem sum_makeWord {z : ℕ → ℝ} {size : ℕ} (hz : ∀ q, size ≤ q → z q = 0) (i j g h k : ℕ)
    (rhs : NQ) :
    ∑ q ∈ Finset.range size, (wordRow (makeWord size i j g h k) rhs).coeff q * z q =
      h * ∑ q ∈ Finset.Ico i (i + g), z q + k * ∑ q ∈ Finset.Ico j (j + g), z q := by
  classical
  rw [sum_Ico_eq_sum_range hz, sum_Ico_eq_sum_range hz, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.mp hq
  simp only [Row.coeff, wordRow, makeWord, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hq', Option.map_some, Option.getD_some, List.getElem?_nil,
    Option.getD_none, Nat.cast_zero, sub_zero, Finset.mem_Ico, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq]
  split_ifs <;> push_cast <;> ring

/-- The three-input word sums `h₀`, `h₁` and `h₂` copies of the windows from `i₀`, `i₁` and
`i₂`, when the windows past the cell's last one are empty. -/
theorem sum_makeTripleWord {z : ℕ → ℝ} {size : ℕ} (hz : ∀ q, size ≤ q → z q = 0)
    (t : TripleTable) (rhs : NQ) :
    ∑ q ∈ Finset.range size, (wordRow (makeTripleWord size t) rhs).coeff q * z q =
      t.h₀ * ∑ q ∈ Finset.Ico t.i₀ (t.i₀ + t.g), z q +
        t.h₁ * ∑ q ∈ Finset.Ico t.i₁ (t.i₁ + t.g), z q +
          t.h₂ * ∑ q ∈ Finset.Ico t.i₂ (t.i₂ + t.g), z q := by
  classical
  rw [sum_Ico_eq_sum_range hz, sum_Ico_eq_sum_range hz, sum_Ico_eq_sum_range hz, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.mp hq
  simp only [Row.coeff, wordRow, makeTripleWord, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hq', Option.map_some, Option.getD_some, List.getElem?_nil,
    Option.getD_none, Nat.cast_zero, sub_zero, Finset.mem_Ico, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq]
  split_ifs <;> push_cast <;> ring

/-- **Window below a cutoff.** A generator window that ends below the cutoff `t` of the labels
`X` holds at most `α ≥ |X|/e` of the cell's width. -/
theorem generatorWindows_le_mul_width (hP : StandingProfile l S P a) (ha : 0 < a) {e : ℕ}
    (he : 0 < e) {X : Finset (ZMod e)} {T : ℕ → ℕ} {t : ℝ}
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hlabel : ∀ᶠ n in l, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ X) {cutoff lo hi : NQ}
    (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {q : ℕ} {α : ℝ} (hα : (X.card : ℝ) / e ≤ α)
    (hR : (cutoff.val : ℝ) - q * a ≤ t) :
    generatorWindows P a cutoff.val q ≤ (splitWidth cutoff lo hi q).val * α := by
  have hW0 : (0 : ℝ) ≤ (splitWidth cutoff lo hi q).val := by exact_mod_cast NQ.val_nonneg _
  have h1 := generatorWindows_le_of_labels hP ha he hT hlabel (δ := 0)
    (width_le_splitWidth ha.le hla hah q) le_rfl hW0 (by rw [sub_zero]; exact min_le_left _ _)
    (by linarith)
  rw [sub_zero, add_zero] at h1
  exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hα hW0)

/-- A closure count that fits at the cell's ends fits at every scale of the cell. -/
theorem closure_fit {v lo hi a : ℝ} (ha : 0 ≤ a) (hla : lo ≤ a) (hah : a ≤ hi) {i j J : ℕ}
    (hij : i ≤ j) (h : J = 1 ∨ (J : ℝ) * (v - j * lo) ≤ v - i * hi) :
    (J : ℝ) * (v - j * a) ≤ v - i * a := by
  have h1 : (j : ℝ) * lo ≤ j * a := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _)
  have h2 : (i : ℝ) * a ≤ i * hi := mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg _)
  rcases h with rfl | h
  · have : (i : ℝ) * a ≤ j * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) ha
    simp only [Nat.cast_one, one_mul]
    linarith
  · have := mul_le_mul_of_nonneg_left (show v - j * a ≤ v - j * lo by linarith)
      (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    linarith

omit [l.NeBot] in
/-- The multiples `g x` of the least positive member are actual periods of scale `g a`. -/
theorem exists_actualPeriod (hP : StandingProfile l S P a) (ha : 0 < a) {g : ℕ} (hg : 1 ≤ g) :
    ∃ y : ℕ → ℕ, IsActualPeriod l S y (g * a) := by
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨fun n => g * leastPositive (S n), hx.mem.mono fun n hn => ?_, ?_,
    mul_pos (Nat.cast_pos.mpr hg) ha⟩
  · simpa only [smul_eq_mul] using (S n).nsmul_mem hn g
  · simpa only [Nat.cast_mul, mul_div_assoc] using
      (tendsto_const_nhds (x := (g : ℝ))).mul hx.tendsto

omit [l.NeBot] in
/-- **Closure cutoff.** Lowering an integer cutoff to `T₁ n / J` keeps its limit when
`J t₂ ≤ t₁`. -/
theorem tendsto_closureCutoff (hl : l ≤ atTop) {T₁ T₂ : ℕ → ℕ} {t₁ t₂ : ℝ} {J : ℕ}
    (hJ : 1 ≤ J) (h₁ : Tendsto (fun n => (T₁ n : ℝ) / n) l (𝓝 t₁))
    (h₂ : Tendsto (fun n => (T₂ n : ℝ) / n) l (𝓝 t₂)) (hJt : J * t₂ ≤ t₁) :
    Tendsto (fun n => ((min (T₂ n) (T₁ n / J) : ℕ) : ℝ) / n) l (𝓝 t₂) := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) l (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hdiv : Tendsto (fun n => ((T₁ n / J : ℕ) : ℝ) / n) l (𝓝 (t₁ / J)) := by
    have hup (n : ℕ) : ((T₁ n / J : ℕ) : ℝ) / n ≤ (T₁ n : ℝ) / n / J := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg n)
    have hlow (n : ℕ) : (T₁ n : ℝ) / n / J - 1 / n ≤ ((T₁ n / J : ℕ) : ℝ) / n := by
      have h := Nat.lt_div_mul_add (a := T₁ n) hJ
      have h' : (T₁ n : ℝ) / J - 1 ≤ (T₁ n / J : ℕ) := by
        have : (T₁ n : ℝ) < (T₁ n / J : ℕ) * J + J := by exact_mod_cast h
        rw [sub_le_iff_le_add, div_le_iff₀ hJ']
        linarith
      calc (T₁ n : ℝ) / n / J - 1 / n = ((T₁ n : ℝ) / J - 1) / n := by ring
        _ ≤ ((T₁ n / J : ℕ) : ℝ) / n := div_le_div_of_nonneg_right h' (Nat.cast_nonneg n)
    have hlim := h₁.div_const (J : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ hlim hlow hup
    simpa using hlim.sub hinv
  have hmin := h₂.min hdiv
  rw [min_eq_left ((le_div_iff₀ hJ').mpr (by linarith))] at hmin
  refine hmin.congr fun n => ?_
  rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]

/-! ### Pair splits -/

set_option maxHeartbeats 1600000 in
/-- **Pair split.** For a standing profile on multiples of 420 whose minimum scale lies in the
cell, a recognized pair split with a checked table has its word row or the option of a pair of
the table. -/
theorem pairSplit_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {cutoff lo hi : NQ}
    (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {size : ℕ}
    (hreach : (cutoff.val : ℝ) ≤ (size + 1) * lo.val) {word : List ℕ} {rhs : NQ}
    {i j g h k J : ℕ} {trim : NQ}
    (hf : PairSplitFacts cutoff lo hi size word rhs i j g h k J trim) {t : PairTable}
    (ht : pairTableOK t = true) (hth : t.h = h) (htk : t.k = k) (htJ : t.J = J)
    {options : Branches}
    (hcov : optionsCover (pairOptionCap cutoff lo hi trim i j) t.table options = true) :
    (wordRow word rhs).Holds size (generatorWindows P a cutoff.val) ∨
      options.Some size (generatorWindows P a cutoff.val) := by
  classical
  have ha : 0 < a := hlo.trans_le hla
  obtain ⟨hword, hg1, hh1, hk1, hJ1, hij, htop, hbudget, hthird, hwidth, -, hrhs, hreps⟩ := hf
  subst hword
  have hτ0 : (0 : ℝ) ≤ trim.val := by exact_mod_cast NQ.val_nonneg trim
  by_cases hrow : (wordRow (makeWord size i j g h k) rhs).Holds size
    (generatorWindows P a cutoff.val)
  · exact Or.inl hrow
  right
  rw [Row.Holds, sum_makeWord (fun q hq => generatorWindows_eq_zero hP hla hreach hq),
    sum_Ico_generatorWindows, sum_Ico_generatorWindows, not_le] at hrow
  simp only [wordRow] at hrow
  set v : ℝ := (cutoff.val : ℝ) with hv
  set τ : ℝ := (trim.val : ℝ) with hτ
  -- The period `g x` of scale `Y = g a`, and the two cutoffs.
  obtain ⟨y, hy⟩ := exists_actualPeriod hP ha hg1
  set Y : ℝ := g * a with hYdef
  have hY : 0 < Y := hy.pos
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set tA := v - i * a - τ with htA
  set tD := v - j * a with htD
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hτa : τ ≤ a / 3 := by linarith
  have htDA : tD < tA := by
    have := mul_le_mul_of_nonneg_right hij' ha.le
    linarith
  have htD0 : 0 ≤ tD := by
    have := mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hJt : (J : ℝ) * tD ≤ tA := by
    rcases hreps with rfl | hr
    · simp only [Nat.cast_one, one_mul]
      exact htDA.le
    · have h1 : (J : ℝ) * tD ≤ J * (v - j * lo.val) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        (Nat.cast_nonneg J)
      have h2 : (i : ℝ) * a ≤ i * hi.val := mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg i)
      linarith
  have hbud : (h : ℝ) * tA + k * tD ≤ 1 + Y := by
    have h1 := mul_le_mul_of_nonneg_left (show tA ≤ v - i * lo.val - τ by
      nlinarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hh0
    have h2 := mul_le_mul_of_nonneg_left (show tD ≤ v - j * lo.val by
      nlinarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hk0
    have h3 := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  -- The surplus of the word.
  obtain ⟨-, hlip, -⟩ := windowMassBounds (U : Filter ℕ) S P y Y hP.toIsProfile hy
  have hsurplus : Y * ((63 + h + k) / 65) < h * windowMass P Y tA + k * windowMass P Y tD := by
    have hWA : windowMass P Y (v - i * a) ≤ windowMass P Y tA + τ := by
      have := hlip tA (v - i * a) (by linarith)
      linarith
    have h1 : Y * ((63 + h + k) / 65) ≤ g * hi.val * ((63 + h + k) / 65) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg g))
        (by positivity)
    linarith [mul_le_mul_of_nonneg_left hWA hh0]
  -- Trim the `h + k` cutoffs to integers.
  let tf : Fin (h + k) → ℝ := Fin.append (fun _ => tA) (fun _ => tD)
  have htfA (s : Fin h) : tf (Fin.castAdd k s) = tA := Fin.append_left _ _ _
  have htfD (s : Fin k) : tf (Fin.natAdd h s) = tD := Fin.append_right _ _ _
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨Tf, -, hlim, htrim, hmonoT, -⟩ := inwardTrim U S P y Y (fun n => n) 1 (h + k) tf
    hP.toIsProfile hy hone (by linarith)
    (fun s => Fin.addCases (motive := fun s => 0 ≤ tf s) (fun s => by rw [htfA]; linarith)
      (fun s => by rw [htfD]; exact htD0) s)
    (by simp only [tf, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith)
  set TA := Tf (Fin.castAdd k ⟨0, hh1⟩) with hTAdef
  set TD := Tf (Fin.natAdd h ⟨0, hk1⟩) with hTDdef
  have hTfA (s : Fin h) : Tf (Fin.castAdd k s) = TA := funext fun n =>
    le_antisymm (hmonoT _ _ (by rw [htfA, htfA]) n) (hmonoT _ _ (by rw [htfA, htfA]) n)
  have hTfD (s : Fin k) : Tf (Fin.natAdd h s) = TD := funext fun n =>
    le_antisymm (hmonoT _ _ (by rw [htfD, htfD]) n) (hmonoT _ _ (by rw [htfD, htfD]) n)
  have hTDA (n : ℕ) : TD n ≤ TA n := hmonoT _ _ (by rw [htfD, htfA]; exact htDA.le) n
  have hlimA : Tendsto (fun n => (TA n : ℝ) / n) U (𝓝 tA) := by
    have := hlim (Fin.castAdd k ⟨0, hh1⟩)
    rwa [htfA] at this
  have hlimD : Tendsto (fun n => (TD n : ℝ) / n) U (𝓝 tD) := by
    have := hlim (Fin.natAdd h ⟨0, hk1⟩)
    rwa [htfD] at this
  -- Lower the second cutoff so that `J` of its members stay below the first.
  let TD' : ℕ → ℕ := fun n => min (TD n) (TA n / J)
  have hlimD' : Tendsto (fun n => (TD' n : ℝ) / n) U (𝓝 tD) :=
    tendsto_closureCutoff hP.le_atTop hJ1 hlimA hlimD hJt
  let T' : Fin (h + k) → ℕ → ℕ := Fin.append (fun _ => TA) (fun _ => TD')
  have hT'A (s : Fin h) : T' (Fin.castAdd k s) = TA := Fin.append_left _ _ _
  have hT'D (s : Fin k) : T' (Fin.natAdd h s) = TD' := Fin.append_right _ _ _
  have hT'le (s : Fin k) (s' : Fin h) (n : ℕ) :
      T' (Fin.natAdd h s) n ≤ T' (Fin.castAdd k s') n := by
    rw [hT'D, hT'A]
    exact (min_le_left _ _).trans (hTDA n)
  -- The surplus word.
  obtain ⟨e, b, Γ, he8, hb0, hev, hΓ0, hbmiss, hap, hcard, hΓnest, hΓmass⟩ :=
    surplusWord hP h420 hy (by omega : 2 ≤ h + k) (t := tf) (T := T')
      (fun s => Fin.addCases
        (motive := fun s => Tendsto (fun n => (T' s n : ℝ) / n) U (𝓝 (tf s)))
        (fun s => by rw [hT'A, htfA]; exact hlimA) (fun s => by rw [hT'D, htfD]; exact hlimD') s)
      (by
        filter_upwards [htrim] with n hn
        have h1 : ∑ s, T' s n = h * TA n + k * TD' n := by
          rw [Fin.sum_univ_add]
          simp only [hT'A, hT'D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h2 : ∑ s, Tf s n = h * TA n + k * TD n := by
          rw [Fin.sum_univ_add]
          simp only [hTfA, hTfD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h3 : k * TD' n ≤ k * TD n := Nat.mul_le_mul_left k (min_le_left _ _)
        omega)
      (fun s s' hss => by
        induction s using Fin.addCases with
        | left s =>
          induction s' using Fin.addCases with
          | left s' => exact Eventually.of_forall fun n => by rw [hT'A, hT'A]
          | right s' =>
            rw [htfA, htfD] at hss
            exact absurd hss (not_le.mpr htDA)
        | right s =>
          induction s' using Fin.addCases with
          | left s' => exact Eventually.of_forall (hT'le s s')
          | right s' => exact Eventually.of_forall fun n => by rw [hT'D, hT'D])
      (by
        have : ∑ s, windowMass P Y (tf s) = h * windowMass P Y tA + k * windowMass P Y tD := by
          rw [Fin.sum_univ_add]
          simp only [htfA, htfD, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [this]
        have : Y ≤ Y * ((63 + h + k) / 65) := by
          have : (2 : ℝ) ≤ h + k := by exact_mod_cast (by omega : 2 ≤ h + k)
          nlinarith
        linarith)
  -- The supports of the two cutoffs.
  set A := Γ (Fin.castAdd k ⟨0, hh1⟩) with hAdef
  set D := Γ (Fin.natAdd h ⟨0, hk1⟩) with hDdef
  have hΓA (s : Fin h) : Γ (Fin.castAdd k s) = A :=
    subset_antisymm (hΓnest _ _ (by rw [htfA, htfA])) (hΓnest _ _ (by rw [htfA, htfA]))
  have hΓD (s : Fin k) : Γ (Fin.natAdd h s) = D :=
    subset_antisymm (hΓnest _ _ (by rw [htfD, htfD])) (hΓnest _ _ (by rw [htfD, htfD]))
  have hΓeq : Γ = Fin.append (fun _ => A) (fun _ => D) := funext fun s =>
    Fin.addCases (motive := fun s => Γ s = Fin.append (fun _ : Fin h => A) (fun _ : Fin k => D) s)
      (fun s => by rw [hΓA, Fin.append_left]) (fun s => by rw [hΓD, Fin.append_right]) s
  have hDA : D ⊆ A := hΓnest _ _ (by rw [htfD, htfA]; exact htDA.le)
  have h0D : (0 : ZMod e) ∈ D := hΓ0 _
  have hsumΓ : sumFinset Γ = h • A + k • D := by
    rw [hΓeq, sumFinset_append, sumFinset_const, sumFinset_const]
  have hcardΓ : ∑ s, (Γ s).card = h * A.card + k * D.card := by
    rw [Fin.sum_univ_add]
    simp only [hΓA, hΓD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmassA := hΓmass (Fin.castAdd k ⟨0, hh1⟩)
  have hmassD := hΓmass (Fin.natAdd h ⟨0, hk1⟩)
  rw [htfA] at hmassA
  rw [htfD] at hmassD
  have hepos : 0 < e := by omega
  have he0 : (0 : ℝ) < e := by exact_mod_cast hepos
  -- The order is below 65.
  have he65 : e < 65 := by
    by_contra! h65
    have hc : (h : ℝ) * A.card + k * D.card + 2 ≤ e + (h + k) := by
      rw [hcardΓ] at hcard
      exact_mod_cast hcard
    have h65' : (65 : ℝ) ≤ e := by exact_mod_cast h65
    have hA' : e * windowMass P Y tA ≤ A.card * Y := by
      rw [le_div_iff₀ he0] at hmassA
      linarith
    have hD' : e * windowMass P Y tD ≤ D.card * Y := by
      rw [le_div_iff₀ he0] at hmassD
      linarith
    have h2 : ((h : ℝ) * A.card + k * D.card) * Y ≤ (e + h + k - 2) * Y :=
      mul_le_mul_of_nonneg_right (by linarith only [hc]) hY.le
    have h3 := mul_lt_mul_of_pos_left hsurplus he0
    have h4 : 0 ≤ ((h : ℝ) + k - 2) * (e - 65) * Y := by
      have : (2 : ℝ) ≤ h + k := by exact_mod_cast (by omega : 2 ≤ h + k)
      exact mul_nonneg (mul_nonneg (by linarith only [this]) (by linarith only [h65'])) hY.le
    linarith only [h2, h3, h4, mul_le_mul_of_nonneg_left hA' hh0,
      mul_le_mul_of_nonneg_left hD' hk0]
  -- A target of the ultrafilter.
  obtain ⟨n, ⟨hey, hnb, himg⟩, hn420⟩ := (hev.and h420).exists
  have : NeZero e := ⟨hepos.ne'⟩
  have hb' : (n : ZMod e) ≠ 0 := hnb ▸ hb0
  have h420e : ¬ e ∣ 420 := fun hd => hb' ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn420))
  have hmiss : (n : ZMod e) ∉ h • A + k • D := by
    rw [hnb, ← hsumΓ]
    exact hbmiss
  have hclos : J • D ⊆ A := by
    have hA' : (rowResidues (S n) (y n) (TA n)).image ZMod.cast = A := by
      have := himg (Fin.castAdd k ⟨0, hh1⟩)
      rwa [hT'A] at this
    have hD' : (rowResidues (S n) (y n) (TD' n)).image ZMod.cast = D := by
      have := himg (Fin.natAdd h ⟨0, hk1⟩)
      rwa [hT'D] at this
    rw [← hA', ← hD']
    exact nsmul_image_subset hey
      ((Nat.mul_le_mul_left J (min_le_right _ _)).trans (Nat.mul_div_le _ _))
  have hrank : h * (A.card - 1) + k * (D.card - 1) ≤ rankCredit h k e :=
    pairRank_le (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hn420)) hh1 hk1
      ⟨0, hDA h0D⟩ ⟨0, h0D⟩ (hsumΓ ▸ hap) hmiss (by rw [← hcardΓ]; exact hcard)
  obtain ⟨p, hp, hpA, hpD⟩ := pairTableOK_sound ht he8 he65 h420e hn420 hb' h0D hDA
    (by rw [htJ]; exact hclos) (by rw [hth, htk]; exact hmiss) (by rw [hth, htk]; exact hrank)
  -- The caps of the option of `p`.
  have hlabA : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ TA n → (z : ZMod e) ∈ A := by
    filter_upwards [hev] with n hn z hz hzT
    have hA' := hn.2.2 (Fin.castAdd k ⟨0, hh1⟩)
    rw [hT'A] at hA'
    exact natCast_mem_of_image hn.1 hA' hz hzT
  have hlabD : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ TD' n → (z : ZMod e) ∈ D := by
    filter_upwards [hev] with n hn z hz hzT
    have hD' := hn.2.2 (Fin.natAdd h ⟨0, hk1⟩)
    rw [hT'D] at hD'
    exact natCast_mem_of_image hn.1 hD' hz hzT
  refine optionsCover_some (p := p) (fun q _ => ?_) t.table options hcov hp
  rw [pairOptionCap_val]
  have hw := width_le_splitWidth (cutoff := cutoff) ha.le hla hah q
  have hW0 : (0 : ℝ) ≤ (splitWidth cutoff lo hi q).val := by exact_mod_cast NQ.val_nonneg _
  split_ifs with hqi hqi' hqj
  · exact (generatorWindows_le_width hP ha v q).trans hw
  · subst hqi'
    have h1 := generatorWindows_le_of_labels hP ha hepos hlimA hlabA hw hτ0 hwidth
      (min_le_right _ _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hpA (show 0 ≤ ((splitWidth cutoff lo hi q).val : ℝ) - τ
      by linarith)
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (1 - (p.1.val : ℝ)) 0) hτ0
    linarith only [h1, h2, h3]
  · refine generatorWindows_le_mul_width hP ha hepos hlimA hlabA hla hah hpA ?_
    have hq' : (i : ℝ) + 1 ≤ q := by exact_mod_cast (show i + 1 ≤ q by omega)
    have := mul_le_mul_of_nonneg_right hq' ha.le
    linarith
  · refine generatorWindows_le_mul_width hP ha hepos hlimD' hlabD hla hah hpD ?_
    have hq' : (j : ℝ) ≤ q := by exact_mod_cast (show j ≤ q by omega)
    have := mul_le_mul_of_nonneg_right hq' ha.le
    linarith

/-! ### Three-input splits -/

set_option maxHeartbeats 1600000 in
/-- **Three-input split.** For a standing profile on multiples of 420 whose minimum scale lies in
the cell, a recognized three-input split with a checked table has its word row or the option of
a triple of the table. -/
theorem tripleSplit_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {cutoff lo hi : NQ}
    (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {size : ℕ}
    (hreach : (cutoff.val : ℝ) ≤ (size + 1) * lo.val) {word : List ℕ} {rhs : NQ}
    {t : TripleTable} (hf : TripleSplitFacts cutoff lo hi size word rhs t)
    (ht : tripleTableOK t = true) {options : Branches}
    (hcov : tripleOptionsCover (tripleOptionCap cutoff lo hi t) t.table options = true) :
    (wordRow word rhs).Holds size (generatorWindows P a cutoff.val) ∨
      options.Some size (generatorWindows P a cutoff.val) := by
  classical
  have ha : 0 < a := hlo.trans_le hla
  obtain ⟨hword, h01, h12, htop, hbudget, hrhs, hr01, hr02, hr12⟩ := hf
  subst hword
  have hok := ht
  simp only [tripleTableOK, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hg1, hh₀1⟩, hh₁1⟩, hh₂1⟩, hJ01⟩, hJ02⟩, hJ12⟩, -⟩ := hok
  by_cases hrow : (wordRow (makeTripleWord size t) rhs).Holds size
    (generatorWindows P a cutoff.val)
  · exact Or.inl hrow
  right
  rw [Row.Holds, sum_makeTripleWord (fun q hq => generatorWindows_eq_zero hP hla hreach hq),
    sum_Ico_generatorWindows, sum_Ico_generatorWindows, sum_Ico_generatorWindows, not_le] at hrow
  simp only [wordRow] at hrow
  set v : ℝ := (cutoff.val : ℝ) with hv
  -- The period `g x` of scale `Y = g a`, and the three cutoffs.
  obtain ⟨y, hy⟩ := exists_actualPeriod hP ha hg1
  set Y : ℝ := t.g * a with hYdef
  have hY : 0 < Y := hy.pos
  have hh₀0 : (0 : ℝ) ≤ t.h₀ := Nat.cast_nonneg _
  have hh₁0 : (0 : ℝ) ≤ t.h₁ := Nat.cast_nonneg _
  have hh₂0 : (0 : ℝ) ≤ t.h₂ := Nat.cast_nonneg _
  have hhh : 2 ≤ t.h₀ + t.h₁ + t.h₂ := by omega
  set t₀ := v - t.i₀ * a with ht₀
  set t₁ := v - t.i₁ * a with ht₁
  set t₂ := v - t.i₂ * a with ht₂
  have ht10 : t₁ < t₀ := by
    have := mul_le_mul_of_nonneg_right (show (t.i₀ : ℝ) + 1 ≤ t.i₁ by exact_mod_cast h01) ha.le
    linarith
  have ht21 : t₂ < t₁ := by
    have := mul_le_mul_of_nonneg_right (show (t.i₁ : ℝ) + 1 ≤ t.i₂ by exact_mod_cast h12) ha.le
    linarith
  have hJt01 : (t.J₀₁ : ℝ) * t₁ ≤ t₀ := closure_fit ha.le hla hah h01.le hr01
  have hJt02 : (t.J₀₂ : ℝ) * t₂ ≤ t₀ := closure_fit ha.le hla hah (h01.trans h12).le hr02
  have hJt12 : (t.J₁₂ : ℝ) * t₂ ≤ t₁ := closure_fit ha.le hla hah h12.le hr12
  have ht20 : 0 ≤ t₂ := by
    have := mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg t.i₂ : (0 : ℝ) ≤ t.i₂)
    linarith
  have hbud : (t.h₀ : ℝ) * t₀ + t.h₁ * t₁ + t.h₂ * t₂ ≤ 1 + Y := by
    have h0 := mul_le_mul_of_nonneg_left (show t₀ ≤ v - t.i₀ * lo.val by
      linarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg t.i₀ : (0 : ℝ) ≤ t.i₀)]) hh₀0
    have h1 := mul_le_mul_of_nonneg_left (show t₁ ≤ v - t.i₁ * lo.val by
      linarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg t.i₁ : (0 : ℝ) ≤ t.i₁)]) hh₁0
    have h2 := mul_le_mul_of_nonneg_left (show t₂ ≤ v - t.i₂ * lo.val by
      linarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg t.i₂ : (0 : ℝ) ≤ t.i₂)]) hh₂0
    have h3 := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg t.g : (0 : ℝ) ≤ t.g)
    linarith
  -- The surplus of the word.
  have hsurplus : Y * ((63 + t.h₀ + t.h₁ + t.h₂) / 65) <
      t.h₀ * windowMass P Y t₀ + t.h₁ * windowMass P Y t₁ + t.h₂ * windowMass P Y t₂ := by
    have h1 : Y * ((63 + t.h₀ + t.h₁ + t.h₂) / 65) ≤
        t.g * hi.val * ((63 + t.h₀ + t.h₁ + t.h₂) / 65) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg _))
        (by positivity)
    linarith
  -- Trim the slots to integers.
  let tf : Fin (t.h₀ + t.h₁ + t.h₂) → ℝ :=
    Fin.append (Fin.append (fun _ => t₀) (fun _ => t₁)) (fun _ => t₂)
  have htf₀ (s : Fin t.h₀) : tf (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ s)) = t₀ := by
    simp only [tf, Fin.append_left]
  have htf₁ (s : Fin t.h₁) : tf (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ s)) = t₁ := by
    simp only [tf, Fin.append_left, Fin.append_right]
  have htf₂ (s : Fin t.h₂) : tf (Fin.natAdd (t.h₀ + t.h₁) s) = t₂ := by
    simp only [tf, Fin.append_right]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨Tf, -, hlim, htrim, hmonoT, -⟩ := inwardTrim U S P y Y (fun n => n) 1 _ tf
    hP.toIsProfile hy hone (by linarith)
    (fin_cases₃ (fun s => by rw [htf₀]; linarith) (fun s => by rw [htf₁]; linarith)
      (fun s => by rw [htf₂]; exact ht20))
    (by
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [htf₀, htf₁, htf₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith)
  set T₀ := Tf (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ ⟨0, hh₀1⟩)) with hT₀def
  set T₁ := Tf (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ ⟨0, hh₁1⟩)) with hT₁def
  set T₂ := Tf (Fin.natAdd (t.h₀ + t.h₁) ⟨0, hh₂1⟩) with hT₂def
  have hTf₀ (s : Fin t.h₀) : Tf (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ s)) = T₀ := funext fun n =>
    le_antisymm (hmonoT _ _ (by rw [htf₀, htf₀]) n) (hmonoT _ _ (by rw [htf₀, htf₀]) n)
  have hTf₁ (s : Fin t.h₁) : Tf (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ s)) = T₁ := funext fun n =>
    le_antisymm (hmonoT _ _ (by rw [htf₁, htf₁]) n) (hmonoT _ _ (by rw [htf₁, htf₁]) n)
  have hTf₂ (s : Fin t.h₂) : Tf (Fin.natAdd (t.h₀ + t.h₁) s) = T₂ := funext fun n =>
    le_antisymm (hmonoT _ _ (by rw [htf₂, htf₂]) n) (hmonoT _ _ (by rw [htf₂, htf₂]) n)
  have hT10 (n : ℕ) : T₁ n ≤ T₀ n := hmonoT _ _ (by rw [htf₁, htf₀]; exact ht10.le) n
  have hlim₀ : Tendsto (fun n => (T₀ n : ℝ) / n) U (𝓝 t₀) := by
    have := hlim (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ ⟨0, hh₀1⟩))
    rwa [htf₀] at this
  have hlim₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁) := by
    have := hlim (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ ⟨0, hh₁1⟩))
    rwa [htf₁] at this
  have hlim₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂) := by
    have := hlim (Fin.natAdd (t.h₀ + t.h₁) ⟨0, hh₂1⟩)
    rwa [htf₂] at this
  -- Lower the later cutoffs so that the closures stay below the earlier ones.
  let T₁' : ℕ → ℕ := fun n => min (T₁ n) (T₀ n / t.J₀₁)
  let T₂'' : ℕ → ℕ := fun n => min (T₂ n) (T₀ n / t.J₀₂)
  let T₂' : ℕ → ℕ := fun n => min (T₂'' n) (T₁' n / t.J₁₂)
  have hlim₁' : Tendsto (fun n => (T₁' n : ℝ) / n) U (𝓝 t₁) :=
    tendsto_closureCutoff hP.le_atTop hJ01 hlim₀ hlim₁ hJt01
  have hlim₂' : Tendsto (fun n => (T₂' n : ℝ) / n) U (𝓝 t₂) :=
    tendsto_closureCutoff hP.le_atTop hJ12 hlim₁'
      (tendsto_closureCutoff hP.le_atTop hJ02 hlim₀ hlim₂ hJt02) hJt12
  have hT21' (n : ℕ) : T₂' n ≤ T₁' n := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have hT10' (n : ℕ) : T₁' n ≤ T₀ n := (min_le_left _ _).trans (hT10 n)
  let T' : Fin (t.h₀ + t.h₁ + t.h₂) → ℕ → ℕ :=
    Fin.append (Fin.append (fun _ => T₀) (fun _ => T₁')) (fun _ => T₂')
  have hT'₀ (s : Fin t.h₀) : T' (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ s)) = T₀ := by
    simp only [T', Fin.append_left]
  have hT'₁ (s : Fin t.h₁) : T' (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ s)) = T₁' := by
    simp only [T', Fin.append_left, Fin.append_right]
  have hT'₂ (s : Fin t.h₂) : T' (Fin.natAdd (t.h₀ + t.h₁) s) = T₂' := by
    simp only [T', Fin.append_right]
  have hnest : ∀ s s', tf s ≤ tf s' → ∀ᶠ n in U, T' s n ≤ T' s' n := by
    refine fin_cases₃ (fun s => fin_cases₃ ?_ ?_ ?_) (fun s => fin_cases₃ ?_ ?_ ?_)
      (fun s => fin_cases₃ ?_ ?_ ?_)
    all_goals intro s' hss
    · exact Eventually.of_forall fun n => by rw [hT'₀, hT'₀]
    · rw [htf₀, htf₁] at hss
      exact absurd hss (not_le.mpr ht10)
    · rw [htf₀, htf₂] at hss
      exact absurd hss (not_le.mpr (ht21.trans ht10))
    · exact Eventually.of_forall fun n => by rw [hT'₁, hT'₀]; exact hT10' n
    · exact Eventually.of_forall fun n => by rw [hT'₁, hT'₁]
    · rw [htf₁, htf₂] at hss
      exact absurd hss (not_le.mpr ht21)
    · exact Eventually.of_forall fun n => by rw [hT'₂, hT'₀]; exact (hT21' n).trans (hT10' n)
    · exact Eventually.of_forall fun n => by rw [hT'₂, hT'₁]; exact hT21' n
    · exact Eventually.of_forall fun n => by rw [hT'₂, hT'₂]
  -- The surplus word.
  obtain ⟨e, b, Γ, he8, hb0, hev, hΓ0, hbmiss, hap, hcard, hΓnest, hΓmass⟩ :=
    surplusWord hP h420 hy hhh (t := tf) (T := T')
      (fin_cases₃ (fun s => by rw [hT'₀, htf₀]; exact hlim₀)
        (fun s => by rw [hT'₁, htf₁]; exact hlim₁') (fun s => by rw [hT'₂, htf₂]; exact hlim₂'))
      (by
        filter_upwards [htrim] with n hn
        have h1 : ∑ s, T' s n = t.h₀ * T₀ n + t.h₁ * T₁' n + t.h₂ * T₂' n := by
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simp only [hT'₀, hT'₁, hT'₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have h2 : ∑ s, Tf s n = t.h₀ * T₀ n + t.h₁ * T₁ n + t.h₂ * T₂ n := by
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simp only [hTf₀, hTf₁, hTf₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have h3 : t.h₁ * T₁' n ≤ t.h₁ * T₁ n := Nat.mul_le_mul_left _ (min_le_left _ _)
        have h4 : t.h₂ * T₂' n ≤ t.h₂ * T₂ n :=
          Nat.mul_le_mul_left _ ((min_le_left _ _).trans (min_le_left _ _))
        omega)
      hnest
      (by
        have : ∑ s, windowMass P Y (tf s) = t.h₀ * windowMass P Y t₀ +
            t.h₁ * windowMass P Y t₁ + t.h₂ * windowMass P Y t₂ := by
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          simp only [htf₀, htf₁, htf₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [this]
        have : Y ≤ Y * ((63 + t.h₀ + t.h₁ + t.h₂) / 65) := by
          have : (2 : ℝ) ≤ t.h₀ + t.h₁ + t.h₂ := by exact_mod_cast hhh
          nlinarith
        linarith)
  -- The supports of the three cutoffs.
  set A := Γ (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ ⟨0, hh₀1⟩)) with hAdef
  set D₁ := Γ (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ ⟨0, hh₁1⟩)) with hD₁def
  set D₂ := Γ (Fin.natAdd (t.h₀ + t.h₁) ⟨0, hh₂1⟩) with hD₂def
  have hΓ₀ (s : Fin t.h₀) : Γ (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ s)) = A :=
    subset_antisymm (hΓnest _ _ (by rw [htf₀, htf₀])) (hΓnest _ _ (by rw [htf₀, htf₀]))
  have hΓ₁ (s : Fin t.h₁) : Γ (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ s)) = D₁ :=
    subset_antisymm (hΓnest _ _ (by rw [htf₁, htf₁])) (hΓnest _ _ (by rw [htf₁, htf₁]))
  have hΓ₂ (s : Fin t.h₂) : Γ (Fin.natAdd (t.h₀ + t.h₁) s) = D₂ :=
    subset_antisymm (hΓnest _ _ (by rw [htf₂, htf₂])) (hΓnest _ _ (by rw [htf₂, htf₂]))
  have hΓeq : Γ = Fin.append (Fin.append (fun _ => A) (fun _ => D₁)) (fun _ => D₂) :=
    funext (fin_cases₃ (fun s => by rw [hΓ₀]; simp only [Fin.append_left])
      (fun s => by rw [hΓ₁]; simp only [Fin.append_left, Fin.append_right])
      (fun s => by rw [hΓ₂]; simp only [Fin.append_right]))
  have hD₁A : D₁ ⊆ A := hΓnest _ _ (by rw [htf₁, htf₀]; exact ht10.le)
  have hD₂D₁ : D₂ ⊆ D₁ := hΓnest _ _ (by rw [htf₂, htf₁]; exact ht21.le)
  have h0D₂ : (0 : ZMod e) ∈ D₂ := hΓ0 _
  have hsumΓ : sumFinset Γ = t.h₀ • A + t.h₁ • D₁ + t.h₂ • D₂ := by
    rw [hΓeq, sumFinset_append, sumFinset_append, sumFinset_const, sumFinset_const,
      sumFinset_const]
  have hcardΓ : ∑ s, (Γ s).card = t.h₀ * A.card + t.h₁ * D₁.card + t.h₂ * D₂.card := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [hΓ₀, hΓ₁, hΓ₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmass₀ := hΓmass (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ ⟨0, hh₀1⟩))
  have hmass₁ := hΓmass (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ ⟨0, hh₁1⟩))
  have hmass₂ := hΓmass (Fin.natAdd (t.h₀ + t.h₁) ⟨0, hh₂1⟩)
  rw [htf₀] at hmass₀
  rw [htf₁] at hmass₁
  rw [htf₂] at hmass₂
  have hepos : 0 < e := by omega
  have he0 : (0 : ℝ) < e := by exact_mod_cast hepos
  -- The order is below 65.
  have he65 : e < 65 := by
    by_contra! h65
    have hc : (t.h₀ : ℝ) * A.card + t.h₁ * D₁.card + t.h₂ * D₂.card + 2 ≤
        e + (t.h₀ + t.h₁ + t.h₂) := by
      rw [hcardΓ] at hcard
      exact_mod_cast hcard
    have h65' : (65 : ℝ) ≤ e := by exact_mod_cast h65
    have hm (X : Finset (ZMod e)) (s : ℝ) (h : windowMass P Y s ≤ X.card * Y / e) :
        e * windowMass P Y s ≤ X.card * Y := by
      rw [le_div_iff₀ he0] at h
      linarith
    have h2 : ((t.h₀ : ℝ) * A.card + t.h₁ * D₁.card + t.h₂ * D₂.card) * Y ≤
        (e + t.h₀ + t.h₁ + t.h₂ - 2) * Y :=
      mul_le_mul_of_nonneg_right (by linarith only [hc]) hY.le
    have h3 := mul_lt_mul_of_pos_left hsurplus he0
    have h4 : 0 ≤ ((t.h₀ : ℝ) + t.h₁ + t.h₂ - 2) * (e - 65) * Y := by
      have : (2 : ℝ) ≤ t.h₀ + t.h₁ + t.h₂ := by exact_mod_cast hhh
      exact mul_nonneg (mul_nonneg (by linarith only [this]) (by linarith only [h65'])) hY.le
    linarith only [h2, h3, h4, mul_le_mul_of_nonneg_left (hm _ _ hmass₀) hh₀0,
      mul_le_mul_of_nonneg_left (hm _ _ hmass₁) hh₁0, mul_le_mul_of_nonneg_left (hm _ _ hmass₂) hh₂0]
  -- A target of the ultrafilter.
  obtain ⟨n, ⟨hey, hnb, himg⟩, hn420⟩ := (hev.and h420).exists
  have : NeZero e := ⟨hepos.ne'⟩
  have hb' : (n : ZMod e) ≠ 0 := hnb ▸ hb0
  have h420e : ¬ e ∣ 420 := fun hd => hb' ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn420))
  have hmiss : (n : ZMod e) ∉ t.h₀ • A + t.h₁ • D₁ + t.h₂ • D₂ := by
    rw [hnb, ← hsumΓ]
    exact hbmiss
  have hA' : (rowResidues (S n) (y n) (T₀ n)).image ZMod.cast = A := by
    have := himg (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ ⟨0, hh₀1⟩))
    rwa [hT'₀] at this
  have hD₁' : (rowResidues (S n) (y n) (T₁' n)).image ZMod.cast = D₁ := by
    have := himg (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ ⟨0, hh₁1⟩))
    rwa [hT'₁] at this
  have hD₂' : (rowResidues (S n) (y n) (T₂' n)).image ZMod.cast = D₂ := by
    have := himg (Fin.natAdd (t.h₀ + t.h₁) ⟨0, hh₂1⟩)
    rwa [hT'₂] at this
  have hJ01' : t.J₀₁ • D₁ ⊆ A := by
    rw [← hA', ← hD₁']
    exact nsmul_image_subset hey
      ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _))
  have hJ02' : t.J₀₂ • D₂ ⊆ A := by
    rw [← hA', ← hD₂']
    exact nsmul_image_subset hey ((Nat.mul_le_mul_left _
      ((min_le_left _ _).trans (min_le_right _ _))).trans (Nat.mul_div_le _ _))
  have hJ12' : t.J₁₂ • D₂ ⊆ D₁ := by
    rw [← hD₁', ← hD₂']
    exact nsmul_image_subset hey
      ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _))
  have hrank := tripleRank_le (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hn420))
    hh₀1 hh₁1 hh₂1 ⟨0, hD₁A (hD₂D₁ h0D₂)⟩ ⟨0, hD₂D₁ h0D₂⟩ ⟨0, h0D₂⟩ (hsumΓ ▸ hap) hmiss
    (by rw [← hcardΓ]; exact hcard)
  obtain ⟨p, hp, hpA, hpD₁, hpD₂⟩ := tripleTableOK_sound ht he8 he65 h420e hn420 hb' h0D₂
    hD₂D₁ hD₁A hJ01' hJ02' hJ12' hmiss hrank
  -- The caps of the option of `p`.
  have hlab₀ : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T₀ n → (z : ZMod e) ∈ A := by
    filter_upwards [hev] with n hn z hz hzT
    have hX := hn.2.2 (Fin.castAdd t.h₂ (Fin.castAdd t.h₁ ⟨0, hh₀1⟩))
    rw [hT'₀] at hX
    exact natCast_mem_of_image hn.1 hX hz hzT
  have hlab₁ : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T₁' n → (z : ZMod e) ∈ D₁ := by
    filter_upwards [hev] with n hn z hz hzT
    have hX := hn.2.2 (Fin.castAdd t.h₂ (Fin.natAdd t.h₀ ⟨0, hh₁1⟩))
    rw [hT'₁] at hX
    exact natCast_mem_of_image hn.1 hX hz hzT
  have hlab₂ : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T₂' n → (z : ZMod e) ∈ D₂ := by
    filter_upwards [hev] with n hn z hz hzT
    have hX := hn.2.2 (Fin.natAdd (t.h₀ + t.h₁) ⟨0, hh₂1⟩)
    rw [hT'₂] at hX
    exact natCast_mem_of_image hn.1 hX hz hzT
  have hbelow {i q : ℕ} (hiq : i ≤ q) : v - q * a ≤ v - i * a := by
    have := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ q by exact_mod_cast hiq) ha.le
    linarith
  refine tripleOptionsCover_some (p := p) (fun q _ => ?_) t.table options hcov hp
  rw [tripleOptionCap_val]
  split_ifs with hq₀ hq₁ hq₂
  · exact (generatorWindows_le_width hP ha v q).trans (width_le_splitWidth ha.le hla hah q)
  · exact generatorWindows_le_mul_width hP ha hepos hlim₀ hlab₀ hla hah hpA
      (hbelow (by omega))
  · exact generatorWindows_le_mul_width hP ha hepos hlim₁' hlab₁ hla hah hpD₁
      (hbelow (by omega))
  · exact generatorWindows_le_mul_width hP ha hepos hlim₂' hlab₂ hla hah hpD₂
      (hbelow (by omega))

end Erdos361.Row19
