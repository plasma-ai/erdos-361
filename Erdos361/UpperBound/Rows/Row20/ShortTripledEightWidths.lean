module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile

import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical scores for the order-eight short tripled pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row20

open Shared A15

/-- A complementary residue tail forces a physical lower bound on any pure
word whose residue has that complement. -/
private theorem height_of_complement {S : AddSubmonoid ℕ} {n x k d : ℕ} {H : ℝ}
    {r : ZMod d} (hom : n ∉ S) (hH : 0 ≤ H) (hx : x ∈ S)
    (hres : (n : ZMod d) - (k : ZMod d) * (x : ZMod d) = r)
    (htail : ∀ z : ℕ, H * n ≤ z → (z : ZMod d) = r → z ∈ S) :
    (1 - H) * n ≤ (k : ℝ) * x := by
  by_contra! hlow
  have hkx' : (k : ℝ) * x ≤ n := by linarith [mul_nonneg hH (Nat.cast_nonneg (α := ℝ) n)]
  have hkx : k * x ≤ n := by exact_mod_cast hkx'
  have hz : (H : ℝ) * n ≤ (n - k * x : ℕ) := by
    rw [Nat.cast_sub hkx, Nat.cast_mul]
    linarith only [hlow]
  have hzr : ((n - k * x : ℕ) : ZMod d) = r := by rwa [Nat.cast_sub hkx, Nat.cast_mul]
  have hxk : k * x ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hx k
  exact hom (by simpa [Nat.add_sub_of_le hkx] using S.add_mem hxk (htail _ hz hzr))

/-- A step-eight zero tail adequate for the reflected score comparison. -/
def EightZeroTail (S : AddSubmonoid ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 2 * n ≤ 5 * z → (z : ZMod 8) = 0 → z ∈ S

private theorem orderEight_odd_labels (r : ZMod 8) (h : (4 : ZMod 8) * r = 4) :
    r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
  have hcheck : ∀ r : ZMod 8, (4 : ZMod 8) * r = 4 → r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by decide +kernel
  exact hcheck r h

private theorem orderEight_missing_pair (D : Finset (ZMod 8)) (hzero : 0 ∈ D)
    (hmiss : (4 : ZMod 8) ∉ D + D) :
    ∃ r s : ZMod 8, (4 : ZMod 8) * r = 4 ∧ 4 * s = 4 ∧ D ⊆ {0, r, s} := by
  have hodd : ∀ q : ZMod 8, q ≠ 0 → q ≠ 4 → q + q ≠ 4 → (4 : ZMod 8) * q = 4 := by decide +kernel
  have h4 : (4 : ZMod 8) ∉ D := fun h => hmiss (Finset.mem_add.mpr ⟨0, hzero, 4, h, zero_add _⟩)
  have h13 : (1 : ZMod 8) ∈ D → (3 : ZMod 8) ∉ D := fun h h' =>
    hmiss (Finset.mem_add.mpr ⟨1, h, 3, h', by decide⟩)
  have h57 : (5 : ZMod 8) ∈ D → (7 : ZMod 8) ∉ D := fun h h' =>
    hmiss (Finset.mem_add.mpr ⟨5, h, 7, h', by decide⟩)
  let r : ZMod 8 := if (1 : ZMod 8) ∈ D then 1 else 3
  let s : ZMod 8 := if (5 : ZMod 8) ∈ D then 5 else 7
  refine ⟨r, s, ?_, ?_, ?_⟩
  · dsimp [r]
    split <;> decide
  · dsimp [s]
    split <;> decide
  · intro q hq
    by_cases hq0 : q = 0
    · simp [hq0]
    have hqodd := hodd q hq0 (fun h => h4 (h ▸ hq))
      (fun h => hmiss (Finset.mem_add.mpr ⟨q, hq, q, hq, h⟩))
    rcases orderEight_odd_labels q hqodd with h | h | h | h
    · subst q
      simp [r, hq]
    · subst q
      have hno : (1 : ZMod 8) ∉ D := fun h => h13 h hq
      simp [r, hno]
    · subst q
      simp [s, hq]
    · subst q
      have hno : (5 : ZMod 8) ∉ D := fun h => h57 h hq
      simp [s, hno]

/-- An occupied projected residue has a nonnegative representative by its cutoff. -/
theorem exists_row_member {S : AddSubmonoid ℕ} {x T : ℕ} {r : ZMod x} (hr : r ∈ rowResidues S x T) :
    ∃ z ∈ S, z ≤ T ∧ (z : ZMod x) = r := by
  classical
  obtain ⟨z, hz, hzr⟩ := Finset.mem_image.mp hr
  obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
  exact ⟨z, hzS, by have := Finset.mem_range.mp hzT; omega, hzr⟩

private theorem orderEight_zero_count {S : AddSubmonoid ℕ} {n p : ℕ}
    (hn : 1000 ≤ n) (hom : n ∉ S) (hb : (n : ZMod 8) = 4)
    (hp : 0 < p) (hpS : p ∈ S) (hpR : (p : ZMod 8) = 0) (hpU : (p : ℝ) ≤ 21 / 500 * n)
    (htail : EightZeroTail S n) :
    let T := ⌊anchor * n⌋₊
    let L := ⌊(1 / 4 : ℝ) * n⌋₊
    (8 : ℤ) * semigroupPrefixCard S T ≤ 3 * (T : ℤ) - 2 * L + 32 := by
  classical
  let T := ⌊anchor * n⌋₊
  let L := ⌊(1 / 4 : ℝ) * n⌋₊
  let D := rowResidues S 8 T
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : (T : ℝ) ≤ anchor * n := Nat.floor_le (mul_nonneg (by norm_num [anchor]) (Nat.cast_nonneg n))
  have hT' : anchor * n < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL : (L : ℝ) ≤ 1 / 4 * n := Nat.floor_le (by positivity)
  have hLT : L ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n))
  norm_num [anchor] at hT hT'
  have hzeroTail (z : ℕ) (hz : (2 / 5 : ℝ) * n ≤ z) (hr : (z : ZMod 8) = 0) : z ∈ S := by
    apply htail z _ hr
    exact_mod_cast (show (2 : ℝ) * n ≤ 5 * z by linarith only [hz])
  have hmiss : (4 : ZMod 8) ∉ D + D := by
    intro h
    obtain ⟨r, hr, s, hs, hrs⟩ := Finset.mem_add.mp h
    obtain ⟨x, hxS, hxT, hxr⟩ := exists_row_member hr
    obtain ⟨y, hyS, hyT, hys⟩ := exists_row_member hs
    have hxT' : (x : ℝ) ≤ T := by exact_mod_cast hxT
    have hyT' : (y : ℝ) ≤ T := by exact_mod_cast hyT
    have hword : (n : ZMod 8) - (1 : ZMod 8) * ((x + y : ℕ) : ZMod 8) = 0 := by
      rw [hb, Nat.cast_add, hxr, hys, hrs, one_mul, sub_self]
    have hmin := height_of_complement (k := 1) hom (by norm_num) (S.add_mem hxS hyS) hword hzeroTail
    push_cast at hmin
    norm_num at hmin
    linarith only [hT, hxT', hyT', hmin, hn']
  obtain ⟨r, s, hr, hs, hcover⟩ := orderEight_missing_pair D (zero_mem_rowResidues S 8 T) hmiss
  let R := labelMembers S T 8 0
  let A (q : ZMod 8) := labelMembers S L 8 q
  let G (q : ZMod 8) := (labelMembers S T 8 q).filter (fun z => L ≤ z)
  have hR (z : ℕ) (hz : z ∈ R) : z ∈ S ∧ 0 ≤ z ∧ z ≤ T ∧ (z : ZMod 8) = 0 := by
    have hz' := mem_labelMembers.mp hz
    exact ⟨hz'.2.1, Nat.zero_le _, hz'.1.2, hz'.2.2⟩
  have hcharge (q : ZMod 8) (hq : (4 : ZMod 8) * q = 4) :
      (8 : ℤ) * (2 * ((A q).card : ℤ) + R.card) ≤ T + 16 := by
    have hA (z : ℕ) (hz : z ∈ A q) : z ∈ S ∧ (z : ZMod 8) = q := (mem_labelMembers.mp hz).2
    have hh : (4 : ZMod 8) * q + 0 = n := by rw [hb, hq, add_zero]
    have h := shifted_reflection_charge hom (Nat.zero_le T) hp hpS hpR (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
      hh hA hR (by
        intro z hz
        have hz' : (z : ℝ) ≤ L := by exact_mod_cast (mem_labelMembers.mp hz).1.2
        exact_mod_cast (show (4 : ℝ) * z + 0 ≤ n by linarith only [hz', hL])) (by
        intro x hx z hz
        have hz' : (z : ℝ) ≤ L := by exact_mod_cast (mem_labelMembers.mp hz).1.2
        have hword : (n : ZMod 8) - (4 : ZMod 8) * (x : ZMod 8) = 0 := by
          rw [hb, (hA x hx).2, hq, sub_self]
        have hx' := height_of_complement (k := 4) hom (by norm_num) (hA x hx).1 hword hzeroTail
        exact_mod_cast (show (2 : ℝ) * z + p + 0 ≤ 2 * x + T by
          norm_num at hx'
          linarith only [hz', hL, hpU, hT', hx', hn']))
    norm_num at h ⊢
    exact h
  have hpack (q : ZMod 8) : (8 : ℤ) * (G q).card ≤ (T : ℤ) - L + 8 := by
    have h := mul_card_le_of_modEq (F := G q) (A := L) (B := T) (e := 8)
      (fun z hz => ⟨by exact_mod_cast (Finset.mem_filter.mp hz).2,
        by exact_mod_cast (mem_labelMembers.mp (Finset.mem_filter.mp hz).1).1.2⟩)
      (fun _ hz _ hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.trans
          (mem_labelMembers.mp (Finset.mem_filter.mp hw).1).2.2.symm))
    rw [max_eq_right (by omega)] at h
    exact h
  have hadd (q : ZMod 8) {z : ℕ} (hz : z ∈ labelMembers S T 8 q) : z ∈ A q ∪ G q := by
    by_cases hzL : L ≤ z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzL⟩)
    · obtain ⟨⟨hz0, -⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hz0, by omega⟩, hzS, hzr⟩)
  let F := R ∪ ((A r ∪ G r) ∪ (A s ∪ G s))
  have hsub : (Finset.Icc 1 T).filter (· ∈ S) ⊆ F := by
    intro z hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz0, hzT⟩ := Finset.mem_Icc.mp hzI
    have hrz := hcover (natCast_mem_rowResidues hzS hzT)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrz
    rcases hrz with hzR | hzA | hzB
    · exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, hzR⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hadd r (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, hzA⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hadd s (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, hzB⟩)))
  have hcount : semigroupPrefixCard S T ≤ R.card + (A r).card + (A s).card + (G r).card + (G s).card := by
    have hsub' : semigroupPrefixCard S T ≤ F.card := Finset.card_le_card hsub
    have h1 : F.card ≤ R.card + ((A r ∪ G r) ∪ (A s ∪ G s)).card := Finset.card_union_le _ _
    have h2 := Finset.card_union_le (A r ∪ G r) (A s ∪ G s)
    have h3 := Finset.card_union_le (A r) (G r)
    have h4 := Finset.card_union_le (A s) (G s)
    omega
  have hcount' : (semigroupPrefixCard S T : ℤ) ≤ (R.card : ℤ) + (A r).card + (A s).card + (G r).card + (G s).card := by
    exact_mod_cast hcount
  change (8 : ℤ) * semigroupPrefixCard S T ≤ 3 * (T : ℤ) - 2 * L + 32
  linarith only [hcount', hcharge r hr, hcharge s hs, hpack r, hpack s]

/-- The zero tail alone is sufficient for the ordinary order-eight profile comparison. -/
theorem orderEight_profile_le_of_zero_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (haU : a ≤ highStart)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hmod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 8) = 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (htail : ∀ᶠ n : ℕ in U, EightZeroTail (S n) n) : P anchor ≤ benchmark := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  let L (n : ℕ) := ⌊(1 / 4 : ℝ) * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num [anchor])))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 4)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (32 : ℝ)).mono_left hP.le_atTop
  have hpu := hP.scale.eventually (gt_mem_nhds (haU.trans_lt (by norm_num [highStart] : highStart < 21 / 500)))
  have hscore := le_of_tendsto_of_tendsto ((hP.tendsto anchor).const_mul 8)
    (((hT.const_mul 3).sub (hL.const_mul 2)).add hε) (by
      filter_upwards [hP.le_atTop (eventually_ge_atTop 1000), hP.omits, hmin, hmod, hb, htail, hpu] with n hn hom hp hm hbn ht hpU
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hpU' := (div_lt_iff₀ hn').mp hpU
      have h := orderEight_zero_count hn hom hbn hp (Row2.leastPositive_mem hp) hm hpU'.le ht
      change (8 : ℤ) * semigroupPrefixCard (S n) (T n) ≤ 3 * (T n : ℤ) - 2 * L n + 32 at h
      have h' : (8 : ℝ) * semigroupPrefixCard (S n) (T n) ≤ 3 * (T n : ℝ) - 2 * L n + 32 := by exact_mod_cast h
      simpa only [prefixDensity, mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right h' hn'.le)
  norm_num [anchor, benchmark] at hscore ⊢
  linarith only [hscore]

/-- For the two odd labels and the possible late fourth label, the lattice
step and the fourfold target word suffice to bound the score. -/
theorem orderEight_profile_le_of_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u : ℝ} (hP : StandingProfile U S P a) (hu₀ : 1 / 5 ≤ u) (hu : u ≤ right)
    {r s : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (hcover : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊anchor * n⌋₊ → z ∈ S n →
      (z : ZMod 8) ∈ ({0, r, s, 4} : Finset (ZMod 8)))
    (hfloor : ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ∈ S n → ((z : ZMod 8) = r ∨ (z : ZMod 8) = s) →
      (1 / 2 - u - 1 / 1000) * n ≤ z)
    {V : ℕ → ℕ} (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (h4 : ∀ᶠ n : ℕ in U, (16 : ℝ) * (labelMembers (S n) ⌊anchor * n⌋₊ 8 4).card ≤
      ⌊anchor * n⌋₊ - ((min (V n) ⌊anchor * n⌋₊ : ℕ) : ℝ) + 64) :
    P anchor ≤ benchmark := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  have hS : 0 ≤ anchor := by norm_num [anchor]
  have hu' : u ≤ 3 / 10 := hu
  obtain ⟨μ₀, h₀⟩ := exists_label_mass (U := U) (S := S) (0 : ZMod 8)
  obtain ⟨μr, hMr⟩ := exists_label_mass (U := U) (S := S) r
  obtain ⟨μs, hMs⟩ := exists_label_mass (U := U) (S := S) s
  obtain ⟨μ₄, hM₄⟩ := exists_label_mass (U := U) (S := S) (4 : ZMod 8)
  have hz := packedLabelMass (f := fun _ => 0) (L := 0) hP.le_atTop
    (by simpa only [Nat.cast_zero, zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
    h₀ (Eventually.of_forall fun _ => ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hS))
  have hmin : Tendsto (fun n => (min (V n) (T n) : ℕ) / (n : ℝ)) U (𝓝 (min u anchor)) := by
    refine (hV.min hT).congr' (Eventually.of_forall fun n => ?_)
    change min ((V n : ℝ) / n) ((T n : ℝ) / n) = ((min (V n) (T n) : ℕ) : ℝ) / n
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (64 : ℝ)).mono_left hP.le_atTop
  have hcap₄ : 16 * μ₄ ≤ anchor - min u anchor := by
    have h := le_of_tendsto_of_tendsto (hM₄.const_mul 16) ((hT.sub hmin).add hε) (by
      filter_upwards [h4] with n h
      simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
    linarith only [h]
  have hsym (q : ZMod 8) (hq : q = r ∨ q = s) (hword : (4 : ZMod 8) * q = 4) {μ : ℝ}
      (hm : Tendsto (fun n => ((labelMembers (S n) (T n) 8 q).card : ℝ) / n) U (𝓝 μ)) :
      μ ≤ (51 / 1000 : ℝ) / 8 := by
    apply T6.labelWidth_le_radius (by decide : 0 < 8) (by decide : 2 ≤ 4) q
      (ρ := 51 / 1000) (by norm_num) (θ := fun _ => 0) hP.le_atTop hP.omits _ _ (by simp) hm
    · exact hn.mono fun _ h => by simpa [h] using hword
    · filter_upwards [hfloor] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hlo := hf z hzS (by rwa [hzr])
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have huₙ := mul_le_mul_of_nonneg_right hu' hn₀
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at hhi ⊢ <;> linarith only [hlo, hhi, huₙ, hn₀]
  let m := min anchor (1 / 2 - u - 1 / 1000)
  have hm₀ : 0 ≤ m := le_min hS (by linarith only [hu'])
  have hmS : m ≤ anchor := min_le_left _ _
  have hpack (q : ZMod 8) (hq : q = r ∨ q = s) {μ : ℝ}
      (hm : Tendsto (fun n => ((labelMembers (S n) (T n) 8 q).card : ℝ) / n) U (𝓝 μ)) :
      8 * μ ≤ anchor - m := by
    apply packedLabelMass hP.le_atTop
      (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hm₀))) hm
    filter_upwards [hfloor] with n hf
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hmS (Nat.cast_nonneg n)), ?_⟩
    intro z hz
    obtain ⟨-, hzS, hzr⟩ := mem_labelMembers.mp hz
    apply Nat.floor_le_of_le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans (hf z hzS (by rwa [hzr]))
  have htotal := labelMass_sum hP h₀ hMr hMs hM₄ hcover
  by_cases hu25 : (1 / 4 : ℝ) ≤ u
  · have hmin4 : (1 / 4 : ℝ) ≤ min u anchor := le_min hu25 (by norm_num [anchor])
    have hlate := hcap₄.trans (sub_le_sub_left hmin4 anchor)
    have hR := hsym r (Or.inl rfl) hr hMr
    have hS' := hsym s (Or.inr rfl) hs hMs
    norm_num [anchor, benchmark] at hz hlate hR hS' htotal ⊢
    linarith only [hz, hlate, hR, hS', htotal]
  · have hu25' := lt_of_not_ge hu25
    have hmin4 : min u anchor = u := min_eq_left (hu25'.le.trans (by norm_num [anchor]))
    have hR := hpack r (Or.inl rfl) hMr
    have hS' := hpack s (Or.inr rfl) hMs
    rw [hmin4] at hcap₄
    by_cases hcut : 1 / 2 - u - 1 / 1000 ≤ anchor
    · rw [show m = 1 / 2 - u - 1 / 1000 from min_eq_right hcut] at hR hS'
      norm_num [anchor, benchmark] at hz hcap₄ hR hS' htotal ⊢
      linarith only [hz, hcap₄, hR, hS', htotal, hu25']
    · rw [show m = anchor from min_eq_left (le_of_not_ge hcut)] at hR hS'
      norm_num [anchor, benchmark] at hz hcap₄ hR hS' htotal ⊢
      linarith only [hz, hcap₄, hR, hS', htotal, hu₀]

/-- The larger three-label support is zero and two distinct noncomplementary odds. -/
theorem ActualOrderEightPair.exists_orderEight_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {u : ℝ} (Q : ActualOrderEightPair U S u)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hcard : Q.rightLabels.card = 3) :
    ∃ r s : ZMod 8, Q.rightLabels = {0, r, s} ∧ r ≠ s ∧ r + s ≠ 4 ∧
      (4 : ZMod 8) * r = 4 ∧ 4 * s = 4 := by
  have hErase : (Q.rightLabels.erase 0).card = 2 := by rw [Finset.card_erase_of_mem Q.right_zero, hcard]
  obtain ⟨r, s, hrs, hEq⟩ := Finset.card_eq_two.mp hErase
  have hr : r ∈ Q.rightLabels.erase 0 := by rw [hEq]; simp
  have hs : s ∈ Q.rightLabels.erase 0 := by rw [hEq]; simp
  have hY : Q.rightLabels = {0, r, s} := by rw [← Finset.insert_erase Q.right_zero, hEq]
  obtain ⟨-, -, -, hodd, hcomp⟩ := Q.orderEight_labels hclass
  refine ⟨r, s, hY, hrs, ?_, hodd r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1,
    hodd s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1⟩
  intro h
  have heq : 4 - r = s := by rw [← h]; ring
  exact hcomp r (Finset.mem_erase.mp hr).2 (heq.symm ▸ (Finset.mem_erase.mp hs).2)

private theorem orderEight_double_labels (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    let Y : Finset (ZMod 8) := {0, r, s}
    (∀ z : ZMod 8, (4 - z ∉ Y + Y) ↔ z ∈ Y) ∧ (4 : ZMod 8) ∉ Y ∧
      (2 : ZMod 8) ∈ Y + Y ∧ (6 : ZMod 8) ∈ Y + Y := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      let Y : Finset (ZMod 8) := {0, r, s}
      (∀ z : ZMod 8, (4 - z ∉ Y + Y) ↔ z ∈ Y) ∧ (4 : ZMod 8) ∉ Y ∧
        (2 : ZMod 8) ∈ Y + Y ∧ (6 : ZMod 8) ∈ Y + Y := by decide +kernel
  exact h r s hr hs hne hcomp

/-- A dense larger window supplies these doubled tails. The strict slack at
`301/500` accepts the error from inward trimming. -/
def EightDoubleTails (S : AddSubmonoid ℕ) (n : ℕ) (Y : Finset (ZMod 8)) : Prop :=
  ∀ z : ℕ, (301 / 500 : ℝ) * n ≤ z → (z : ZMod 8) ∈ Y + Y → z ∈ S

/-- Doubling the dense larger fibers forces the zero class and the two odd
classes to account for the whole physical prefix. -/
theorem orderEight_profile_le_of_double_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) {r s : ZMod 8}
    (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (htails : ∀ᶠ n : ℕ in U, EightDoubleTails (S n) n ({0, r, s} : Finset (ZMod 8))) :
    P anchor ≤ benchmark := by
  let Y : Finset (ZMod 8) := {0, r, s}
  have hY := orderEight_double_labels r s hr hs hne hcomp
  have hsupport : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊anchor * n⌋₊ → z ∈ S n → (z : ZMod 8) ∈ Y := by
    filter_upwards [hP.omits, hn, htails, hP.le_atTop (eventually_gt_atTop 0)] with n hom hbn ht hn₀ z hz₀ hzT hzS
    refine (hY.1 _).mp fun hbad => ?_
    have hres : (n : ZMod 8) - (1 : ZMod 8) * (z : ZMod 8) = 4 - z := by rw [hbn, one_mul]
    have hlow := height_of_complement (k := 1) hom (by norm_num) hzS hres
      (fun w hw hwr => ht w hw (hwr.symm ▸ hbad))
    have hhi : (z : ℝ) ≤ anchor * n :=
      (show (z : ℝ) ≤ ⌊anchor * n⌋₊ by exact_mod_cast hzT).trans
        (Nat.floor_le (mul_nonneg (by norm_num [anchor]) (Nat.cast_nonneg n)))
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    norm_num [anchor] at hhi hlow
    linarith only [hhi, hlow, hn₀']
  have hfloor : ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ∈ S n → ((z : ZMod 8) = r ∨ (z : ZMod 8) = s) →
      (1 / 2 - right - 1 / 1000) * n ≤ z := by
    filter_upwards [hP.omits, hn, htails] with n hom hbn ht z hzS hzq
    have hzY : (z : ZMod 8) ∈ Y := by rcases hzq with h | h <;> simp [Y, h]
    have hz₄ : (4 : ZMod 8) * (z : ZMod 8) = 4 := by rcases hzq with h | h <;> rwa [h]
    have hres : (n : ZMod 8) - (2 : ZMod 8) * (z : ZMod 8) = (z : ZMod 8) + z := by
      rw [hbn, ← hz₄]
      ring
    have hlow := height_of_complement (k := 2) hom (by norm_num) hzS hres (fun w hw hwr =>
      ht w hw (Finset.mem_add.mpr ⟨z, hzY, z, hzY, hwr.symm⟩))
    norm_num [right] at hlow ⊢
    linarith only [hlow]
  have hV : Tendsto (fun n : ℕ => (⌊right * n⌋₊ : ℝ) / n) U (𝓝 right) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num [right])))
  refine orderEight_profile_le_of_labels hP (by norm_num [right]) le_rfl hr hs hn ?_ hfloor hV ?_
  · exact hsupport.mono fun _ h z hz₀ hzT hzS =>
      (show Y ⊆ ({0, r, s, 4} : Finset (ZMod 8)) by simp [Y, Finset.insert_subset_iff]) (h z hz₀ hzT hzS)
  · filter_upwards [hsupport] with n h
    have hempty : labelMembers (S n) ⌊anchor * n⌋₊ 8 4 = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨⟨hz₀, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hbad := h z hz₀ hzT hzS
      rw [hzr] at hbad
      exact hY.2.1 hbad
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_add_eq_add_sub, sub_nonneg]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (le_add_of_nonneg_right (by norm_num))

/-- Fine zero tails: lifts `F` of label zero modulo a multiple `e` of eight,
at least `e / 16` of them, with tails from `2n/5`. -/
def EightFineZero (S : AddSubmonoid ℕ) (n : ℕ) : Prop :=
  ∃ e : ℕ, ∃ F : Finset (ZMod e), 0 < e ∧ 8 ∣ e ∧ e ≤ 64 ∧ e ≤ 16 * F.card ∧
    (∀ q ∈ F, (q.cast : ZMod 8) = 0) ∧ ∀ z : ℕ, 2 * n ≤ 5 * z → (z : ZMod e) ∈ F → z ∈ S

/-- The fine branch retains at most half of the lifts of label four. Its odd
and nonzero even tails use the two larger odd fibers. -/
structure EightFineTails (S : AddSubmonoid ℕ) (n : ℕ) (Y : Finset (ZMod 8)) (u : ℝ) : Prop where
  odd : ∀ z : ℕ, (2 / 5 : ℝ) * n ≤ z → (z : ZMod 8) ∈ Y → (z : ZMod 8) ≠ 0 → z ∈ S
  even : ∀ z : ℕ, 2 * (u + 1 / 1000) * n ≤ z → (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8)) → z ∈ S
  zero : EightFineZero S n

private theorem omit_prefix_of_tail {S : AddSubmonoid ℕ} {n z d : ℕ} {H : ℝ} {r : ZMod d}
    (hn : 0 < n) (hom : n ∉ S) (hH : 0 ≤ H) (hfit : H ≤ 301 / 500)
    (hzT : z ≤ ⌊anchor * n⌋₊) (hzS : z ∈ S) (hres : (n : ZMod d) - (z : ZMod d) = r)
    (htail : ∀ w : ℕ, H * n ≤ w → (w : ZMod d) = r → w ∈ S) : False := by
  have hlow := height_of_complement (k := 1) hom hH hzS (by simpa using hres) htail
  have hhi : (z : ℝ) ≤ anchor * n :=
    (show (z : ℝ) ≤ ⌊anchor * n⌋₊ by exact_mod_cast hzT).trans
      (Nat.floor_le (mul_nonneg (by norm_num [anchor]) (Nat.cast_nonneg n)))
  have hHn := mul_le_mul_of_nonneg_right hfit (Nat.cast_nonneg (α := ℝ) n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  norm_num [anchor] at hhi hlow
  linarith only [hhi, hlow, hHn, hn']

private theorem orderEight_fine_labels (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ∀ z : ZMod 8, z ∈ ({0, r, s, 4} : Finset (ZMod 8)) ∨ 4 - z ∈ ({2, 6, r, s} : Finset (ZMod 8)) := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ∀ z : ZMod 8, z ∈ ({0, r, s, 4} : Finset (ZMod 8)) ∨ 4 - z ∈ ({2, 6, r, s} : Finset (ZMod 8)) := by
    decide +kernel
  exact h r s hr hs hne hcomp

/-- A label-four member avoids the complements of the fine zero lifts. Those
lifts leave at most `e / 16` lifts of label four, so the members from `V`
pack at step sixteen. -/
private theorem fine_label_four_count {S : AddSubmonoid ℕ} {n V : ℕ} (hn : 0 < n) (hom : n ∉ S)
    (hbn : (n : ZMod 8) = 4) (hzero : EightFineZero S n)
    (hlate : ∀ z ∈ labelMembers S ⌊anchor * n⌋₊ 8 4, V ≤ z) :
    (16 : ℝ) * (labelMembers S ⌊anchor * n⌋₊ 8 4).card ≤
      ⌊anchor * n⌋₊ - ((min V ⌊anchor * n⌋₊ : ℕ) : ℝ) + 64 := by
  classical
  obtain ⟨e, F, he, he8, he64, heF, hF8, htail⟩ := hzero
  have : NeZero e := ⟨he.ne'⟩
  let T := ⌊anchor * n⌋₊
  let M := labelMembers S T 8 4
  let L := M.image (fun z : ℕ => (z : ZMod e))
  have hL (q : ZMod e) (hq : q ∈ L) : (n : ZMod e) - q ∉ F := by
    intro hF
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨-, hzT⟩, hzS, -⟩ := mem_labelMembers.mp hz
    refine omit_prefix_of_tail hn hom (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) hzT hzS rfl
      fun w hw hwr => htail w ?_ (by rw [hwr]; exact hF)
    exact_mod_cast (show (2 : ℝ) * n ≤ 5 * w by linarith only [hw])
  let E := F ∪ L.image (fun q => (n : ZMod e) - q)
  let ψ := (ZMod.castHom he8 (ZMod 8)).toAddMonoidHom
  have hE : E.image ψ ⊆ {0} := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Finset.mem_singleton.mpr (hF8 q hq)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      have hz4 := (mem_labelMembers.mp hz).2.2
      refine Finset.mem_singleton.mpr ?_
      change (ZMod.castHom he8 (ZMod 8)) ((n : ZMod e) - z) = 0
      rw [map_sub, map_natCast, map_natCast, hbn, hz4, sub_self]
  have hcard := card_mul_card_le_card_image_mul ψ (ZMod.castHom_surjective he8) E
  simp only [ZMod.card] at hcard
  have hEcard : E.card = F.card + L.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (sub_right_injective)]
    exact Finset.disjoint_left.mpr fun q hq hq' => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
      exact hL p hp hq
  have hL16 : 16 * L.card ≤ e := by
    have h1 := (Finset.card_le_card hE).trans_eq (Finset.card_singleton 0)
    have h2 := (hcard.trans (Nat.mul_le_mul_right e h1)).trans_eq (one_mul e)
    omega
  have hfiber (q : ZMod e) :
      (e : ℤ) * (M.filter fun z : ℕ => (z : ZMod e) = q).card ≤ T - min V T + e := by
    have h := mul_card_le_of_modEq (F := M.filter fun z : ℕ => (z : ZMod e) = q)
      (A := (min V T : ℕ)) (B := T) (e := e) (fun z hz => by
        obtain ⟨hzM, -⟩ := Finset.mem_filter.mp hz
        exact ⟨by exact_mod_cast (min_le_left _ _).trans (hlate z hzM),
          by exact_mod_cast (mem_labelMembers.mp hzM).1.2⟩)
      (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm))
    have hmin : ((min V T : ℕ) : ℤ) ≤ T := by exact_mod_cast min_le_right V T
    rwa [max_eq_right (by omega)] at h
  have hsum : M.card = ∑ q ∈ L, (M.filter fun z : ℕ => (z : ZMod e) = q).card :=
    Finset.card_eq_sum_card_fiberwise fun z hz => Finset.mem_image_of_mem _ hz
  have hmin : ((min V T : ℕ) : ℤ) ≤ T := by exact_mod_cast min_le_right V T
  have hM : (e : ℤ) * M.card ≤ L.card * (T - min V T + e) := by
    rw [hsum, Nat.cast_sum, Finset.mul_sum]
    exact (Finset.sum_le_sum fun q _ => hfiber q).trans_eq (by simp)
  have hL16' : (16 : ℤ) * L.card ≤ e := by exact_mod_cast hL16
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hgap : (0 : ℤ) ≤ T - min V T + e := by omega
  have h16 : (e : ℤ) * (16 * M.card) ≤ e * (T - min V T + e) := by
    nlinarith only [hM, hL16', hgap]
  have h := le_of_mul_le_mul_left h16 he'
  have he64' : (e : ℤ) ≤ 64 := by exact_mod_cast he64
  have h' : (16 : ℤ) * M.card ≤ T - min V T + 64 := by omega
  exact_mod_cast h'

/-- The fine zero tails leave at most half of the lifts of class four. The odd
floors control the score even when the larger sample is below the anchor. -/
theorem ActualOrderEightPair.profile_le_of_fine_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u : ℝ} (Q : ActualOrderEightPair U S u)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hu₀ : 1 / 5 ≤ u) (hu : u ≤ right) (hcard : Q.rightLabels.card = 3)
    (htails : ∀ᶠ n : ℕ in U, EightFineTails (S n) n Q.rightLabels u) : P anchor ≤ benchmark := by
  obtain ⟨r, s, hY, hne, hcomp, hr, hs⟩ := Q.exists_orderEight_support hclass hcard
  have hb := (Q.orderEight_labels hclass).1
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
  have h2u : 2 * (u + 1 / 1000) ≤ (301 / 500 : ℝ) := by
    norm_num [right] at hu ⊢
    linarith only [hu]
  have hu' : 0 ≤ 2 * (u + 1 / 1000) := by linarith only [hu₀]
  have hslot (z : ZMod 8) (hz : z = r ∨ z = s) : z ∈ Q.rightLabels ∧ (4 : ZMod 8) * z = 4 := by
    rcases hz with h | h <;> rw [h, hY] <;> simp [hr, hs]
  have hsupport : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊anchor * n⌋₊ → z ∈ S n →
      (z : ZMod 8) ∈ ({0, r, s, 4} : Finset (ZMod 8)) := by
    filter_upwards [hP.omits, hn, htails, hP.le_atTop (eventually_gt_atTop 0)] with n hom hbn ht hn₀ z hz₀ hzT hzS
    rcases orderEight_fine_labels r s hr hs hne hcomp (z : ZMod 8) with hgood | hbad
    · exact hgood
    have hres : (n : ZMod 8) - (z : ZMod 8) = 4 - z := by rw [hbn]
    have hsplit : (4 - (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8))) ∨
        (4 - (z : ZMod 8) = r ∨ 4 - (z : ZMod 8) = s) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hbad
    rcases hsplit with heven | hodd
    · exact (omit_prefix_of_tail hn₀ hom hu' h2u hzT hzS hres
        (fun w hw hwr => ht.even w hw (hwr.symm ▸ heven))).elim
    · have hp := hslot _ hodd
      have hnzero : 4 - (z : ZMod 8) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hp
        exact (by decide : (0 : ZMod 8) ≠ 4) hp.2
      exact (omit_prefix_of_tail hn₀ hom (by norm_num) (by norm_num) hzT hzS hres
        (fun w hw hwr => ht.odd w hw (hwr.symm ▸ hp.1) (hwr.symm ▸ hnzero))).elim
  have hfloor : ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ∈ S n → ((z : ZMod 8) = r ∨ (z : ZMod 8) = s) →
      (1 / 2 - u - 1 / 1000) * n ≤ z := by
    have hc : ∀ q : ZMod 8, (4 : ZMod 8) * q = 4 → (2 : ZMod 8) * q ∈ ({2, 6} : Finset (ZMod 8)) := by
      decide +kernel
    filter_upwards [hP.omits, hn, htails] with n hom hbn ht z hzS hzq
    have hp := (hslot _ hzq).2
    have hres : (n : ZMod 8) - (2 : ZMod 8) * (z : ZMod 8) = 2 * z := by
      rw [hbn, ← hp]
      ring
    have hlow := height_of_complement (k := 2) hom hu' hzS hres
      (fun w hw hwr => ht.even w hw (hwr.symm ▸ hc _ hp))
    norm_num at hlow
    linarith only [hlow]
  have hno : (4 : ZMod 8) ∉ Q.rightLabels := by
    have h := (Q.orderEight_labels hclass).2.2.2.2 0 Q.right_zero
    simpa only [sub_zero] using h
  apply orderEight_profile_le_of_labels hP hu₀ hu hr hs hn hsupport hfloor Q.larger_limit
  filter_upwards [hP.omits, hn, htails, Q.labels, hP.le_atTop (eventually_gt_atTop 0)] with n hom hbn ht hQ hn₀
  refine fine_label_four_count hn₀ hom hbn ht.zero fun z hz => ?_
  by_contra! hbad
  have hzM := mem_labelMembers.mp hz
  have hzP := natCast_mem_rowResidues (x := leastPositive (S n)) hzM.2.1 hbad.le
  have hrow : (z : ZMod 8) ∈ Q.rightLabels := by
    rw [← hQ.2.2.2]
    exact Finset.mem_image.mpr ⟨_, hzP, ZMod.cast_natCast hQ.1 z⟩
  exact hno (hzM.2.2 ▸ hrow)

end Erdos361.Row20
