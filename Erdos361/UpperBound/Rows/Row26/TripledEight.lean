module

public import Erdos361.UpperBound.Rows.Row26.Basic
public import Erdos361.UpperBound.Rows.Row26.TripledEightTails
public import Erdos361.UpperBound.Rows.Row26.TripledPair

import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row 26: the order-eight tripled pair

The target is four modulo eight. With a zero tail from the pair sum,
the missing pairs leave zero and two odd labels, whose early parts are charged against zero by
their fourfold reflection: `8P(s) ≤ 3s - 1/2`. The doubled larger support leaves the same three
labels with odd widths at most `s - 1/4`: again `3s - 1/2`. In the thin branch, label four
survives above the larger cutoff `u` at half density, and the odd floors `1/2 - u` give
`8P(s) ≤ s + (s - u)/2 + 2 min(s - 1/4, s + u - 1/2) ≤ 7s/2 - 5/8`. Both bounds are at most
`8 R13(s)` on `[133/440, 11/36]`; the second meets it at `11/36`. The shifted charge
(`Row20.shifted_reflection_charge`) accounts for the zero tail.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared A15

/-- A tail in the complement of a multiple bounds the multiple from below. -/
private theorem lt_of_complement_tail {S : AddSubmonoid ℕ} {n z k H d : ℕ} {p : ZMod d → Prop}
    (hom : n ∉ S) (hz : z ∈ S) (hres : p ((n : ZMod d) - (k : ZMod d) * z))
    (htail : ∀ w : ℕ, H ≤ w → p (w : ZMod d) → w ∈ S) : n < k * z + H := by
  by_contra! hle
  have hkz : k * z ≤ n := by omega
  have hw := htail (n - k * z) (by omega) (by rwa [Nat.cast_sub hkz, Nat.cast_mul])
  have hkz' : k * z ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hz k
  exact hom (by simpa [Nat.add_sub_of_le hkz] using S.add_mem hkz' hw)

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

/-- The zero-tail count at the cutoff `T`: zero and the two odd labels left by the missing
pairs, with the odd parts below `L = ⌊n/4⌋` charged against zero by the fourfold reflection. -/
private theorem zero_count {S : AddSubmonoid ℕ} {n p T L H : ℕ} (hom : n ∉ S)
    (hb : (n : ZMod 8) = 4) (hp : 0 < p) (hpS : p ∈ S) (hpR : (p : ZMod 8) = 0) (hLT : L ≤ T)
    (hL : 4 * L ≤ n) (hpair : 2 * T + H ≤ n) (hspan : 4 * L + 2 * p + H ≤ n + 2 * T)
    (htail : ∀ z : ℕ, H ≤ z → (z : ZMod 8) = 0 → z ∈ S) :
    (8 : ℤ) * semigroupPrefixCard S T ≤ 3 * (T : ℤ) - 2 * L + 32 := by
  classical
  let D := rowResidues S 8 T
  have hmiss : (4 : ZMod 8) ∉ D + D := by
    intro h
    obtain ⟨r, hr, s, hs, hrs⟩ := Finset.mem_add.mp h
    obtain ⟨x, hxS, hxT, hxr⟩ := Row20.exists_row_member hr
    obtain ⟨y, hyS, hyT, hys⟩ := Row20.exists_row_member hs
    have hmin := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w = 0) hom (S.add_mem hxS hyS)
      (show (n : ZMod 8) - ((1 : ℕ) : ZMod 8) * ((x + y : ℕ) : ZMod 8) = 0 by
        rw [hb, Nat.cast_one, one_mul, Nat.cast_add, hxr, hys, hrs, sub_self]) htail
    omega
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
    have h := Row20.shifted_reflection_charge hom (Nat.zero_le T) hp hpS hpR (by decide : 1 ≤ 2)
      (by decide : 2 ≤ 4) hh hA hR (fun z hz => by have := (mem_labelMembers.mp hz).1.2; omega)
      (fun x hx z hz => by
        have hz' := (mem_labelMembers.mp hz).1.2
        have hx' := lt_of_complement_tail (k := 4) (p := fun w : ZMod 8 => w = 0) hom (hA x hx).1
          (show (n : ZMod 8) - ((4 : ℕ) : ZMod 8) * (x : ZMod 8) = 0 by
            rw [hb, (hA x hx).2, Nat.cast_ofNat, hq, sub_self]) htail
        omega)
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
  linarith only [hcount', hcharge r hr, hcharge s hs, hpack r, hpack s]

/-- **Zero tail.** A step-eight zero tail from `H` with `2⌊sn⌋ + H ≤ n` and
`4⌊n/4⌋ + 2x + H ≤ n + 2⌊sn⌋` bounds the profile at `s ≥ 1/4` by `(3s - 1/2)/8`. -/
theorem profile_le_of_zeroTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hs : 1 / 4 ≤ s)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hmod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 8) = 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {H : ℕ → ℕ}
    (hH : ∀ᶠ n : ℕ in U, 2 * ⌊s * n⌋₊ + H n ≤ n ∧
      4 * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * leastPositive (S n) + H n ≤ n + 2 * ⌊s * n⌋₊)
    (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, H n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) :
    8 * P s ≤ 3 * s - 1 / 2 := by
  let T (n : ℕ) := ⌊s * n⌋₊
  let L (n : ℕ) := ⌊(1 / 4 : ℝ) * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 4)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (32 : ℝ)).mono_left hP.le_atTop
  have hscore := le_of_tendsto_of_tendsto ((hP.tendsto s).const_mul 8)
    (((hT.const_mul 3).sub (hL.const_mul 2)).add hε) (by
      filter_upwards [hP.omits, hmin, hmod, hb, hH, htail] with n hom hp hm hbn hHn ht
      have hLT : L n ≤ T n :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
      have hL4 : 4 * L n ≤ n := by
        have h := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Nat.cast_nonneg (α := ℝ) n))
        exact_mod_cast (show (4 : ℝ) * L n ≤ n by linarith only [h])
      have h := zero_count hom hbn hp (Row2.leastPositive_mem hp) hm hLT hL4 hHn.1 hHn.2 ht
      change (8 : ℤ) * semigroupPrefixCard (S n) (T n) ≤ 3 * (T n : ℤ) - 2 * L n + 32 at h
      have h' : (8 : ℝ) * semigroupPrefixCard (S n) (T n) ≤ 3 * (T n : ℝ) - 2 * L n + 32 := by
        exact_mod_cast h
      simpa only [prefixDensity, mul_div_assoc, add_div, sub_div] using
        div_le_div_of_nonneg_right h' (Nat.cast_nonneg n))
  linarith only [hscore]

/-- An odd label whose double reaches a tail from `2V` has width at most `s - 1/4` through `s`,
by fourfold symmetry. -/
private theorem oddMass_le_symmetric {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hs : 1 / 4 ≤ s) (hus : u ≤ s) {q : ZMod 8}
    (hq : (4 : ZMod 8) * q = 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hfloor : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = q → n < 2 * z + 2 * V n) {μ : ℝ}
    (hμ : Tendsto (fun n => ((labelMembers (S n) ⌊s * n⌋₊ 8 q).card : ℝ) / n) U (𝓝 μ)) :
    8 * μ ≤ s - 1 / 4 := by
  have hθ : Tendsto (fun n : ℕ => |(V n : ℝ) - u * n| / n) U (𝓝 0) := by
    have h := (hV.sub_const u).abs
    rw [sub_self, abs_zero] at h
    refine h.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [show (V n : ℝ) / n - u = ((V n : ℝ) - u * n) / n by field_simp, abs_div, abs_of_pos hn₀']
  have h := T6.labelWidth_le_radius (by decide : 0 < 8) (by decide : 2 ≤ 4) q (ρ := s - 1 / 4)
    (by linarith) (θ := fun n => |(V n : ℝ) - u * n|) hP.le_atTop hP.omits
    (hn.mono fun _ h => by simpa [h] using hq) (by
      filter_upwards [hfloor] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hlo : (n : ℝ) < 2 * z + 2 * V n := by exact_mod_cast hf z hzS hzr
      have hhi : (z : ℝ) ≤ s * n := (show (z : ℝ) ≤ ⌊s * n⌋₊ by exact_mod_cast hzT).trans
        (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
      have hθn := le_abs_self ((V n : ℝ) - u * n)
      have hab := abs_nonneg ((V n : ℝ) - u * n)
      have hun := mul_le_mul_of_nonneg_right hus (Nat.cast_nonneg (α := ℝ) n)
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> push_cast <;> linarith only [hlo, hhi, hθn, hab, hun]) hθ hμ
  push_cast at h
  linarith only [h]

/-- An odd label whose double reaches a tail from `2V` starts by `n/2 - V`, so its width through
`s` is at most `s + u - 1/2`. -/
private theorem oddMass_le_packed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hu : 1 / 2 - u < s) (hu' : u < 1 / 2)
    {q : ZMod 8} {V : ℕ → ℕ} (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hfloor : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = q → n < 2 * z + 2 * V n) {μ : ℝ}
    (hμ : Tendsto (fun n => ((labelMembers (S n) ⌊s * n⌋₊ 8 q).card : ℝ) / n) U (𝓝 μ)) :
    8 * μ ≤ s + u - 1 / 2 := by
  let h2 (n : ℕ) := ⌊(1 / 2 : ℝ) * n⌋₊
  have hhalf : Tendsto (fun n => (h2 n : ℝ) / n) U (𝓝 (1 / 2)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hpos := hP.le_atTop (eventually_gt_atTop 0)
  have hVh : ∀ᶠ n : ℕ in U, V n ≤ h2 n := by
    filter_upwards [hV.eventually_lt hhalf hu', hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn₀').mp h).le
  have hf : Tendsto (fun n => ((h2 n - V n : ℕ) : ℝ) / n) U (𝓝 (1 / 2 - u)) := by
    refine (hhalf.sub hV).congr' ?_
    filter_upwards [hVh] with n h
    rw [Nat.cast_sub h, sub_div]
  have hfT : ∀ᶠ n : ℕ in U, h2 n - V n ≤ ⌊s * n⌋₊ := by
    filter_upwards [hf.eventually_lt hT hu, hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn₀').mp h).le
  have h := Row20.packedLabelMass_at hs hP.le_atTop hf hμ (by
    filter_upwards [hfloor, hfT] with n hfl hfTn
    refine ⟨hfTn, fun z hz => ?_⟩
    obtain ⟨-, hzS, hzr⟩ := mem_labelMembers.mp hz
    have hlt : (n : ℝ) < 2 * z + 2 * V n := by exact_mod_cast hfl z hzS hzr
    have hh : (h2 n : ℝ) ≤ 1 / 2 * n := Nat.floor_le (by positivity)
    have hle : h2 n ≤ z + V n := by exact_mod_cast (show (h2 n : ℝ) ≤ z + V n by linarith only [hlt, hh])
    omega)
  push_cast at h
  linarith only [h]

private theorem orderEight_double_labels (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    let Y : Finset (ZMod 8) := {0, r, s}
    (∀ z : ZMod 8, (4 - z ∉ Y + Y) ↔ z ∈ Y) ∧ (4 : ZMod 8) ∉ Y := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      let Y : Finset (ZMod 8) := {0, r, s}
      (∀ z : ZMod 8, (4 - z ∉ Y + Y) ↔ z ∈ Y) ∧ (4 : ZMod 8) ∉ Y := by decide +kernel
  exact h r s hr hs hne hcomp

/-- **Doubled tails.** Tails of the doubled larger support `{0, r, q}` from `2V` confine the
prefix through `s` to zero and the two odd labels, whose doubles reach those tails. -/
theorem profile_le_of_doubleTails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hs : 1 / 4 ≤ s) (hus : u ≤ s)
    {r q : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hq : (4 : ZMod 8) * q = 4) (hne : r ≠ q)
    (hcomp : r + q ≠ 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hgap : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + 2 * V n ≤ n)
    (htails : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 2 * V n ≤ z →
      (z : ZMod 8) ∈ ({0, r, q} : Finset (ZMod 8)) + {0, r, q} → z ∈ S n) :
    8 * P s ≤ 3 * s - 1 / 2 := by
  let Y : Finset (ZMod 8) := {0, r, q}
  have hY := orderEight_double_labels r q hr hq hne hcomp
  have hs₀ : (0 : ℝ) ≤ s := by linarith
  have hsupport : ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ≤ ⌊s * n⌋₊ → z ∈ S n → (z : ZMod 8) ∈ Y := by
    filter_upwards [hP.omits, hn, htails, hgap] with n hom hbn ht hg z hzT hzS
    refine (hY.1 _).mp fun hbad => ?_
    have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w ∈ Y + Y) hom hzS
      (show (n : ZMod 8) - ((1 : ℕ) : ZMod 8) * (z : ZMod 8) ∈ Y + Y by
        rw [hbn, Nat.cast_one, one_mul]
        exact hbad) ht
    omega
  have hfloor {v : ZMod 8} (hvY : v ∈ Y) (hv : (4 : ZMod 8) * v = 4) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = v → n < 2 * z + 2 * V n := by
    filter_upwards [hP.omits, hn, htails] with n hom hbn ht z hzS hzv
    exact lt_of_complement_tail (k := 2) (p := fun w : ZMod 8 => w ∈ Y + Y) hom hzS
      (show (n : ZMod 8) - ((2 : ℕ) : ZMod 8) * (z : ZMod 8) ∈ Y + Y by
        rw [hbn, hzv, Nat.cast_ofNat, ← hv, show (4 : ZMod 8) * v - 2 * v = v + v by ring]
        exact Finset.mem_add.mpr ⟨v, hvY, v, hvY, rfl⟩) ht
  obtain ⟨μ₀, h₀⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀ (0 : ZMod 8)
  obtain ⟨μr, hMr⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀ r
  obtain ⟨μq, hMq⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀ q
  have h₄ : Tendsto (fun n => ((labelMembers (S n) ⌊s * n⌋₊ 8 4).card : ℝ) / n) U (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsupport] with n h
    have hempty : labelMembers (S n) ⌊s * n⌋₊ 8 4 = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hbad := h z hzT hzS
      rw [hzr] at hbad
      exact hY.2 hbad
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have htotal := Row20.labelMass_sum_at hP h₀ hMr hMq h₄ (hsupport.mono fun _ h z _ hzT hzS =>
    (show Y ⊆ ({0, r, q, 4} : Finset (ZMod 8)) by simp [Y, Finset.insert_subset_iff]) (h z hzT hzS))
  have hz := Row20.packedLabelMass_at (f := fun _ => 0) (L := 0) hs₀ hP.le_atTop
    (by simpa only [Nat.cast_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
    h₀ (Eventually.of_forall fun _ => ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩)
  have hR := oddMass_le_symmetric hP hs hus hr hn hV (hfloor (by simp [Y]) hr) hMr
  have hQ := oddMass_le_symmetric hP hs hus hq hn hV (hfloor (by simp [Y]) hq) hMq
  push_cast at hz
  linarith only [htotal, hz, hR, hQ]

private theorem orderEight_fine_labels (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ∀ z : ZMod 8, z ∈ ({0, r, s, 4} : Finset (ZMod 8)) ∨ 4 - z ∈ ({2, 6, r, s} : Finset (ZMod 8)) := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ∀ z : ZMod 8, z ∈ ({0, r, s, 4} : Finset (ZMod 8)) ∨ 4 - z ∈ ({2, 6, r, s} : Finset (ZMod 8)) := by
    decide +kernel
  exact h r s hr hs hne hcomp

/-- Fine zero tails with a uniform bound on the modulus. -/
def FineZeroAt (S : AddSubmonoid ℕ) (n cap : ℕ) : Prop :=
  ∃ e : ℕ, ∃ F : Finset (ZMod e), 0 < e ∧ 8 ∣ e ∧ e ≤ cap ∧ e ≤ 16 * F.card ∧
    (∀ q ∈ F, (q.cast : ZMod 8) = 0) ∧ ∀ z : ℕ, 2 * n ≤ 5 * z → (z : ZMod e) ∈ F → z ∈ S

/-- The thin branch with a uniform bound for its fine zero tails. -/
structure ThinTailsAt (S : AddSubmonoid ℕ) (n T V cap : ℕ) (r s : ZMod 8) : Prop where
  odd : ∀ z : ℕ, T + V ≤ z → ((z : ZMod 8) = r ∨ (z : ZMod 8) = s) → z ∈ S
  even : ∀ z : ℕ, 2 * V ≤ z → (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8)) → z ∈ S
  zero : FineZeroAt S n cap
  height : n < T + 4 * V

/-- A label-four member through `T ≤ 3n/5` avoids the complements of the fine zero lifts.
Those lifts leave at most `e/16` lifts of label four, so the members from `V` pack at step
sixteen. -/
private theorem label_four_count {S : AddSubmonoid ℕ} {n T V cap : ℕ} (hom : n ∉ S)
    (hbn : (n : ZMod 8) = 4) (hT : 5 * T ≤ 3 * n) (hzero : FineZeroAt S n cap)
    (hlate : ∀ z ∈ labelMembers S T 8 4, V ≤ z) :
    (16 : ℝ) * (labelMembers S T 8 4).card ≤ T - ((min V T : ℕ) : ℝ) + cap := by
  classical
  obtain ⟨e, F, he, he8, hecap, heF, hF8, htail⟩ := hzero
  have : NeZero e := ⟨he.ne'⟩
  let M := labelMembers S T 8 4
  let L := M.image (fun z : ℕ => (z : ZMod e))
  have hL (q : ZMod e) (hq : q ∈ L) : (n : ZMod e) - q ∉ F := by
    intro hF
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨-, hzT⟩, hzS, -⟩ := mem_labelMembers.mp hz
    have hzn : z ≤ n := by omega
    have hw := htail (n - z) (by omega) (by rwa [Nat.cast_sub hzn])
    exact hom (by simpa [Nat.add_sub_of_le hzn] using S.add_mem hzS hw)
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
  have hecap' : (e : ℤ) ≤ cap := by exact_mod_cast hecap
  have h' : (16 : ℤ) * M.card ≤ T - min V T + cap := by omega
  exact_mod_cast h'

/-- **Thin tails.** The odd tails exclude the other two odds, the even tails exclude labels
`2, 6` and give the odd floors `n/2 - V`, and the fine zero tails leave at most half of label
four above `V`. With `1/5 ≤ u ≤ s`, the score is at most `(7s/2 - 5/8)/8`. -/
theorem profile_le_of_thinTailsAt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} {cap : ℕ} (hP : StandingProfile U S P a) (hs₀ : 3 / 10 < s) (hs₁ : s < 1 / 2) (hus : u ≤ s)
    (hu₀ : 1 / 5 ≤ u) {r q : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hq : (4 : ZMod 8) * q = 4)
    (hne : r ≠ q) (hcomp : r + q ≠ 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {T V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hgap : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + (T n + V n) ≤ n ∧ ⌊s * n⌋₊ + 2 * V n ≤ n ∧
      5 * ⌊s * n⌋₊ ≤ 3 * n)
    (htails : ∀ᶠ n : ℕ in U, ThinTailsAt (S n) n (T n) (V n) cap r q)
    (hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, V n ≤ z) :
    8 * P s ≤ 7 * s / 2 - 5 / 8 := by
  have hs₀' : (0 : ℝ) ≤ s := by linarith
  have hsupport : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊s * n⌋₊ → z ∈ S n →
      (z : ZMod 8) ∈ ({0, r, q, 4} : Finset (ZMod 8)) := by
    filter_upwards [hP.omits, hn, htails, hgap] with n hom hbn ht hg z _ hzT hzS
    rcases orderEight_fine_labels r q hr hq hne hcomp (z : ZMod 8) with hgood | hbad
    · exact hgood
    have hres : (n : ZMod 8) - ((1 : ℕ) : ZMod 8) * (z : ZMod 8) = 4 - z := by
      rw [hbn, Nat.cast_one, one_mul]
    have hsplit : (4 - (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8))) ∨
        (4 - (z : ZMod 8) = r ∨ 4 - (z : ZMod 8) = q) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hbad
    rcases hsplit with heven | hodd
    · have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w ∈ ({2, 6} : Finset (ZMod 8)))
        hom hzS (hres ▸ heven) ht.even
      omega
    · have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w = r ∨ w = q)
        hom hzS (hres ▸ hodd) ht.odd
      omega
  have hfloor {v : ZMod 8} (hv : (4 : ZMod 8) * v = 4) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = v → n < 2 * z + 2 * V n := by
    have hc : ∀ q : ZMod 8, (4 : ZMod 8) * q = 4 → (2 : ZMod 8) * q ∈ ({2, 6} : Finset (ZMod 8)) := by
      decide +kernel
    filter_upwards [hP.omits, hn, htails] with n hom hbn ht z hzS hzv
    exact lt_of_complement_tail (k := 2) (p := fun w : ZMod 8 => w ∈ ({2, 6} : Finset (ZMod 8)))
      hom hzS (show (n : ZMod 8) - ((2 : ℕ) : ZMod 8) * (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8)) by
        rw [hbn, hzv, Nat.cast_ofNat, ← hv, show (4 : ZMod 8) * v - 2 * v = 2 * v by ring]
        exact hc v hv) ht.even
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs₀'))
  obtain ⟨μ₀, h₀⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' (0 : ZMod 8)
  obtain ⟨μr, hMr⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' r
  obtain ⟨μq, hMq⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' q
  obtain ⟨μ₄, hM₄⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' (4 : ZMod 8)
  have hmin : Tendsto (fun n => ((min (V n) ⌊s * n⌋₊ : ℕ) : ℝ) / n) U (𝓝 (min u s)) := by
    refine (hV.min hT).congr' (Eventually.of_forall fun n => ?_)
    change min ((V n : ℝ) / n) ((⌊s * n⌋₊ : ℝ) / n) = ((min (V n) ⌊s * n⌋₊ : ℕ) : ℝ) / n
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (cap : ℝ)).mono_left hP.le_atTop
  have hcap₄ : 16 * μ₄ ≤ s - u := by
    have h := le_of_tendsto_of_tendsto (hM₄.const_mul 16) ((hT.sub hmin).add hε) (by
      filter_upwards [hP.omits, hn, htails, hgap, hlate] with n hom hbn ht hg hl
      have h := label_four_count hom hbn hg.2.2 ht.zero hl
      simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n))
    rw [min_eq_left hus] at h
    linarith only [h]
  have htotal := Row20.labelMass_sum_at hP h₀ hMr hMq hM₄ hsupport
  have hz := Row20.packedLabelMass_at (f := fun _ => 0) (L := 0) hs₀' hP.le_atTop
    (by simpa only [Nat.cast_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
    h₀ (Eventually.of_forall fun _ => ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩)
  push_cast at hz
  by_cases hu4 : 1 / 4 ≤ u
  · have hR := oddMass_le_symmetric hP (by linarith) hus hr hn hV (hfloor hr) hMr
    have hQ := oddMass_le_symmetric hP (by linarith) hus hq hn hV (hfloor hq) hMq
    linarith only [htotal, hz, hR, hQ, hcap₄, hu4]
  · have hR := oddMass_le_packed hP hs₀' (by linarith) (by linarith) hV (hfloor hr) hMr
    have hQ := oddMass_le_packed hP hs₀' (by linarith) (by linarith) hV (hfloor hq) hMq
    linarith only [htotal, hz, hR, hQ, hcap₄, lt_of_not_ge hu4]


/-- The original thin-tail comparison uses a fine modulus at most `64`. -/
theorem profile_le_of_thinTails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hs₀ : 3 / 10 < s) (hs₁ : s < 1 / 2) (hus : u ≤ s)
    (hu₀ : 1 / 5 ≤ u) {r q : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hq : (4 : ZMod 8) * q = 4)
    (hne : r ≠ q) (hcomp : r + q ≠ 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {T V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hgap : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + (T n + V n) ≤ n ∧ ⌊s * n⌋₊ + 2 * V n ≤ n ∧
      5 * ⌊s * n⌋₊ ≤ 3 * n)
    (htails : ∀ᶠ n : ℕ in U, ThinTails (S n) n (T n) (V n) r q)
    (hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, V n ≤ z) :
    8 * P s ≤ 7 * s / 2 - 5 / 8 :=
  profile_le_of_thinTailsAt (cap := 64) hP hs₀ hs₁ hus hu₀ hr hq hne hcomp hn hV hgap
    (htails.mono fun _ h => ⟨h.odd, h.even, h.zero, h.height⟩) hlate

/-- An order-eight tripled pair is Row 20's order-eight pair at the lower rate `179/500`. -/
def TripledPair.orderEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ}
    (Q : TripledPair U S P a t u 8) : Row20.ActualOrderEightPair U S u :=
  ⟨Q.smaller, Q.larger, Q.target, Q.leftLabels, Q.rightLabels, Q.left_zero, Q.right_zero, Q.omits,
    Q.aperiodic, by have := Q.slot_excess; omega, Q.larger_limit, Q.labels, Q.budget,
    Q.finite_excess.mono fun _ h => (mul_le_mul_of_nonneg_right
      (by norm_num : (179 / 500 : ℝ) ≤ 48 / 133) (Nat.cast_nonneg _)).trans_lt h⟩

/-- An actual order-eight pair through `u ≤ s` bounds the prefix score on
`3/10 < s ≤ 43/140`, at scales up to `1/25`. -/
theorem profile_le_of_orderEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (Q : Row20.ActualOrderEightPair U S u) (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx₀ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : a ≤ 1 / 25) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 43 / 140) (hu : u ≤ s) :
    8 * P s ≤ 7 * s / 2 - 5 / 8 := by
  obtain ⟨hb, hX, hcard, -, hcomp4⟩ := Q.orderEight_labels h420
  let x (n : ℕ) := leastPositive (S n)
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
  have hmod : ∀ᶠ n : ℕ in U, (x n : ZMod 8) = 0 :=
    Q.labels.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1
  have hpos := hP.le_atTop (eventually_ge_atTop 100)
  have hxU : ∀ᶠ n : ℕ in U, 500 * x n ≤ 21 * n := by
    filter_upwards [hP.scale.eventually (gt_mem_nhds (ha.trans_lt (by norm_num : (1 / 25 : ℝ) < 21 / 500))),
      hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' := (div_lt_iff₀ hn₀').mp h
    exact_mod_cast (show (500 : ℝ) * x n ≤ 21 * n by linarith only [h'])
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hlarge : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + 2 * Q.larger n ≤ n := by
    have h := (hT.add (Q.larger_limit.const_mul 2)).eventually
      (gt_mem_nhds (show s + 2 * u < 1 by linarith))
    filter_upwards [h, hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' : ((⌊s * n⌋₊ + 2 * Q.larger n : ℕ) : ℝ) / n < 1 := by
      push_cast
      rwa [add_div, mul_div_assoc]
    exact_mod_cast ((div_lt_one hn₀').mp h').le
  have hgap : ∀ᶠ n : ℕ in U, 2 * ⌊s * n⌋₊ + (Q.smaller n + Q.larger n) ≤ n ∧
      4 * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (Q.smaller n + Q.larger n) ≤ n + 2 * ⌊s * n⌋₊ ∧
      5 * ⌊s * n⌋₊ ≤ 3 * n := by
    filter_upwards [Q.budget, hxU, hpos] with n hbu hxn hn₀
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTn := Nat.floor_le (mul_nonneg (by linarith : (0 : ℝ) ≤ s) (Nat.cast_nonneg (α := ℝ) n))
    have hTn' := Nat.lt_floor_add_one (s * n)
    have hLn := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Nat.cast_nonneg (α := ℝ) n))
    have hbu' : (3 : ℝ) * (Q.smaller n + Q.larger n) + 1 ≤ n + x n := by exact_mod_cast hbu.2
    have hxn' : (500 : ℝ) * x n ≤ 21 * n := by exact_mod_cast hxn
    have hsn := mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg (α := ℝ) n)
    have hsn' := mul_le_mul_of_nonneg_right hs₀.le (Nat.cast_nonneg (α := ℝ) n)
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (show (2 : ℝ) * ⌊s * n⌋₊ + (Q.smaller n + Q.larger n) ≤ n by
        linarith only [hTn, hbu', hxn', hsn, hn'])
    · exact_mod_cast (show (4 : ℝ) * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (Q.smaller n + Q.larger n) ≤
          n + 2 * ⌊s * n⌋₊ by linarith only [hTn', hLn, hbu', hxn', hsn', hn'])
    · exact_mod_cast (show (5 : ℝ) * ⌊s * n⌋₊ ≤ 3 * n by linarith only [hTn, hsn, hn'])
  have hzero (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, Q.smaller n + Q.larger n ≤ z →
      (z : ZMod 8) = 0 → z ∈ S n) : 8 * P s ≤ 7 * s / 2 - 5 / 8 := by
    have h := profile_le_of_zeroTail hP (by linarith) hx₀ hmod hn (hgap.mono fun _ h => ⟨h.1, h.2.1⟩)
      htail
    linarith only [h, hs₀]
  rcases hcard with h2 | h3
  · apply hzero
    filter_upwards [hx₀, Q.labels, Q.budget, Q.finite_excess] with n hp hQ hbu hex
    exact three_slots_zero_tail (Row2.leastPositive_mem hp) hp hQ.1 hbu.1 (hQ.2.2.1.trans hX)
      hQ.2.2.2 h2 hex
  obtain ⟨r, q, hY, hne, hcomp, hr, hq⟩ := Q.exists_orderEight_support h420 h3
  have hcases : ∀ᶠ n : ℕ in U,
      (∀ z : ℕ, Q.smaller n + Q.larger n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) ∨
      (∀ z : ℕ, 2 * Q.larger n ≤ z → (z : ZMod 8) ∈ ({0, r, q} : Finset (ZMod 8)) + {0, r, q} →
        z ∈ S n) ∨ ThinTails (S n) n (Q.smaller n) (Q.larger n) r q := by
    filter_upwards [hP.omits, hx₀, hxU, hn, Q.labels, Q.budget, Q.finite_excess] with
      n hom hp hpU hbn hQ hbu hex
    have hpS := Row2.leastPositive_mem hp
    have hXn := hQ.2.2.1.trans hX
    rcases four_slots_tails hom hpS hp hQ.1 hbn hbu.1 hXn (hQ.2.2.2.trans hY) hne hr hq
      hex with h | h | thin
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (thinTails_of_thinZero thin hpS hp hQ.1 hpU hbu.2 hXn hr hq hne hcomp))
  rcases Ultrafilter.eventually_or.mp hcases with hzero' | hother
  · exact hzero hzero'
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hthin
  · have h := profile_le_of_doubleTails hP (by linarith) hu hr hq hne hcomp hn Q.larger_limit hlarge
      hdouble
    linarith only [h, hs₀]
  have hu₀ : (1 / 5 : ℝ) ≤ u := by
    apply ge_of_tendsto Q.larger_limit
    filter_upwards [hthin, Q.budget, hP.le_atTop (eventually_gt_atTop 0)] with n h hb' hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hle : (n : ℝ) ≤ 5 * Q.larger n := by
      exact_mod_cast (show n ≤ 5 * Q.larger n by have := h.height; omega)
    exact (le_div_iff₀ hn₀').mpr (by linarith only [hle])
  have hno : (4 : ZMod 8) ∉ Q.rightLabels := by
    have h := hcomp4 0 Q.right_zero
    rw [sub_zero] at h
    exact h
  have hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, Q.larger n ≤ z := by
    filter_upwards [Q.labels] with n hQ z hz
    by_contra! hbad
    have hzM := mem_labelMembers.mp hz
    have hzP := natCast_mem_rowResidues (x := x n) hzM.2.1 hbad.le
    have hrow : (z : ZMod 8) ∈ Q.rightLabels := by
      rw [← hQ.2.2.2]
      exact Finset.mem_image.mpr ⟨_, hzP, ZMod.cast_natCast hQ.1 z⟩
    exact hno (hzM.2.2 ▸ hrow)
  exact profile_le_of_thinTails hP hs₀ (by linarith) hu hu₀ hr hq hne hcomp hn
    Q.larger_limit (by
      filter_upwards [hgap, hlarge] with n hg hl
      exact ⟨by omega, hl, hg.2.2⟩) hthin hlate

/-- **Order eight**. An actual order-eight pair at a scale `a ≤ 1/25` with larger cutoff
`u ≤ s` gives `P(s) ≤ R13(s)` on `[133/440, 11/36]`. -/
theorem TripledPair.profile_le_of_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : TripledPair U S P a t u 8) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (ha : a ≤ 1 / 25) {s : ℝ}
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (hu : u ≤ s) : P s ≤ bound s := by
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ h => (by norm_num : 420 ∣ 4620).trans h.1
  have h := profile_le_of_orderEight Q.orderEight hP h420 (hclass.mono fun _ h => h.2)
    ha (by linarith) (by linarith) hu
  unfold bound
  linarith only [h, hs₁]

end Erdos361.Row26
