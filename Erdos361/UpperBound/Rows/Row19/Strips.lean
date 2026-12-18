module

public import Erdos361.UpperBound.Rows.Row19.PrimeRanks
public import Erdos361.UpperBound.Rows.Row19.SmallEnvelope
public import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.Certificates.T4Order16.Cover
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The initial strip and the paired cap of the low-scale row 19 range

For `a ≤ 1/27`, the initial strip estimate bounds the window mass by `a/16` up to
`η = (1 + a)/4 - s`, and the pair estimate bounds the paired window masses at `t` and
`(1 + a)/4 - t` by `8a/27` on `[η, (1 + a)/8]`. Both come from the exceptional-window
dichotomy: every exceptional quotient order is guarded by a conductor comparison, except order
16 for the pair estimate, which the literal exclusion rules out. -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row19

/-- A label tail persists at any later start. -/
theorem labelTail_mono {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {C C' : ℝ} (h : LabelTail l S e c C) (hC : C ≤ C') : LabelTail l S e c C' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz hzC
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzC)

/-- **Guards.** A zero-label tail through `1/4` at a guarded order caps the profile at `s` by
the ramp. -/
theorem profile_le_ramp_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (he : e ∈ lowGuards) (hC : C ≤ 1 / 4)
    (htail : LabelTail U S e 0 C) : P s ≤ ramp s := by
  have hC' : max 0 C ≤ 1 / 4 := max_le (by norm_num) hC
  obtain ⟨D, k, hD, hDC, hk, hbound⟩ := profile_le_of_conductor (s := s) hP h420
    (conductorOrder_of_mem he) (by linarith) (le_max_left 0 C) (by linarith)
    (labelTail_mono htail (le_max_right 0 C))
  have hramp := conductor_le_ramp he hk hs hs' hD (hDC.trans hC')
  have he0 : (0 : ℝ) < e := by
    simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact le_of_mul_le_mul_left (hbound.trans hramp) he0

/-- On multiples of `420` the reflection fixed points save at least one label. -/
theorem one_le_fixedPointCorrection {e n : ℕ} (hn : 420 ∣ n) :
    1 ≤ halfWordFixedPointCorrection e n := by
  have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hn)
  unfold halfWordFixedPointCorrection
  split_ifs <;> simp_all

/-- **Orders.** With seven copies of one cutoff, an allowed pair fits the cap `1/8` except
at orders 8, 9, 11, 13 and 31, where it leaves less than one fiber of holes. -/
theorem stripPair_cases {e k : ℕ} (h : HalfWordPair e 7 420 k) (hk : Even k) :
    8 * k ≤ e ∨ (8 * k ≤ e + 8 ∧ e ∈ ({8, 9, 11, 13, 31} : Finset ℕ)) := by
  obtain ⟨n, hd, hen, hk2, hb⟩ := h.bound
  have hf := one_le_fixedPointCorrection (e := e) hd
  obtain ⟨r, rfl⟩ := hk
  by_cases he : 34 ≤ e
  · left
    omega
  interval_cases e <;>
    first
    | (left; omega)
    | (right; exact ⟨by omega, by decide⟩)

/-- **Literal exclusion.** No allowed pair of rank five exists at order 16 for the doubled
half-word on multiples of `420`. -/
theorem not_halfWordPair_sixteen : ¬ HalfWordPair 16 2 420 5 := by
  rintro ⟨n, hd, hen, U, V, h0, hUV, hmiss, hlow, hup, hk⟩
  simp only [Fin.sum_univ_two] at hmiss hlow hup
  have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hd)
  simp only [halfWordFixedPointCorrection, show ¬ Odd 16 by decide, hev, ↓reduceIte] at hup
  have h7 : 7 ≤ ((U + U) + (V + V)).card := by omega
  have ht : (n : ZMod 16) = 4 ∨ (n : ZMod 16) = 8 ∨ (n : ZMod 16) = 12 := by
    have h4 : n % 16 = 4 ∨ n % 16 = 8 ∨ n % 16 = 12 := by omega
    rw [← ZMod.natCast_mod n 16]
    rcases h4 with h | h | h <;> simp [h]
  have hcard := Finset.card_le_card hUV
  have hV0 := hUV h0
  have hVe := Finset.insert_erase hV0
  have hVc := Finset.card_erase_add_one hV0
  have hUc := Finset.card_erase_add_one h0
  have hhit {X : Finset (ZMod 16)} (hX : (n : ZMod 16) ∉ X + X)
      (h : (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X) : False := by
    rcases ht with ht | ht | ht <;> rw [ht] at hX
    exacts [hX h.1, hX h.2.1, hX h.2.2]
  rcases (by omega : U.card = 1 ∨ U.card = 2) with hU | hU
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU
    rw [Finset.mem_singleton] at h0
    subst h0
    obtain ⟨p, q, r, -, -, -, hpqr⟩ := Finset.card_eq_three.mp (by omega : (V.erase 0).card = 3)
    rw [← hVe, hpqr] at h7 hup hmiss
    exact hhit hmiss (Certificates.T4Order16.shape1_hits p q r h7 hup)
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : (U.erase 0).card = 1)
    obtain ⟨q, r, -, hqr⟩ := Finset.card_eq_two.mp (by omega : (V.erase 0).card = 2)
    rw [← Finset.insert_erase h0, hp, ← hVe, hqr] at h7 hup hmiss
    exact hhit hmiss (Certificates.T4Order16.shape2_hits p q r h7 hup)

/-- **Orders.** With two copies of each cutoff, an allowed pair fits the cap `8/27` except
at orders 8, 9, 11, 13, 19 and 23, where it leaves less than one fiber of holes. -/
theorem pairedPair_cases {e k : ℕ} (h : HalfWordPair e 2 420 k) :
    27 * k ≤ 8 * e ∨ (27 * k ≤ 8 * e + 27 ∧ e ∈ ({8, 9, 11, 13, 19, 23} : Finset ℕ)) := by
  obtain ⟨n, hd, hen, hk2, hb⟩ := h.bound
  have hf := one_le_fixedPointCorrection (e := e) hd
  by_cases he : 27 ≤ e
  · left
    omega
  by_cases h16 : e = 16
  · subst h16
    rcases (by omega : k ≤ 4 ∨ k = 5) with hk | rfl
    · left
      omega
    · exact absurd h not_halfWordPair_sixteen
  interval_cases e <;>
    first
    | (left; omega)
    | (right; exact ⟨by omega, by decide⟩)

/-- Under the guards, the window mass is at most `a/16` up to `η` for `a ≤ 1/27`. -/
theorem windowMass_le_strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 1 / 27) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (ht : 0 ≤ t)
    (htη : t ≤ quarterBudget a - s)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False) :
    windowMass P a t ≤ a / 16 := by
  have hb := smallEnvelope_budgets hs hs' ha.le ha'
  unfold quarterBudget at hb htη
  have h := windowMass_pair_le_of_guards (m := 7) (C := 1 / 8) (E := {8, 9, 11, 13, 31}) hP ha
    h420 (by norm_num) ht le_rfl (by push_cast; linarith)
    (fun e k _ hpair heven => by
      rcases stripPair_cases hpair (heven rfl) with h | ⟨h, hE⟩
      · left
        have : (8 * k : ℝ) ≤ e := by exact_mod_cast h
        linarith
      · right
        have : (8 * k : ℝ) ≤ e + 8 := by exact_mod_cast h
        exact ⟨by linarith, hE⟩)
    (fun e he htail => hguard e (by
      simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      omega) _ (by linarith) htail)
  linarith

/-- Under the guards, the window masses at `t` and `(1 + a)/4 - t` are at most
`8a/27` together on `[η, (1 + a)/8]`. -/
theorem windowMass_le_paired {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 1 / 50) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (htη : quarterBudget a - s ≤ t)
    (htH : t ≤ quarterBudget a / 2)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (8 / 27) := by
  have hb := smallEnvelope_budgets hs hs' ha.le (ha'.trans (by norm_num))
  unfold quarterBudget at hb htη htH ⊢
  exact windowMass_pair_le_of_guards (m := 2) (E := {8, 9, 11, 13, 19, 23}) hP ha h420
    (by norm_num) (by linarith) (by linarith) (by push_cast; linarith)
    (fun e k _ hpair _ => by
      rcases pairedPair_cases hpair with h | ⟨h, hE⟩
      · left
        have : (27 * k : ℝ) ≤ 8 * e := by exact_mod_cast h
        linarith
      · right
        have : (27 * k : ℝ) ≤ 8 * e + 27 := by exact_mod_cast h
        exact ⟨by linarith, hE⟩)
    (fun e he htail => hguard e (by
      simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      omega) _ (by linarith) htail)

end Erdos361.Row19
