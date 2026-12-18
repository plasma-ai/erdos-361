module

public import Erdos361.UpperBound.Rows.Row3.TripledFacts
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the complete zero tail at order eight -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row3

open Shared A15

/-- A complete zero-class tail at height `153/440` gives the coarse order-eight bound. The
missing target rules out a one- or two-letter word of label four, and the fourfold words of
the remaining odd labels charge the zero-class holes. -/
theorem profile_le_of_eight_zero_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (htail : ProfileTail U S (1 : ZMod 8) 0 (153 / 440)) :
    P (67 / 220) ≤ 383 / 7040 := by
  have hu : IsUnit ((1 : ℕ) : ZMod 8) := by simpa only [Nat.cast_one] using isUnit_one
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) hP (by norm_num) (by norm_num) hu
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 8) * (n : ZMod 8) = 4 := by
    simpa only [Nat.cast_one, one_mul] using hb
  have htail' : ProfileTail U S ((1 : ℕ) : ZMod 8) 0 (153 / 440) := by
    simpa only [Nat.cast_one] using htail
  have hfloor {k q : ℕ} (hk : k ∈ E) (hq : q • (k : ZMod 8) = 4) :
      1 - 153 / 440 ≤ q * D.height k := by
    have h := first_word_ge_of_tail D hP hu (by norm_num) htail' hb' (fun _ : Fin q => k)
      (fun _ => hk) (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_zero] using hq)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hpair {k l : ℕ} (hk : k ∈ E) (hl : l ∈ E) (hkl : (k : ZMod 8) + l = 4) : False := by
    have h := first_word_ge_of_tail D hP hu (by norm_num) htail' hb' ![k, l]
      (fun i => by fin_cases i <;> assumption) (by rwa [Fin.sum_univ_two, add_zero])
    rw [Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith [(D.height_mem k hk).2, (D.height_mem l hl).2]
  have hodd : ∀ k ∈ E, k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by
    intro k hk
    obtain ⟨hk0, hk8⟩ := Finset.mem_Ioo.mp (hE hk)
    have hc := (D.height_mem k hk).2
    interval_cases k
    · exact Or.inl rfl
    · have := hfloor (q := 2) hk (by decide)
      norm_num at this
      linarith
    · exact Or.inr (Or.inl rfl)
    · have := hfloor (q := 1) hk (by decide)
      norm_num at this
      linarith
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have := hfloor (q := 2) hk (by decide)
      norm_num at this
      linarith
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hcard : E.card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (t := Finset.range 2) (fun k => k / 4)
      (fun k hk => by
        have := hodd k hk
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun k hk l hl heq => by
        change k / 4 = l / 4 at heq
        have o₁ := hodd k hk
        have o₂ := hodd l hl
        by_contra hne
        have : (k = 1 ∧ l = 3) ∨ (k = 3 ∧ l = 1) ∨ (k = 5 ∧ l = 7) ∨ (k = 7 ∧ l = 5) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact hpair hk hl (by decide))
    simpa only [Finset.card_range] using h
  have hwidth (k : ℕ) (hk : k ∈ E) :
      D.mass k ≤ (4 * (67 / 220 : ℝ) - 1 + 153 / 440 - D.mass 0) / 4 := by
    have hhit : (4 : ℕ) • (k : ZMod 8) = 4 := by
      rcases hodd k hk with rfl | rfl | rfl | rfl <;> decide
    have h := zero_word_width D hP hu (by norm_num) (by norm_num) htail' hb'
      (fun _ : Fin 4 => k) (by decide) (fun _ => hk) (by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hhit)
    norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, max_def] at h
    linarith
  have hz := D.zero_mass
  have hzcap : D.mass 0 ≤ 67 / 220 := by linarith [le_min ha (by norm_num : (0 : ℝ) ≤ 67 / 220)]
  have hcap : (0 : ℝ) ≤ (4 * (67 / 220) - 1 + 153 / 440 - D.mass 0) / 4 := by linarith
  have hsum := Finset.sum_le_card_nsmul _ _ _ hwidth
  rw [nsmul_eq_mul] at hsum
  have hc : (E.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have ht := D.total
  rw [Finset.sum_insert (fun h => lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1)] at ht
  norm_num at ht
  linarith [hsum.trans (mul_le_mul_of_nonneg_right hc hcap)]

/-- In the mixed zero-fiber branch, the pair budget and the upper scale bound place the
complete zero tail at height at most `153/440` in the limit. -/
theorem profile_le_of_eight_zero_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {T V : ℕ → ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (ha' : a ≤ 19 / 440) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (hpair : ∀ᶠ n : ℕ in U,
      let x := leastPositive (S n)
      x ∈ S n ∧ 8 ∣ x ∧ 3 * (T n + V n) + 1 ≤ n + x ∧
        windowHoles (S n) x 8 (T n) 0 + windowHoles (S n) x 8 (V n) 0 < x / 8) :
    P (67 / 220) ≤ 383 / 7040 := by
  apply profile_le_of_eight_zero_tail hP ha hb
  intro ε hε
  have hscale := hP.scale.eventually (gt_mem_nhds (by linarith : a < 19 / 440 + 3 * ε))
  filter_upwards [hpair, hscale, hP.le_atTop (eventually_gt_atTop 0)] with n hn hs hn₀ z hz hheight
  obtain ⟨hx, hdiv, hbud, hholes⟩ := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hs' := (div_lt_iff₀ hn').mp hs
  have hbud' : (3 : ℝ) * ((T n : ℝ) + V n) + 1 ≤ n + leastPositive (S n) := by exact_mod_cast hbud
  refine pair_tail_of_holes hx (by decide : 0 < 8) hdiv hholes (by simpa using hz) ?_
  exact_mod_cast (show (T n : ℝ) + V n ≤ z by linarith)

/-- The three projected slots force the two zero fibers to fill their sum class.
This is a finite assertion, including when the least positive member stays bounded. -/
theorem eight_three_slots_zero_pair {S : AddSubmonoid ℕ} {x T V : ℕ}
    (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x)
    (hT : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hV : ((rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8)).card = 2)
    (hex : (24 / 67 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    windowHoles S x 8 T 0 + windowHoles S x 8 V 0 < x / 8 := by
  let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8)
  have h₀ : (0 : ZMod 8) ∈ Y :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x V, ZMod.cast_zero⟩
  have hleft := sum_windowHoles (T := T) hx hx₀ (by decide : 0 < 8) hdiv
  have hright := sum_windowHoles (T := V) hx hx₀ (by decide : 0 < 8) hdiv
  rw [hT, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hleft
  rw [hV] at hright
  have hzero : windowHoles S x 8 V 0 ≤ ∑ r ∈ Y, windowHoles S x 8 V r :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h₀
  have hzero' : (windowHoles S x 8 V 0 : ℝ) ≤ ((∑ r ∈ Y, windowHoles S x 8 V r : ℕ) : ℝ) := by
    exact_mod_cast hzero
  rw [Nat.cast_sum] at hzero'
  change ∑ r ∈ Y, (windowHoles S x 8 V r : ℝ) =
    (2 : ℕ) * ((x / 8 : ℕ) : ℝ) - (rowResidues S x V).card at hright
  norm_num at hright
  have hdiv' : (8 : ℝ) * ((x / 8 : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  have hnonneg : (0 : ℝ) ≤ ((x / 8 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact_mod_cast (show (windowHoles S x 8 T 0 : ℝ) + windowHoles S x 8 V 0 < ((x / 8 : ℕ) : ℝ) by
    linarith)

/-- A frequent order-eight violation with three projected slots gives the coarse
physical prefix bound. Here the projected supports are supplied in their ordered form. -/
theorem profile_le_of_eight_three_slots {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {T V : ℕ → ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (ha' : a ≤ 19 / 440) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4)
    (hslots : ∀ᶠ n : ℕ in U,
      let x := leastPositive (S n)
      x ∈ S n ∧ 0 < x ∧ 8 ∣ x ∧ 3 * (T n + V n) + 1 ≤ n + x ∧
        (rowResidues (S n) x (T n)).image (ZMod.cast : ZMod x → ZMod 8) = {0} ∧
        ((rowResidues (S n) x (V n)).image (ZMod.cast : ZMod x → ZMod 8)).card = 2 ∧
        (24 / 67 : ℝ) * x < (rowResidues (S n) x (T n)).card + (rowResidues (S n) x (V n)).card) :
    P (67 / 220) ≤ 383 / 7040 := by
  apply profile_le_of_eight_zero_pair (T := T) (V := V) hP ha ha' hb
  filter_upwards [hslots] with n hn
  obtain ⟨hx, hx₀, hdiv, hbud, hT, hV, hex⟩ := hn
  exact ⟨hx, hdiv, hbud, eight_three_slots_zero_pair hx hx₀ hdiv hT hV hex⟩

end Erdos361.Row3
