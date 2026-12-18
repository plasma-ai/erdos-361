module

public import Erdos361.UpperBound.Rows.Row16.R40PrefixSmall
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The order-nine zero-conductor width in G15 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

/-- With a zero-class conductor, any word supplying the target spends at least
its complementary height. This version allows zero as an input of cost zero. -/
theorem g15_word_budget {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a C : ℝ} {e k : ℕ} {b : ZMod e} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC : 0 ≤ C) (htail : LabelTail U S e 0 C)
    (r : Fin k → ZMod e) (w : Fin k → ℝ) (hcost : ∀ i, LabelCost U S e (r i) (w i))
    (hword : (∑ i, r i) = b) : 1 - C ≤ ∑ i, w i := by
  have h := labelTail_add_labelCost hC htail (labelCost_sum hcost)
  rw [hword, zero_add] at h
  linarith only [one_le_of_labelTail_target hP hb h]

private theorem nine_target {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a C : ℝ} {b : ZMod 9} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (hC : C < 1) (htail : LabelTail U S 9 0 C) : b.val = 3 ∨ b.val = 6 := by
  obtain ⟨n, hn, hnb, hn₀⟩ := (h60.and (hb.and
    (r40_target_ne_zero_of_tail hP hC htail))).exists
  have ht : b.val = n % 9 := by rw [← hnb, ZMod.val_natCast]
  have h3 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 3 ∣ 60).trans hn)
  have hb₀ : b.val ≠ 0 := fun h => hn₀ (hnb.trans ((ZMod.val_eq_zero b).mp h))
  omega

private theorem nine_repeat_eq {r b : ZMod 9} {k : ℕ} (h : (k * r.val) % 9 = b.val) :
    k • r = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' (k * r.val) b.val 9).mpr (by
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt b)])
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using h'

private theorem nine_pair_eq {r t b : ZMod 9} (h : (r.val + r.val + t.val) % 9 = b.val) :
    r + r + t = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' (r.val + r.val + t.val) b.val 9).mpr (by
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt b)])
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using h'

private theorem nine_surviving_residue {r b : ZMod 9} (hb : b.val = 3 ∨ b.val = 6) (hr : r ≠ 0)
    (hf : ∀ k : ℕ, k ≤ 3 → k • r ≠ b) : r.val % 3 = 3 - b.val / 3 := by
  have hR := ZMod.val_lt r
  have hR₀ : r.val ≠ 0 := fun h => hr ((ZMod.val_eq_zero r).mp h)
  have h₁ : (1 * r.val) % 9 ≠ b.val := fun h => hf 1 (by decide) (nine_repeat_eq h)
  have h₂ : (2 * r.val) % 9 ≠ b.val := fun h => hf 2 (by decide) (nine_repeat_eq h)
  have h₃ : (3 * r.val) % 9 ≠ b.val := fun h => hf 3 (by decide) (nine_repeat_eq h)
  by_contra hbad
  have hc : r.val % 3 = 0 ∨ r.val % 3 = b.val / 3 := by omega
  rcases hc with hc | hc
  · have hR' : r.val = 3 ∨ r.val = 6 := by omega
    rcases hR' with hR' | hR' <;> rcases hb with hb | hb <;> omega
  · have h₃' : (3 * r.val) % 9 = 3 * (r.val % 3) :=
      Nat.mul_mod_mul_left 3 r.val 3
    omega

private theorem nine_mixed_values {R T b : ℕ} (hb : b = 3 ∨ b = 6)
    (hR : R < 9) (hT : T < 9) (hRe : R % 3 = 0) (hTe : T % 3 = 0) (hne : R ≠ T)
    (hRn : R ≠ 3 * (3 - b / 3)) (hTn : T ≠ 3 * (3 - b / 3)) : R = b ∨ T = b := by
  omega

private theorem nine_companion_word {r t b : ZMod 9} (hb : b.val = 3 ∨ b.val = 6)
    (hr : r.val % 3 = 3 - b.val / 3) (ht : t.val % 3 = 3 - b.val / 3) (hne : r ≠ t) :
    r + r + t = b ∨ t + t + r = b := by
  have hr₉ := ZMod.val_lt r
  have ht₉ := ZMod.val_lt t
  have hvalNe : r.val ≠ t.val := by
    intro heq
    apply hne
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod 9)) heq
  let R := (r.val + r.val + t.val) % 9
  let T := (t.val + t.val + r.val) % 9
  have hR₃ := Nat.mod_mod_of_dvd (r.val + r.val + t.val) (by decide : 3 ∣ 9)
  have hT₃ := Nat.mod_mod_of_dvd (t.val + t.val + r.val) (by decide : 3 ∣ 9)
  have hRe : R % 3 = 0 := by dsimp [R]; omega
  have hTe : T % 3 = 0 := by dsimp [T]; omega
  have hRlt : R < 9 := Nat.mod_lt _ (by decide)
  have hTlt : T < 9 := Nat.mod_lt _ (by decide)
  have hNe : R ≠ T := by dsimp [R, T]; omega
  have hRn : R ≠ 3 * (r.val % 3) := by dsimp [R]; omega
  have hTn : T ≠ 3 * (t.val % 3) := by dsimp [T]; omega
  rw [hr] at hRn
  rw [ht] at hTn
  have h := nine_mixed_values hb hRlt hTlt hRe hTe hNe hRn hTn
  exact h.imp nine_pair_eq nine_pair_eq

/-- Once the order-nine conductor leaves a complementary budget above three
eligible minima, at most one nonzero label remains, with a six-copy cost. -/
theorem g15_prefix_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hbudget : 3 * s < 1 - C) (htail : LabelTail U S 9 0 C) :
    P s ≤ (s + max 0 (s - (1 - C) / 6)) / 9 := by
  classical
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 9
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  have hbval := nine_target hP h60 hb (by linarith only [hs, hbudget]) htail
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  have hzero := (labelMass_le_width (by decide : 0 < 9) hP hs hL 0).trans
    (max_le hs (by linarith only [ha]))
  have hpack {r : ZMod 9} (hr : 0 < μ r) := (labelPacking (by decide : 0 < 9) hP hs hL hr).1
  have hpure {k : ℕ} {r : ZMod 9} (hr : 0 < μ r) (hword : k • r = b) :
      1 - C ≤ (k : ℝ) * lam r := by
    apply labelLeastRow hP hL hb hr hC
    simpa only [hword, sub_self] using htail
  have hres {r : ZMod 9} (hr₀ : r ≠ 0) (hr : 0 < μ r) :
      r.val % 3 = 3 - b.val / 3 := by
    apply nine_surviving_residue hbval hr₀
    intro k hk hword
    have h₁ := hpure hr hword
    have h₂ := mul_le_mul_of_nonneg_left (show lam r ≤ s by linarith only [hpack hr, hr])
      (Nat.cast_nonneg k)
    have h₃ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 3 by exact_mod_cast hk) hs
    linarith only [h₁, h₂, h₃, hbudget]
  have hforbid {r t : ZMod 9} (hr : 0 < μ r) (ht : 0 < μ t) (heq : r + r + t = b) : False := by
    let R : Fin 3 → ZMod 9 := ![r, r, t]
    have hR (i : Fin 3) : 0 < μ (R i) := by
      fin_cases i <;> assumption
    have hword := g15_word_budget hP hb hC htail R (fun i => lam (R i))
      (fun i => labelCost_of_leastScale hP.le_atTop hL (hR i)) (by
        simpa [R, Fin.sum_univ_succ, add_assoc] using heq)
    simp [R, Fin.sum_univ_succ] at hword
    linarith only [hword, hpack hr, hpack ht, hr, ht, hbudget]
  let A := Finset.univ.filter fun r : ZMod 9 => r ≠ 0 ∧ 0 < μ r
  have hA : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr t ht
    obtain ⟨hr₀, hrpos⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨ht₀, htpos⟩ := (Finset.mem_filter.mp ht).2
    by_contra hne
    rcases nine_companion_word hbval (hres hr₀ hrpos) (hres ht₀ htpos) hne with h | h
    · exact hforbid hrpos htpos h
    · exact hforbid htpos hrpos h
  let W := max 0 (s - (1 - C) / 6)
  have hmass : ∑ r ∈ A, μ r ≤ W := by
    have hpoint (r : ZMod 9) (hr : r ∈ A) : μ r ≤ W := by
      obtain ⟨hr₀, hrpos⟩ := (Finset.mem_filter.mp hr).2
      have hrmod := hres hr₀ hrpos
      have hR := ZMod.val_lt r
      have hword : 6 • r = b := nine_repeat_eq (by omega)
      have hcost := hpure hrpos hword
      apply le_trans _ (le_max_right _ _)
      norm_num at hcost
      linarith only [hcost, hpack hrpos]
    calc
      _ ≤ ∑ _ ∈ A, W := Finset.sum_le_sum hpoint
      _ = (A.card : ℝ) * W := by simp
      _ ≤ 1 * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (le_max_left _ _)
      _ = W := one_mul _
  have hsum := sum_labelMass hP.toIsProfile hL
  have hcover : ∑ r : ZMod 9, μ r = μ 0 + ∑ r ∈ A, μ r := by
    have hnot : 0 ∉ A := by simp [A]
    rw [← Finset.sum_insert hnot]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hr₀ : r ≠ 0 := fun h => hr (h ▸ Finset.mem_insert_self _ _)
    have hrμ : ¬ 0 < μ r := fun hp => hr (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hp⟩))
    exact le_antisymm (le_of_not_gt hrμ) (labelMass_nonneg hL _)
  rw [hcover] at hsum
  norm_num at hsum
  change P s ≤ (s + W) / 9
  linarith only [hsum, hmass, hzero]

end Erdos361.Row16
