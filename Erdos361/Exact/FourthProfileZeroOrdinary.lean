module

public import Erdos361.Exact.FourthProfileZeroCharge
import Erdos361.Exact.FourthProfileZeroMixed
import Erdos361.Exact.FourthProfileZeroOrdinaryPure
import Erdos361.Exact.FourthProfileZeroOrdinaryTables
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict central estimate at the fourth join

On each scale interval the mixed word controls the first slot and a
selected later slot. Single windows and groups pay for the other slots.
The integer table leaves at least ten units out of nine million.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

namespace FourthOrdinary

set_option maxHeartbeats 1000000

private theorem chain_cover {x : ℝ} {l : ℕ} {cs : List Cell}
    (hc : chain l cs = true) (hok : cs.all Cell.ok = true)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ 400000) (hne : cs ≠ []) :
    ∃ c : Cell, c.ok = true ∧ (c.lo : ℝ) ≤ x ∧ x ≤ c.hi := by
  induction cs generalizing l with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.all_cons, Bool.and_eq_true] at hok
    rcases le_or_gt x (c.hi : ℝ) with h | h
    · exact ⟨c, hok.1, le_trans (by exact_mod_cast hc.1) hl, h⟩
    apply ih hc.2 hok.2 h.le
    rintro rfl
    have hlast := hc.2
    simp only [chain, decide_eq_true_eq] at hlast
    exact h.not_ge (hu.trans (by exact_mod_cast hlast))

private noncomputable def score (P : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  9000000 * P (7 / 30 - i * a)

private theorem step (P : ℝ → ℝ) (a : ℝ) (i : ℕ) :
    score P a i - score P a (i + 1) = 9000000 * windowMass P a (7 / 30 - i * a) := by
  rw [score, score, ← mul_sub, windowMass, Nat.cast_add, Nat.cast_one,
    show 7 / 30 - ((i : ℝ) + 1) * a = 7 / 30 - i * a - a by ring]

private theorem single_le {lo hi i : ℕ} {b : Block} (D : FourthZeroData U S P a)
    (ha : 11 / 1000 ≤ a) (hu : a ≤ 2 / 45) (hrig : FourthZeroRigid U S)
    (hl : (lo : ℝ) ≤ 9000000 * a) (hh : 9000000 * a ≤ hi)
    (hc : b.single lo hi i = true) :
    9000000 * windowMass P a (7 / 30 - i * a) ≤ b.cost := by
  simp only [Block.single, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hsite | hpure
  · have hsite' : (2100000 : ℝ) ≤ b.cost + ((i : ℝ) + 1) * lo := by exact_mod_cast hsite
    have hz := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    rw [windowMass]
    rcases le_total (7 / 30 - i * a) a with ht | ht
    · rw [hz _ ht, hz _ (by linarith only [ht, D.ha]), sub_zero, mul_zero]
      exact Nat.cast_nonneg _
    have hi₀ : (0 : ℝ) ≤ (i : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    nlinarith only [Shared.profile_sub_le D.hP.toIsProfile ht, hz a le_rfl,
      Shared.profile_nonneg D.hP.toIsProfile (7 / 30 - i * a - a),
      hsite', mul_le_mul_of_nonneg_left hl hi₀]
  exact fourth_zero_ordinary_pure D ha hu hrig hl hh hpure

private theorem block_le {lo hi i : ℕ} {b : Block} (D : FourthZeroData U S P a)
    (ha : 11 / 1000 ≤ a) (hu : a ≤ 2 / 45) (hrig : FourthZeroRigid U S)
    (hl : (lo : ℝ) ≤ 9000000 * a) (hh : 9000000 * a ≤ hi)
    (hc : b.ok lo hi i = true) :
    score P a i - score P a (i + b.size) ≤ b.cost := by
  simp only [Block.ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨hsize, hs⟩ | hg
  · rw [hsize, step]
    exact single_le D ha hu hrig hl hh hs
  simp only [Block.group, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hg₀, -⟩, hg₁⟩, hc₀⟩, hc₁⟩ := hg
  have hg₁' : (b.size : ℝ) * hi < 2100000 := by exact_mod_cast hg₁
  have hc₀' : (4 : ℝ) * b.size * hi ≤ 19 * b.cost := by exact_mod_cast hc₀
  have hc₁' : (20 : ℝ) * b.size * hi + 95 * 2100000 ≤
      95 * b.cost + 95 * (i : ℝ) * lo + 19 * (9000000 + (b.size : ℝ) * lo) := by
    exact_mod_cast hc₁
  have h := fourth_zero_fivefold (l := lo / 9000000) (u := hi / 9000000)
    (g := b.size) D hrig ha hu (by linarith only [hl]) (by linarith only [hh])
    (by omega) (by nlinarith only [hg₁']) i
  have hf (k : ℕ) : 7 / 30 - ((i + k : ℕ) : ℝ) * a = 7 / 30 - i * a - k * a := by
    push_cast
    ring
  simp only [hf, sum_windowMass_range] at h
  simp only [score, hf]
  rcases max_choice (0 : ℝ)
      (7 / 30 - i * ((lo : ℝ) / 9000000) - (1 + b.size * ((lo : ℝ) / 9000000)) / 5)
    with heq | heq <;> rw [heq] at h <;> nlinarith only [h, hc₀', hc₁']

private theorem blocks_le {lo hi i : ℕ} {bs : List Block} (D : FourthZeroData U S P a)
    (ha : 11 / 1000 ≤ a) (hu : a ≤ 2 / 45) (hrig : FourthZeroRigid U S)
    (hl : (lo : ℝ) ≤ 9000000 * a) (hh : 9000000 * a ≤ hi)
    (hc : blocksOK lo hi i bs = true) :
    score P a i - score P a (i + span bs) ≤ price bs := by
  induction bs generalizing i with
  | nil => simp [price, span]
  | cons b bs ih =>
    simp only [blocksOK, Bool.and_eq_true] at hc
    rw [price, span, Nat.cast_add, ← Nat.add_assoc]
    linarith only [block_le D ha hu hrig hl hh hc.1, ih hc.2]

private theorem mixed_le {c : Cell} (D : FourthZeroData U S P a)
    (ha : 11 / 1000 ≤ a) (hu : a ≤ 2 / 45) (hrig : FourthZeroRigid U S)
    (hl : (c.lo : ℝ) ≤ 9000000 * a) (hh : 9000000 * a ≤ c.hi)
    (hc : c.budget = true) (hp : c.slot.single c.lo c.hi c.j = true) :
    score P a 0 - score P a 1 + (score P a c.j - score P a (c.j + 1)) ≤ c.mixed := by
  simp only [Cell.budget, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hh₀, hh₁⟩, hj⟩, hbudget⟩, hcost⟩ := hc
  have hj' : (c.j : ℝ) * c.hi ≤ 2100000 := by exact_mod_cast hj
  have hbudget' : (4 : ℝ) * 2100000 + (c.h : ℝ) * 2100000 ≤
      9000000 + c.lo + (c.h : ℝ) * ((c.j : ℝ) * c.lo) := by exact_mod_cast hbudget
  have hcost' : ((66 : ℝ) + c.h) * c.hi + 256 * c.slot.cost ≤
      256 * c.mixed + (c.h : ℝ) * 64 * c.slot.cost := by exact_mod_cast hcost
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg c.j))
    (Nat.cast_nonneg c.h)
  have hw := fourth_zero_ordinary_mixed (j := c.j) D ha hu hh₀
    (by nlinarith only [hj', mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg c.j)])
    (by nlinarith only [hbudget', hl, hm])
  have hs := single_le D ha hu hrig hl hh hp
  have hh₁' : (c.h : ℝ) ≤ 4 := by exact_mod_cast hh₁
  have ht := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh₁')
  have hrate := mul_le_mul_of_nonneg_left hh
    (show (0 : ℝ) ≤ 66 + c.h from add_nonneg (by norm_num) (Nat.cast_nonneg _))
  rw [step P a 0, step P a c.j, Nat.cast_zero, zero_mul, sub_zero]
  nlinarith only [hrate, hw, ht, hcost']

end FourthOrdinary

open FourthOrdinary

/-- At the fourth join, equality rules out every scale in the central interval. -/
theorem fourth_profile_zero_ordinary (D : FourthZeroData U S P a) (ha : 11 / 1000 ≤ a)
    (hu : a ≤ 2 / 45) (hrig : FourthZeroRigid U S) : False := by
  obtain ⟨c, hc, hl, hh⟩ := chain_cover (x := 9000000 * a) cells_chain cells_ok
    (by norm_num; linarith only [ha]) (by linarith only [hu]) (by intro h; cases h)
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hb, hp⟩, hleft⟩, hright⟩, hj⟩, hend⟩, hcost⟩ := hc
  have h₁ := blocks_le D ha hu hrig hl hh hleft
  rw [hj] at h₁
  have h₂ := mixed_le D ha hu hrig hl hh hb hp
  have h₃ := blocks_le D ha hu hrig hl hh hright
  have hend' : (2100000 : ℝ) ≤ ((c.j : ℝ) + 1 + span c.right + 1) * c.lo := by
    exact_mod_cast hend
  have hz : score P a (c.j + 1 + span c.right) = 0 := by
    have hz := Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    rw [score, hz, mul_zero]
    push_cast
    nlinarith only [hend', mul_le_mul_of_nonneg_left hl
      (show (0 : ℝ) ≤ (c.j : ℝ) + 1 + span c.right + 1 by positivity)]
  have hstart : score P a 0 = 300000 := by
    rw [score, Nat.cast_zero, zero_mul, sub_zero, D.hm]
    norm_num
  have hcost' : (price c.left : ℝ) + c.mixed + price c.right ≤ 299990 := by
    exact_mod_cast hcost
  linarith only [hz, hstart, hcost', h₁, h₂, h₃]

end Erdos361.Reciprocal
