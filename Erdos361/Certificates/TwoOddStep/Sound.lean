module

public import Erdos361.Certificates.TwoOddStep.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The odd step of anchor A1 with two windows: soundness

`segsOK` gives `SegsHold`, the same conditions in `ℚ`. -/

@[expose] public section

namespace Erdos361.Certificates.TwoOddStep

/-- The rational form of `reasonOK`. -/
def ReasonHolds (R : Rect) (u v : ℚ) (p : ℕ) (x : Reason) : Prop :=
  (x.kind = 0 ∧ v ≤ R.l.val) ∨
  (x.kind = 1 ∧ R.t.val ≤ u ∧ v ≤ 67 / 220 - R.r.val) ∨
  (x.kind = 2 ∧ p = 0 ∧ v ≤ 67 / 220 - R.r.val) ∨
  (x.kind = 3 ∧ 2 ≤ x.h ∧ 1 ≤ x.k ∧ (x.k * p + x.h) % 2 = 0 ∧
    18 / 55 ≤ x.h * R.r.val + 2 * R.t.val ∧
    (1 - ((x.h - 2 : ℕ) * R.b.val + 18 / 55)) / x.k ≤ u ∧
    v ≤ (1 - (x.h * R.r.val + 2 * R.t.val - 18 / 55)) / x.k) ∨
  x.kind = 4

/-- The rational form of `segsFrom`. -/
def SegsHold (R : Rect) : ℚ → ℚ → List Seg → Prop
  | prev, acc, [] => prev = 67 / 220 ∧ acc ≤ 3 / 55
  | prev, acc, s :: rest => prev ≤ s.right.val ∧ ReasonHolds R prev s.right.val 0 s.even ∧
      ReasonHolds R prev s.right.val 1 s.odd ∧
      SegsHold R s.right.val (acc + allowedCount s * (s.right.val - prev) / 2) rest

theorem val_cut : cut.val = 67 / 220 := by norm_num [cut, NQ.val, NQ.den]

theorem val_mu : mu.val = 3 / 55 := by norm_num [mu, NQ.val, NQ.den]

theorem val_lev : lev.val = 18 / 55 := by norm_num [lev, NQ.val, NQ.den]

theorem val_one : one.val = 1 := by norm_num [one, NQ.val, NQ.den]

theorem val_zero : (⟨0, 0⟩ : NQ).val = 0 := by norm_num [NQ.val, NQ.den]

theorem val_levTop (R : Rect) (h : ℕ) : (levTop R h).val = h * R.r.val + 2 * R.t.val := by
  rw [levTop, NQ.val_add, NQ.val_nsmul, NQ.val_nsmul]
  norm_num

theorem val_levHigh (R : Rect) (h : ℕ) :
    (levHigh R h).val = (h - 2 : ℕ) * R.b.val + 18 / 55 := by
  rw [levHigh, NQ.val_add, NQ.val_nsmul, val_lev]
  rfl

/-- `allowedCount` counts the allowed parities. -/
theorem allowedCount_eq (s : Seg) :
    allowedCount s = (if s.even.kind = 4 then 1 else 0) + (if s.odd.kind = 4 then 1 else 0) := by
  simp only [allowedCount, cond_eq_ite, Nat.beq_eq, Nat.add_eq]

theorem reasonOK_sound {R : Rect} {u v : NQ} {p : ℕ} {x : Reason}
    (h : reasonOK R u v p x = true) : ReasonHolds R u.val v.val p x := by
  simp only [reasonOK, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    NQ.le_iff] at h
  rcases h with (((⟨h0, hv⟩ | ⟨⟨⟨h1, ht⟩, hv⟩, hr⟩) | ⟨⟨⟨h2, hp⟩, hv⟩, hr⟩) |
    ⟨⟨⟨⟨⟨⟨⟨h3, hh⟩, hk⟩, hpar⟩, hlev⟩, hone⟩, hu⟩, hv⟩) | h4
  · exact Or.inl ⟨h0, hv⟩
  · rw [NQ.val_tsub, val_cut] at hv
    rw [val_cut] at hr
    exact Or.inr (Or.inl ⟨h1, ht, by rwa [max_eq_left (by linarith)] at hv⟩)
  · rw [NQ.val_tsub, val_cut] at hv
    rw [val_cut] at hr
    exact Or.inr (Or.inr (Or.inl ⟨h2, hp, by rwa [max_eq_left (by linarith)] at hv⟩))
  · rw [val_lev, val_levTop] at hlev
    rw [NQ.val_tsub, val_levTop, val_lev, val_one] at hone
    rw [NQ.val_divNat, NQ.val_tsub, val_one, val_levHigh] at hu
    rw [NQ.val_divNat, NQ.val_tsub, NQ.val_tsub, val_one, val_levTop, val_lev,
      max_eq_left (show (0 : ℚ) ≤ x.h * R.r.val + 2 * R.t.val - 18 / 55 by linarith)] at hv
    rw [max_eq_left (show (0 : ℚ) ≤ x.h * R.r.val + 2 * R.t.val - 18 / 55 by linarith)] at hone
    rw [max_eq_left (by linarith)] at hv
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hh, hk, hpar, hlev, ?_, hv⟩)))
    refine le_trans (div_le_div_of_nonneg_right (le_max_left _ 0) (Nat.cast_nonneg _)) hu
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

theorem segsFrom_sound (R : Rect) :
    ∀ (segs : List Seg) (prev acc : NQ), segsFrom R prev acc segs = true →
      SegsHold R prev.val acc.val segs := by
  intro segs
  induction segs with
  | nil =>
    intro prev acc h
    simp only [segsFrom, Bool.and_eq_true, NQ.le_iff, val_cut, val_mu] at h
    exact ⟨le_antisymm h.1.1 h.1.2, h.2⟩
  | cons s rest ih =>
    intro prev acc h
    simp only [segsFrom, Bool.and_eq_true, NQ.le_iff] at h
    obtain ⟨⟨⟨hle, he⟩, ho⟩, hrest⟩ := h
    refine ⟨hle, reasonOK_sound he, reasonOK_sound ho, ?_⟩
    have := ih _ _ hrest
    rwa [NQ.val_add, NQ.val_nsmul, NQ.val_divNat, NQ.val_tsub, max_eq_left (by linarith),
      show ((2 : ℕ) : ℚ) = 2 by norm_num, ← mul_div_assoc] at this

/-- **Soundness.** A checked rectangle satisfies `SegsHold` from `0`. -/
theorem segsOK_sound {R : Rect} {segs : List Seg} (h : segsOK R segs = true) :
    SegsHold R 0 0 segs := by
  have := segsFrom_sound R segs _ _ h
  rwa [val_zero] at this

end Erdos361.Certificates.TwoOddStep
