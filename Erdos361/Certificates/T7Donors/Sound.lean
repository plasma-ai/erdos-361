module

public import Erdos361.Certificates.Cert8A.Affine
public import Erdos361.Certificates.T7Donors.Checker
import Mathlib.Tactic.Linarith

/-! # Soundness of the donor split

`Domain.hit`: on a domain that passes, every point `(a, p, w)` of case B with a Lev type
`(d, k)` has `d ∣ 420` and a block `h ∈ dℤ`, `h ≥ 2k`, with `A_h < 1 < Z_h`. The trees are sound
because every leaf certificate writes its target as a positive constant plus a nonnegative
combination of the constraints in force, and a cut leaves the point on one of its two sides. -/

@[expose] public section

namespace Erdos361.Certificates.T7Donors

open Cert8A (Aff)

/-- The value of a form at the scale `a`, the donor mass `p` and the span `w`. -/
def Lin.real (f : Lin) (a p w : ℝ) : ℝ :=
  (f.c₀.val : ℝ) + (f.ca.val : ℝ) * a + (f.cp.val : ℝ) * p + (f.cw.val : ℝ) * w

/-- The value of the zero form. -/
theorem Lin.real_zero (a p w : ℝ) : Lin.zero.real a p w = 0 := by
  simp [Lin.zero, Lin.real, SQ.val_ofNat]

/-- The value of the negated form. -/
theorem Lin.real_negate (f : Lin) (a p w : ℝ) : f.negate.real a p w = -f.real a p w := by
  simp only [Lin.negate, Lin.real, SQ.val_negate]
  push_cast
  ring

/-- The value of `f - λ g`. -/
theorem Lin.real_subSmul (f : Lin) (lam : NQ) (g : Lin) (a p w : ℝ) :
    (f.subSmul lam g).real a p w = f.real a p w - (lam.val : ℝ) * g.real a p w := by
  simp only [Lin.subSmul, Lin.real, SQ.val_sub, SQ.val_mul, SQ.val_ofNQ]
  push_cast
  ring

/-- Subtracting a nonnegative combination of nonnegative constraints lowers the value. -/
theorem residual_le {cs : List Lin} {a p w : ℝ} (hcs : ∀ g ∈ cs, 0 ≤ g.real a p w) :
    ∀ (f : Lin) (lam : List (ℕ × NQ)), (residual cs f lam).real a p w ≤ f.real a p w
  | f, [] => le_rfl
  | f, (i, lam) :: rest => by
    refine (residual_le hcs _ rest).trans ?_
    rw [Lin.real_subSmul]
    have hg : 0 ≤ (cs.getD i Lin.zero).real a p w := by
      rw [List.getD_eq_getElem?_getD]
      cases h : cs[i]? with
      | none => simp [Lin.real_zero]
      | some g => exact hcs g (List.mem_of_getElem? h)
    have hlam : (0 : ℝ) ≤ lam.val := by exact_mod_cast NQ.val_nonneg lam
    nlinarith

/-- A positive constant has a positive value. -/
theorem Lin.posConst_real {r : Lin} (h : r.posConst = true) (a p w : ℝ) : 0 < r.real a p w := by
  obtain ⟨c₀, ca, cp, cw⟩ := r
  simp only [Lin.posConst, isZero, Bool.and_eq_true, SQ.le_iff, SQ.lt_iff, SQ.val_ofNat,
    Nat.cast_zero] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆⟩, h₇⟩ := h
  have hca : (ca.val : ℝ) = 0 := by exact_mod_cast le_antisymm h₁ h₂
  have hcp : (cp.val : ℝ) = 0 := by exact_mod_cast le_antisymm h₃ h₄
  have hcw : (cw.val : ℝ) = 0 := by exact_mod_cast le_antisymm h₅ h₆
  have hc₀ : (0 : ℝ) < c₀.val := by exact_mod_cast h₇
  simp only [Lin.real, hca, hcp, hcw]
  linarith

/-- A certificate that passes gives a positive target. -/
theorem positive_real {cs : List Lin} {lam : List (ℕ × NQ)} {f : Lin}
    (h : positive cs lam f = true) {a p w : ℝ} (hcs : ∀ g ∈ cs, 0 ≤ g.real a p w) :
    0 < f.real a p w :=
  (Lin.posConst_real h a p w).trans_le (residual_le hcs f lam)

/-- A tree that passes gives a block at every point that satisfies its constraints. -/
theorem Tree.sound {d k : ℕ} {a p w : ℝ} :
    ∀ (t : Tree) (cs : List Lin), (∀ g ∈ cs, 0 ≤ g.real a p w) → t.ok d k cs = true →
      ∃ h : ℕ, h % d = 0 ∧ 2 * k ≤ h ∧ 0 < (targetA d k h).real a p w ∧
        0 < (targetZ d k h).real a p w
  | .empty lam, cs, hcs, ht => by
    have h := positive_real ht hcs
    rw [Lin.real_zero] at h
    exact absurd h (lt_irrefl 0)
  | .hit h lamA lamZ, cs, hcs, ht => by
    simp only [Tree.ok, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ht
    exact ⟨h, ht.1.1.1, ht.1.1.2, positive_real ht.1.2 hcs, positive_real ht.2 hcs⟩
  | .split s l r, cs, hcs, ht => by
    simp only [Tree.ok, Bool.and_eq_true] at ht
    by_cases hs : 0 ≤ s.real a p w
    · refine Tree.sound l (s :: cs) ?_ ht.1
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hs
      · exact hcs g hg
    · refine Tree.sound r (s.negate :: cs) ?_ ht.2
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [Lin.real_negate]
        linarith
      · exact hcs g hg

/-- An affine function nonnegative at both ends is nonnegative between them. -/
theorem nonneg_between {u v lo hi a : ℝ} (h₀ : 0 ≤ u + v * lo) (h₁ : 0 ≤ u + v * hi)
    (hlo : lo ≤ a) (hhi : a ≤ hi) : 0 ≤ u + v * a := by
  rcases le_total v 0 with hv | hv
  · nlinarith
  · nlinarith

/-- An affine function positive at both ends is positive between them. -/
theorem pos_between {u v lo hi a : ℝ} (h₀ : 0 < u + v * lo) (h₁ : 0 < u + v * hi)
    (hlo : lo ≤ a) (hhi : a ≤ hi) : 0 < u + v * a := by
  rcases le_total v 0 with hv | hv
  · nlinarith
  · nlinarith

/-- A domain that passes starts at a positive scale. -/
theorem Domain.lo_pos {D : Domain} (hD : D.ok = true) : (0 : ℝ) < D.lo.val := by
  simp only [Domain.ok, Bool.and_eq_true] at hD
  have h := (NQ.lt_iff _ _).mp hD.1.1.1.1
  rw [NQ.val_ofNat, Nat.cast_zero] at h
  exact_mod_cast h

/-- The checks at the ends of a domain hold at every scale of it: `π > 0`, `c ≥ 0` and
`c - a ≤ M π`. -/
theorem Domain.ends_real {D : Domain} (hD : D.ok = true) {a : ℝ} (hlo : (D.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (D.hi.val : ℝ)) :
    0 < D.pi.real a ∧ 0 ≤ D.c.real a ∧ D.c.real a - a ≤ D.M * D.pi.real a := by
  simp only [Domain.ok, Domain.endOK, Bool.and_eq_true] at hD
  obtain ⟨⟨⟨⟨-, -⟩, ⟨⟨hπ₀, hc₀⟩, hM₀⟩⟩, ⟨⟨hπ₁, hc₁⟩, hM₁⟩⟩, -⟩ := hD
  have cast {x y : SQ} : SQ.le x y = true → (x.val : ℝ) ≤ y.val := fun h =>
    by exact_mod_cast (SQ.le_iff x y).mp h
  have hπ₀' : (0 : ℝ) < D.pi.real D.lo.val := by
    rw [← Aff.eval_val]; exact_mod_cast (by simpa [SQ.val_ofNat] using (SQ.lt_iff _ _).mp hπ₀)
  have hπ₁' : (0 : ℝ) < D.pi.real D.hi.val := by
    rw [← Aff.eval_val]; exact_mod_cast (by simpa [SQ.val_ofNat] using (SQ.lt_iff _ _).mp hπ₁)
  have hc₀' := cast hc₀
  have hc₁' := cast hc₁
  have hM₀' := cast hM₀
  have hM₁' := cast hM₁
  simp only [SQ.val_sub, SQ.val_nsmul, SQ.val_ofNQ, SQ.val_ofNat, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_natCast, Aff.eval_val] at hc₀' hc₁' hM₀' hM₁'
  push_cast at hc₀' hc₁'
  unfold Aff.real at hπ₀' hπ₁' hc₀' hc₁' hM₀' hM₁' ⊢
  refine ⟨pos_between hπ₀' hπ₁' hlo hhi, nonneg_between hc₀' hc₁' hlo hhi, ?_⟩
  have h := nonneg_between (u := D.M * D.pi.c₀.val - D.c.c₀.val)
    (v := D.M * D.pi.c₁.val - D.c.c₁.val + 1) (lo := D.lo.val) (hi := D.hi.val)
    (by linarith) (by linarith) hlo hhi
  linarith

/-- **The donor split.** On a domain that passes, a point of case B, `p > π(a)`, with a Lev type
`(d, k)`, `d k p ≤ w ≤ d (k + 1) p` and `w ≤ c(a) - a`, has `d ∣ 420` and a block `h ∈ dℤ`,
`h ≥ 2k`, with `A_h < 1 < Z_h`. -/
theorem Domain.hit {D : Domain} (hD : D.ok = true) {a p w : ℝ} {d k : ℕ}
    (hlo : (D.lo.val : ℝ) ≤ a) (hhi : a ≤ (D.hi.val : ℝ)) (hp : D.pi.real a < p) (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hw₁ : d * k * p ≤ w) (hw₂ : w ≤ d * (k + 1) * p) (hw₃ : w ≤ D.c.real a - a) :
    d ∣ 420 ∧ ∃ h : ℕ, d ∣ h ∧ 2 * k ≤ h ∧ h * a + 2 * k * w - k * (k + 1) * d * p < 1 ∧
      1 < h * a + (h - 2 * k) * w + k * (k + 1) * d * p := by
  obtain ⟨hπ, -, hM⟩ := Domain.ends_real hD hlo hhi
  -- every type has `d k < M`
  have hdk : d * k < D.M := by
    by_contra! hle
    have hle' : (D.M : ℝ) ≤ d * k := by exact_mod_cast hle
    have hdk1 : (1 : ℝ) ≤ d * k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have htype : D.typeOK d k = true := by
    simp only [Domain.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Nat.beq_eq, Nat.ble_eq] at hD
    have hdM : d < D.M := lt_of_le_of_lt (Nat.le_mul_of_pos_right d hk) hdk
    have hkM : k < D.M := lt_of_le_of_lt (Nat.le_mul_of_pos_left k hd) hdk
    rcases hD.2 d hdM k hkM with ((h | h) | h) | h
    · omega
    · omega
    · omega
    · exact h
  simp only [Domain.typeOK, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at htype
  obtain ⟨⟨⟨d', k'⟩, t⟩, -, ⟨⟨⟨hd', hk'⟩, h420⟩, ht⟩⟩ := htype
  dsimp only at hd' hk' h420 ht
  have hbase : ∀ g ∈ D.base d k, 0 ≤ g.real a p w := by
    simp only [Domain.base, List.mem_cons, List.not_mem_nil, or_false]
    unfold Aff.real at hp hw₃
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [Lin.real, SQ.val_negate, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_sub] <;> push_cast <;>
      linarith
  obtain ⟨h, hhd, hhk, hA, hZ⟩ := Tree.sound t (D.base d k) hbase ht
  refine ⟨Nat.dvd_of_mod_eq_zero h420, h, Nat.dvd_of_mod_eq_zero hhd, hhk, ?_, ?_⟩
  · simp only [targetA, Lin.real, SQ.val_negate, SQ.val_ofNat] at hA
    push_cast at hA
    linarith
  · simp only [targetZ, Lin.real, SQ.val_negate, SQ.val_ofNat] at hZ
    push_cast [Nat.cast_sub hhk] at hZ
    linarith

end Erdos361.Certificates.T7Donors
