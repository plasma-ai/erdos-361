module

public import Erdos361.Certificates.T1Windows.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the reverse-window endpoint and chain checks -/

@[expose] public section

namespace Erdos361.Certificates.T1Windows

private theorem value_le {x y : NQ} (h : x.le y = true) : (x.val : ℝ) ≤ y.val :=
  Rat.cast_le.mpr ((NQ.le_iff _ _).mp h)

private theorem real_termValue (a s : NQ) (t : Term) :
    ((termValue a s t).val : ℝ) = t.eval a.val s.val := by
  rcases t with ⟨r, _ | j⟩ <;>
    simp [termValue, Term.eval, NQ.val_add, NQ.val_mul, NQ.val_tsub, NQ.val_nsmul,
      NQ.val_ofNat, max_comm]

private theorem real_nqSum (xs : List NQ) : ((nqSum xs).val : ℝ) =
    (xs.map (fun x => (x.val : ℝ))).sum := by
  induction xs with
  | nil => simp [nqSum, NQ.val_ofNat]
  | cons x xs ih => simp [nqSum, NQ.val_add, ih]

private theorem endpoint_sound {b : Strip} {p : Plan} {a s : NQ}
    (h : endpointOK b p a s = true) :
    (s.val : ℝ) ≤ b.right.val ∧
    4 * (s.val : ℝ) ≤ 1 + ((2 * p.k - 1 : ℕ) : ℝ) * a.val ∧
    Gates b p a.val s.val ∧
    p.bound b.right.val a.val s.val ≤ (2 * (b.left.val : ℝ) - 1 / 4) / 5 := by
  simp only [endpointOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, ht⟩, hg⟩, hm⟩ := h
  refine ⟨value_le hc, ?_, ?_, ?_⟩
  · have h := value_le ht
    simpa [NQ.val_nsmul, NQ.val_add, NQ.val_ofNat] using h
  · intro st hst hd
    rcases st with ⟨d,j⟩
    have H := List.all_eq_true.mp hg (d,j) hst
    simp only [pairOK, Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at H
    rcases H with hz | ⟨⟨⟨h5, ho⟩, hD⟩, H⟩
    · exact (hd hz).elim
    refine ⟨⟨h5,ho,hD⟩, ?_⟩
    rintro ⟨C,i⟩ hi he
    have HC := List.all_eq_true.mp H (C,i) hi
    simp only [Bool.or_eq_true, Nat.ble_eq] at HC
    have h := value_le (HC.resolve_left (not_le.mpr he))
    simpa [NQ.val_nsmul, NQ.val_add] using h
  · have h := value_le hm
    simp only [NQ.val_add, NQ.val_nsmul, NQ.val_ofFrac 1 (by decide : 0 < 4), Rat.cast_add,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, real_nqSum, List.map_map, Function.comp_def,
      real_termValue] at h
    unfold Plan.bound
    norm_num at h
    linarith only [h]

/-- Linear interpolation between the endpoint bounds of a packing term. -/
private theorem term_mix (t : Term) {a₀ s₀ a₁ s₁ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    t.eval (x*a₀+y*a₁) (x*s₀+y*s₁) ≤ x*t.eval a₀ s₀ + y*t.eval a₁ s₁ := by
  rcases t with ⟨r, _ | j⟩
  · simp only [Term.eval, Option.elim_none, add_zero]
    exact le_of_eq (by ring)
  · simp only [Term.eval, Option.elim_some]
    have h₀ := mul_le_mul_of_nonneg_left (le_max_right 0 (s₀ - (j : ℝ)*a₀)) hx
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (s₁ - (j : ℝ)*a₁)) hy
    have hp := add_nonneg (mul_nonneg hx (le_max_left 0 (s₀ - (j : ℝ)*a₀)))
      (mul_nonneg hy (le_max_left 0 (s₁ - (j : ℝ)*a₁)))
    generalize (r.val : ℝ) = c
    have hM : max 0 (x*s₀ + y*s₁ - (j : ℝ)*(x*a₀+y*a₁)) ≤
        x * max 0 (s₀ - (j : ℝ)*a₀) + y * max 0 (s₁ - (j : ℝ)*a₁) :=
      max_le hp (by nlinarith only [h₀, h₁])
    nlinarith only [hM]

private theorem sum_mix (ts : List Term) {a₀ s₀ a₁ s₁ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (ts.map (fun t => t.eval (x*a₀+y*a₁) (x*s₀+y*s₁))).sum ≤
      x*(ts.map (fun t => t.eval a₀ s₀)).sum + y*(ts.map (fun t => t.eval a₁ s₁)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    linarith only [term_mix t (a₀ := a₀) (s₀ := s₀) (a₁ := a₁) (s₁ := s₁) hx hy, ih]

private theorem affine_mix {a₀ a₁ b₀ b₁ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) : x*a₀ + y*a₁ ≤ x*b₀+y*b₁ :=
  add_le_add (mul_le_mul_of_nonneg_left h₀ hx) (mul_le_mul_of_nonneg_left h₁ hy)

/-- Any scale in an accepted piece has an admissible trim and the claimed mass bound. -/
theorem piece_sound {strip : Strip} {b : Piece} {a : ℝ} (hc : pieceOK strip b = true)
    (hl : (b.lo.val : ℝ) ≤ a) (hr : a ≤ b.hi.val) : ∃ s, Valid strip b.plan a s := by
  simp only [pieceOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨hk, hlen⟩, hlt⟩, h₀⟩, h₁⟩ := hc
  have hlt' : (b.lo.val : ℝ) < b.hi.val := Rat.cast_lt.mpr ((NQ.lt_iff _ _).mp hlt)
  let y := (a - b.lo.val) / ((b.hi.val : ℝ) - b.lo.val)
  let x := 1 - y
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt'.le)
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt')).mpr (by linarith))
  have hxy : x + y = 1 := by dsimp [x]; ring
  have ha : x*(b.lo.val : ℝ)+y*b.hi.val = a := by
    have h := div_mul_cancel₀ (a - b.lo.val) (sub_ne_zero_of_ne hlt'.ne')
    dsimp only [x, y]
    linarith only [h]
  obtain ⟨ht₀,hb₀,hg₀,hm₀⟩ := endpoint_sound h₀
  obtain ⟨ht₁,hb₁,hg₁,hm₁⟩ := endpoint_sound h₁
  use x*(b.trimLo.val : ℝ)+y*b.trimHi.val
  refine ⟨hk,hlen,add_nonneg (mul_nonneg hx (Rat.cast_nonneg.mpr (NQ.val_nonneg _)))
    (mul_nonneg hy (Rat.cast_nonneg.mpr (NQ.val_nonneg _))), ?_, ?_, ?_, ?_⟩
  · have h := affine_mix hx hy ht₀ ht₁
    rwa [← add_mul, hxy, one_mul] at h
  · rw [← ha]
    nlinarith only [affine_mix hx hy hb₀ hb₁, hxy]
  · intro st hst hd
    obtain ⟨h, H₀⟩ := hg₀ st hst hd
    obtain ⟨_, H₁⟩ := hg₁ st hst hd
    refine ⟨h, fun ce hce he => ?_⟩
    have HH := affine_mix hx hy (H₀ ce hce he) (H₁ ce hce he)
    rw [← ha]
    nlinarith only [HH, congrArg (· * (2 * (st.1 : ℝ) * (ce.1.val : ℝ))) hxy]
  · rw [← ha]
    unfold Plan.bound at *
    have h := affine_mix hx hy hm₀ hm₁
    rw [← add_mul, hxy, one_mul] at h
    nlinarith only [h, congrArg (· * (strip.right.val : ℝ)) hxy,
      sum_mix b.plan.terms (a₀ := (b.lo.val : ℝ)) (a₁ := (b.hi.val : ℝ))
        (s₀ := (b.trimLo.val : ℝ)) (s₁ := (b.trimHi.val : ℝ)) hx hy]

/-- The closed chain supplies a checked plan for every scale between its endpoints. -/
theorem chain_sound {strip : Strip} {finish : NQ} {start : NQ} {bs : List Piece} {a : ℝ}
    (hc : chainOK strip finish start bs = true) (hl : (start.val : ℝ) ≤ a)
    (hr : a ≤ finish.val) (hne : bs ≠ []) : ∃ p s, Valid strip p a s := by
  induction bs generalizing start with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    simp only [chainOK, Bool.and_eq_true] at hc
    obtain ⟨⟨hb,hok⟩,hrest⟩ := hc
    by_cases h : a ≤ b.hi.val
    · exact ⟨b.plan, piece_sound hok ((value_le hb).trans hl) h⟩
    · have hne' : bs ≠ [] := by
        rintro rfl
        exact h (hr.trans (value_le hrest))
      exact ih hrest (le_of_not_ge h) hne'

end Erdos361.Certificates.T1Windows
