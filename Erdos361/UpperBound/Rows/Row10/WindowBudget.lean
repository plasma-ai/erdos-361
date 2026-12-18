module

public import Erdos361.Certificates.T1Windows.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Summing the ordinary reverse-window rows -/

@[expose] public section

namespace Erdos361.Row10

open Certificates Certificates.T1Windows

/-- The prefix above the least element has at most its available physical length. -/
theorem windowPrefix_packing {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile l S P a) (t : ℝ) :
    P t ≤ max 0 (t - a) := by
  by_cases ht : t ≤ a
  · rw [Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale t ht]
    exact le_max_left _ _
  · have hb := Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale a le_rfl
    have h := Shared.profile_sub_le hP.toIsProfile (le_of_not_ge ht)
    rw [hb, sub_zero] at h
    exact h.trans (le_max_right _ _)

/-- The signed cutoff at window index `i`. -/
private noncomputable def atIndex (s a i : ℝ) := s - i * a

/-- The masses of the two wings telescope, even for cutoffs below zero. -/
private theorem sumWings (P : ℝ → ℝ) (s a k : ℝ) (ds : List ℕ) (start : ℕ) :
    ((ds.zipIdx start).map (fun st =>
      windowMass P a (atIndex s a (k - 1 - st.2)) + windowMass P a (atIndex s a st.2))).sum =
    (P (atIndex s a (k - start - ds.length)) - P (atIndex s a (k - start))) +
    (P (atIndex s a start) - P (atIndex s a (start + ds.length))) := by
  induction ds generalizing start with
  | nil => simp
  | cons d ds ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    rw [ih]
    simp only [windowMass, atIndex, Nat.cast_add, Nat.cast_one]
    ring_nf

/-- An upper bound from the ordinary paired slots, the central slot, the residual prefix and
the cost of trimming. The pair hypotheses use signed cutoffs in both slots. -/
theorem windowPlan_bound {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s c : ℝ} (hP : StandingProfile l S P a) (hs : s ≤ c)
    (p : Plan) (hlen : p.pairs.length = p.k / 2)
    (hp : ∀ st ∈ p.pairs.zipIdx ((p.k + 1) / 2),
      windowMass P a (s - ((p.k : ℝ) - 1 - st.2) * a) +
      windowMass P a (s - st.2 * a) ≤ (pairTerm st.2 st.1).eval a s)
    (hm : p.k % 2 = 1 → windowMass P a (s - ((p.k / 2 : ℕ) : ℝ) * a) ≤
      if p.centralPacking then max 0 (s - ((((p.k / 2 : ℕ) : ℝ) + 1) * a)) else 2 * a / 7) :
    P c ≤ p.bound c a s := by
  let z := p.pairs.zipIdx ((p.k + 1) / 2)
  have H : (z.map (fun st => windowMass P a (atIndex s a ((p.k : ℝ)-1-st.2)) +
      windowMass P a (atIndex s a st.2))).sum ≤
      (z.map (fun st => (pairTerm st.2 st.1).eval a s)).sum := by
    have aux (xs : List (ℕ × ℕ)) (hmem : ∀ x ∈ xs, x ∈ z) :
        (xs.map (fun st => windowMass P a (atIndex s a ((p.k : ℝ)-1-st.2)) +
        windowMass P a (atIndex s a st.2))).sum ≤
          (xs.map (fun st => (pairTerm st.2 st.1).eval a s)).sum := by
      induction xs with
      | nil => simp
      | cons d xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hp d (hmem d (by simp))) (ih (fun x hx => hmem x (by simp [hx])))
    exact aux z (fun _ => id)
  change (_ ≤ ((p.pairs.zipIdx ((p.k + 1) / 2)).map _).sum) at H
  rw [show z = p.pairs.zipIdx ((p.k + 1) / 2) from rfl, sumWings, hlen] at H
  have hres := windowPrefix_packing hP (s - (p.k : ℝ) * a)
  have hclip := Shared.profile_sub_le hP.toIsProfile hs
  let m := p.k / 2
  have heq (h : p.k % 2 = 0) : p.k = m + m := by dsimp [m]; omega
  have hoeq (h : p.k % 2 ≠ 0) : p.k = m + m + 1 := by dsimp [m]; omega
  have hz : s - (p.k : ℝ)*a-a = s - ((p.k : ℝ)+1)*a := by ring
  rw [hz] at hres
  by_cases he : p.k % 2 = 0
  · have hhalf : (p.k+1)/2 = m := by dsimp [m]; omega
    have hk : (p.k : ℝ) = (m : ℝ) + m := by exact_mod_cast heq he
    simp [Plan.bound, Plan.terms, he, Function.comp_def, Term.eval, NQ.val_ofNat, hhalf] at H ⊢
    simp only [← show m = p.k / 2 from rfl, atIndex, hk] at H hres ⊢
    ring_nf at H hres ⊢
    linarith only [H, hres, hclip]
  · have ho : p.k % 2 = 1 := by omega
    have hhalf : (p.k+1)/2 = m+1 := by dsimp [m]; omega
    have hk : (p.k : ℝ) = (m : ℝ) + m + 1 := by exact_mod_cast hoeq he
    have hcentral := hm ho
    cases hpack : p.centralPacking <;>
      simp [Plan.bound, Plan.terms, he, hpack, Function.comp_def, Term.eval, NQ.val_ofNat,
        NQ.val_ofFrac, windowMass, hhalf] at H hcentral ⊢ <;>
      simp only [← show m = p.k / 2 from rfl, atIndex, hk]
        at H hcentral hres ⊢ <;> ring_nf at H hcentral hres ⊢ <;>
        linarith only [H, hcentral, hres, hclip]

end Erdos361.Row10
