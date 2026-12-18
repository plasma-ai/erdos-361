module

public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith

/-! # Rank occupancy under a fixed residue tail in the R40 arguments -/

@[expose] public section

open Filter
open scoped BigOperators
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row16

/-- Given a tail support of size at least `e-k`, the labels with cost strictly
below `t` have a cardinality bound from an actual omitted stabilizer quotient.
This includes the single zero tail by taking `k=e-1`. -/
theorem r40_rank_occupancy {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a H t : ℝ} {e h k : ℕ} {b : ZMod e} {T E : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (he : 0 < e) (hh : 0 < h) (hH : 0 ≤ H)
    (hbudget : (h : ℝ) * t ≤ 1 - H)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hT₀ : 0 ∈ T) (hE₀ : 0 ∈ E) (hT : e - k ≤ T.card)
    (htail : ∀ r ∈ T, LabelTail U S e r H)
    (hcost : ∀ r ∈ E, ∃ c < t, LabelCost U S e r c) :
    ∃ f : ℕ, 0 < f ∧ f ∣ e ∧ f ≤ k ∧ (∀ᶠ n in U, ¬ (e / f) ∣ n) ∧
      E.card ≤ f * (1 + (k / f - 1) / h) := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  let A : Fin (h + 1) → Finset (ZMod e) := Fin.cons T (fun _ : Fin h => E)
  have hzero (i : Fin (h + 1)) : 0 ∈ A i := by
    refine Fin.cases ?_ ?_ i
    · exact hT₀
    · exact fun _ => hE₀
  have hmiss : b ∉ sumFinset A := by
    intro hhit
    obtain ⟨w, hw, hsum⟩ := (mem_sumFinset_iff _ _).mp hhit
    have hw₀ : w 0 ∈ T := hw 0
    have hwE (i : Fin h) : w i.succ ∈ E := hw i.succ
    choose c hct hc using fun i => hcost (w i.succ) (hwE i)
    have hF := labelTail_add_labelCost hH (htail _ hw₀) (labelCost_sum hc)
    rw [Fin.sum_univ_succ] at hsum
    rw [hsum] at hF
    let i₀ : Fin h := ⟨0, hh⟩
    have hsum_lt : ∑ i : Fin h, c i < (h : ℝ) * t := by
      have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin h)))
        (fun i _ => (hct i).le) ⟨i₀, Finset.mem_univ _, hct i₀⟩
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hlt
    linarith only [one_le_of_labelTail_target hP hb hF, hsum_lt, hbudget]
  obtain ⟨d, hdvd, hd, hpre, _, _, hfull, hsize⟩ :=
    Shared.kneserZModQuotient e (h + 1) A (by omega) (fun i => ⟨0, hzero i⟩)
  let _ : NeZero d := ⟨hd.ne'⟩
  let f := e / d
  have hfd : f * d = e := Nat.div_mul_cancel hdvd
  have hf : 0 < f := Nat.div_pos (Nat.le_of_dvd he hdvd) hd
  have hfe : f ∣ e := ⟨d, hfd.symm⟩
  have hefd : e / f = d := by rw [← hfd, Nat.mul_div_cancel_left _ hf]
  let π : ZMod e → ZMod d := ZMod.cast
  let B₀ := T.image π
  let B₁ := E.image π
  have hK : B₀.card + h * B₁.card + 2 ≤ d + (h + 1) := by
    simpa only [B₀, B₁, π, A, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hfull b hmiss
  have hB₀ : e - k ≤ B₀.card * f := by
    apply hT.trans
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_assoc, hfd]
    simpa only [B₀, π, A, Fin.cons_zero] using hsize 0
  have hB₁ : E.card ≤ B₁.card * f := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_assoc, hfd]
    let i : Fin h := ⟨0, hh⟩
    simpa only [B₁, π, A, Fin.cons_succ] using hsize i.succ
  have hB₁₀ : 1 ≤ B₁.card := Finset.card_pos.mpr ⟨π 0, Finset.mem_image_of_mem _ hE₀⟩
  have hB₀d : B₀.card ≤ d := by
    have hh := Finset.card_le_univ B₀
    rwa [ZMod.card] at hh
  have hfdiff : (d - B₀.card) * f + B₀.card * f = e := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hB₀d, Nat.mul_comm, hfd]
  have hleft : d - B₀.card ≤ k / f :=
    (Nat.le_div_iff_mul_le hf).mpr (by omega)
  have hhrank : (B₁.card - 1) * h + 1 ≤ k / f := by
    have hre : (B₁.card - 1) * h + h = h * B₁.card := by
      nth_rw 2 [← Nat.one_mul h]
      rw [← Nat.add_mul, Nat.sub_add_cancel hB₁₀, Nat.mul_comm]
    omega
  have hfk : f ≤ k := by
    have hh' : 1 ≤ k / f := by omega
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hf).mp hh'
  have hBound := (Nat.le_div_iff_mul_le hh).mpr (show (B₁.card - 1) * h ≤ k / f - 1 by omega)
  have hcompl : ∀ᶠ n in U, ¬ (e / f) ∣ n := by
    filter_upwards [hb] with n hn hdiv
    have hmod : ((b.cast : ZMod d)) = 0 := by
      rw [← hn, ZMod.cast_natCast hdvd, ZMod.natCast_eq_zero_iff]
      rwa [hefd] at hdiv
    apply hmiss ((hpre b).mpr _)
    rw [hmod]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨0, fun i => Finset.mem_image.mpr ⟨0, hzero i, ZMod.cast_zero⟩, by simp⟩
  exact ⟨f, hf, hfe, hfk, hcompl, hB₁.trans (by
    rw [Nat.mul_comm f]; exact Nat.mul_le_mul_right _ (by omega))⟩

end Erdos361.Row16
