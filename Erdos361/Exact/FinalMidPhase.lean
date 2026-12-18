module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.SignedWindowRows
import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.Shared.Window
import Erdos361.Exact.FinalMidPhaseSound
import Erdos361.Exact.FinalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The six signed-phase intervals at the final switch

The full pair cap yields the trimmed pair row at the least scale.
Split the checked tilings according to saturation of triples of indices
three and four.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Certificates Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem trim_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : 1 / 25 ≤ a) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
  have hcap := final_leastWindowPairCap hP hclass hm ha
  have hx := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  -- Trim the cutoffs down to the budget, at unit cost per unit of length.
  rcases le_or_gt (u + v) ((1 + a) / 2) with h | h
  · rw [max_eq_left (by linarith)]
    linarith [hcap u v hu hv (by linarith)]
  · set τ := u + v - (1 + a) / 2 with hτ
    have hmin0 : 0 ≤ min u τ := le_min hu (by linarith)
    have h₁ := hLip (u - min u τ) u (by linarith)
    have h₂ := hLip (v - (τ - min u τ)) v (by linarith [min_le_left u τ, min_le_right u τ])
    have h₃ := hcap (u - min u τ) (v - (τ - min u τ)) (by linarith [min_le_left u τ])
      (by rcases min_choice u τ with hmin | hmin <;> rw [hmin] <;> linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

private theorem mid_row (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : 1 / 25 ≤ a) {g : T7Phase.Group} {c : Row6Mid.Cell}
    (htq : ∀ q, c.tq = some q → NoSat P a q) (hdq : ∀ q, c.dq = some q → ¬ NoSat P a q)
    (hg : Row6Mid.groupOK g = true) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {row : Row6Mid.Row} (hok : row.ok g c = true) : row.Holds g c P a := by
  have h420 := hclass.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  have ht (q : ℕ) (hq : c.tq = some q) : NoSaturatedTriple P a (Row6Mid.cutoff.val : ℝ) q := by
    simpa only [NoSaturatedTriple, Row6Mid.cutoff_val, NoSat] using htq q hq
  have hd (q : ℕ) (hq : c.dq = some q) : ¬ NoSaturatedTriple P a (Row6Mid.cutoff.val : ℝ) q := by
    simpa only [NoSaturatedTriple, Row6Mid.cutoff_val, NoSat] using hdq q hq
  exact signedWindowRow_holds hP h420 (by linarith only [ha]) (trim_eq hP hclass hm ha)
    ht hd hg hlo hhi hok

private theorem tiling_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : 1 / 25 ≤ a) {lo hi : NQ} {tq dq : Option ℕ}
    {cells : List (T7Phase.Group × Row6Mid.Cell)} (ht : Row6Mid.Tiling lo hi tq dq cells)
    (hs : cells.all Row6Mid.strictCost = true)
    (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ)) (htq : ∀ q, tq = some q → NoSat P a q)
    (hdq : ∀ q, dq = some q → ¬ NoSat P a q) : False := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun n h => (by norm_num : 420 ∣ 4620).trans h
  have hrowsok {g : T7Phase.Group} {c : Row6Mid.Cell} (hc : c.ok g = true) :
      ∀ r ∈ c.rows, r.1.ok g c = true := by
    simp only [Row6Mid.Cell.ok, Row6Mid.Cell.okAt, Bool.and_eq_true, List.all_eq_true] at hc
    exact hc.1.1.1.1.1.1
  apply Row6Mid.Tiling.strict hP (fun _ _ hy _ => final_windowPairCap hP hclass hm ha hy)
    h420 ht hs hm hlo hhi
  exact fun _ _ hg hc hctq hcdq hglo hghi r hr =>
    mid_row hP hclass hm ha (fun q hq => htq q (hctq.symm.trans hq))
      (fun q hq => hdq q (hcdq.symm.trans hq)) hg hglo hghi (hrowsok hc r hr)

/-- Equality excludes all six gaps between the window pieces. -/
theorem final_mid_phase (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28)
    (ha : (3 / 56 ≤ a ∧ a ≤ 1 / 18) ∨ (3 / 49 ≤ a ∧ a ≤ 4 / 63) ∨ (2 / 27 ≤ a ∧ a ≤ 19 / 252) ∨
      (23 / 294 ≤ a ∧ a ≤ 783 / 10000) ∨ (3 / 35 ≤ a ∧ a ≤ 19 / 210) ∨
      (23 / 252 ≤ a ∧ a ≤ 4633 / 50000)) : False := by
  have ha₀ : 1 / 25 ≤ a := by rcases ha with h | h | h | h | h | h <;> linarith [h.1]
  have tile := @tiling_eq U S P a hP hclass hm ha₀
  have plain : ∀ q, (none : Option ℕ) = some q → NoSat P a q := fun _ h => nomatch h
  have plain' : ∀ q, (none : Option ℕ) = some q → ¬ NoSat P a q := fun _ h => nomatch h
  have triple {q : ℕ} (h : NoSat P a q) : ∀ q', some q = some q' → NoSat P a q' := by
    rintro _ ⟨⟩
    exact h
  have dens {q : ℕ} (h : ¬ NoSat P a q) : ∀ q', some q = some q' → ¬ NoSat P a q' := by
    rintro _ ⟨⟩
    exact h
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact tile Row6Mid.tiling_g1_ok Row6Mid.tiling_g1_strict
      (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith) plain plain'
  · exact tile Row6Mid.tiling_g2_ok Row6Mid.tiling_g2_strict
      (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith) plain plain'
  · rcases le_or_gt a (149 / 2000) with h₃ | h₃
    · exact tile Row6Mid.tiling_g3_ok Row6Mid.tiling_g3_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain plain'
    by_cases h4 : NoSat P a 4
    · exact tile Row6Mid.tiling_g3t4_ok Row6Mid.tiling_g3t4_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h4) plain'
    · exact tile Row6Mid.tiling_g3d4_ok Row6Mid.tiling_g3d4_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h4)
  · by_cases h4 : NoSat P a 4
    · exact tile Row6Mid.tiling_g4t4_ok Row6Mid.tiling_g4t4_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h4) plain'
    · exact tile Row6Mid.tiling_g4d4_ok Row6Mid.tiling_g4d4_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h4)
  · by_cases h3 : NoSat P a 3
    · exact tile Row6Mid.tiling_g5t3_ok Row6Mid.tiling_g5t3_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h3) plain'
    · exact tile Row6Mid.tiling_g5d3_ok Row6Mid.tiling_g5d3_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h3)
  · by_cases h3 : NoSat P a 3
    · exact tile Row6Mid.tiling_g6t3_ok Row6Mid.tiling_g6t3_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h3) plain'
    rcases le_or_gt a (463 / 5000) with h₃ | h₃
    · exact tile Row6Mid.tiling_g6d3_ok Row6Mid.tiling_g6d3_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h3)
    by_cases h4 : NoSat P a 4
    · exact tile Row6Mid.tiling_g6dt34_ok Row6Mid.tiling_g6dt34_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h4) (dens h3)
    · exact tile Row6Mid.tiling_g6d4_ok Row6Mid.tiling_g6d4_strict
        (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h4)

end Erdos361.Reciprocal
