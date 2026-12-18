module

public import Erdos361.Certificates.Row6Mid.Sound
public import Erdos361.Certificates.Row6Mid.Tilings
public import Erdos361.UpperBound.Rows.Row6.PairCap
public import Erdos361.UpperBound.Rows.Row6.WindowPieces
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.SignedWindowRows
import Erdos361.UpperBound.General.TriplePurity
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 6 on the mid range

The six gaps G1–G6 of the window pieces in `[3/56, 4633/50000]` are covered by the
signed-phase cells checked by `Erdos361.Certificates.Row6Mid`. On multiples of `4620` with
`P(37/84) > 3/28` and least scale `a ≥ 1/25`, `Row6.windowPairCap` gives the pair caps at the
actual periods below `1`, which the forbidden scales need, and the trimmed pair cap at the
least scale. The rows of a checked cell hold: growth and reflect for every profile, the pure
and repeated-slot triples at the period `k x_n`, the triple rows when no saturated triple of
their index exists (`NoSat`), and the density rows otherwise: a saturated triple has an index
`e ≥ 8`, and below its purity height every member of `S_n` up to `n` is a multiple of `e`.

Each gap is one tiling, or a case split between a tiling of triple rows (no saturated triple of
index `q`) and a tiling of density rows (a saturated triple of index `q`); in G6 above
`463/5000` the density rows of index `3` meet the triple rows of index `4`. `profile_le_mid`
joins the tilings with the window pieces. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Shared Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- No saturated triple of index `q`: three least windows with tops at least `a` and summing to
at most `σ_q = 3 · 37/84 - q a` carry at most `a`. -/
def NoSat (P : ℝ → ℝ) (a : ℝ) (q : ℕ) : Prop :=
  ∀ u v w : ℝ, a ≤ u → a ≤ v → a ≤ w → u + v + w ≤ 3 * (37 / 84) - q * a →
    windowMass P a u + windowMass P a v + windowMass P a w ≤ a

/-- **The trimmed pair cap at the least scale.** Under excess at `37/84`, on multiples of
`4620` with least scale at least `1/25`, `Z_a(u) + Z_a(v) ≤ a/2 + (u + v - (1 + a)/2)₊`. -/
theorem pairTrim (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha : 1 / 25 ≤ a) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
  have hcap := leastWindowPairCap hP hclass hexcess ha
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
      (by rcases min_choice u τ with hm | hm <;> rw [hm] <;> linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

/-- A zone whose members share one class modulo `e` adds at most `1/e` of its length: if
eventually every member of `S n` in `(t₁ n, t₂ n]` has class `κ` modulo `e`, then
`e (P(t₂) - P(t₁)) ≤ t₂ - t₁`. -/
theorem mul_sub_le_of_class (hP : StandingProfile U S P a) {e : ℕ} (he : 1 ≤ e) {κ : ZMod e}
    {t₁ t₂ : ℝ} (ht : 0 ≤ t₁) (hts : t₁ ≤ t₂)
    (hcls : ∀ᶠ n in U, ∀ z ∈ S n, t₁ * n < z → (z : ℝ) ≤ t₂ * n → (z : ZMod e) = κ) :
    e * (P t₂ - P t₁) ≤ t₂ - t₁ :=
  Erdos361.mul_sub_le_of_class hP he ht hts hcls

/-- **The density rows.** If a saturated triple of index `q` exists with `σ_q ≤ 1 + a`, then
below the purity height `H_q = 1 - 3 · 37/84 + (q + 2) a` the profile grows at density at most
`1/8`. -/
theorem dens_of_sat (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 0 < a) {q : ℕ} (hsat : ¬ NoSat P a q) (hσ : 3 * (37 / 84) - q * a ≤ 1 + a) {u v : ℝ}
    (hv : a ≤ v) (hvu : v ≤ u) (hu : u ≤ 1 - 3 * (37 / 84) + (q + 2) * a) :
    P u - P v ≤ (u - v) / 8 :=
  Erdos361.dens_of_saturatedTriple hP (hclass.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn)
    ha (s := 37 / 84) hsat hσ hv hvu hu

/-- **The rows of a mid-range cell.** Under excess at `37/84`, on multiples of `4620` with least
scale at least `1/25`, at a scale of a checked group, every checked row of a cell holds when its
triple rows have no saturated triple of their index and its density rows have one. -/
theorem midRow_holds (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha : 1 / 25 ≤ a) {g : T7Phase.Group} {c : Row6Mid.Cell}
    (htq : ∀ q, c.tq = some q → NoSat P a q) (hdq : ∀ q, c.dq = some q → ¬ NoSat P a q)
    (hg : Row6Mid.groupOK g = true) (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    {row : Row6Mid.Row} (hok : row.ok g c = true) : row.Holds g c P a := by
  have h420 := hclass.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  have ht (q : ℕ) (hq : c.tq = some q) : NoSaturatedTriple P a (Row6Mid.cutoff.val : ℝ) q := by
    simpa only [NoSaturatedTriple, Row6Mid.cutoff_val, NoSat] using htq q hq
  have hd (q : ℕ) (hq : c.dq = some q) : ¬ NoSaturatedTriple P a (Row6Mid.cutoff.val : ℝ) q := by
    simpa only [NoSaturatedTriple, Row6Mid.cutoff_val, NoSat] using hdq q hq
  exact signedWindowRow_holds hP h420 (by linarith only [ha]) (pairTrim hP hclass hexcess ha)
    ht hd hg hlo hhi hok

/-- **A tiling of the mid range.** Under excess at `37/84`, on multiples of `4620` with least
scale at least `1/25`, a tiling holding `a` in a branch that holds contradicts the excess. -/
theorem tiling_false (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha : 1 / 25 ≤ a) {lo hi : NQ} {tq dq : Option ℕ}
    {cells : List (T7Phase.Group × Row6Mid.Cell)} (ht : Row6Mid.Tiling lo hi tq dq cells)
    (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ)) (htq : ∀ q, tq = some q → NoSat P a q)
    (hdq : ∀ q, dq = some q → ¬ NoSat P a q) : False := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun n h => (by norm_num : 420 ∣ 4620).trans h
  have hrowsok {g : T7Phase.Group} {c : Row6Mid.Cell} (hc : c.ok g = true) :
      ∀ r ∈ c.rows, r.1.ok g c = true := by
    simp only [Row6Mid.Cell.ok, Row6Mid.Cell.okAt, Bool.and_eq_true, List.all_eq_true] at hc
    exact hc.1.1.1.1.1.1
  have h := Row6Mid.Tiling.sound hP (fun y Y hy hY => windowPairCap hP hclass hexcess ha hy hY)
    h420 ht hlo hhi fun g c hg hc hctq hcdq hglo hghi r hr =>
      midRow_holds hP hclass hexcess ha (fun q hq => htq q (hctq.symm.trans hq))
        (fun q hq => hdq q (hcdq.symm.trans hq)) hg hglo hghi (hrowsok hc r hr)
  rw [Row6Mid.cutoff_val, Row6Mid.bench_val] at h
  linarith

/-- **The gaps.** Under excess at `37/84`, on multiples of `4620`, no least scale lies in the six
gaps G1–G6 of the window pieces. -/
theorem gaps_false (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84))
    (ha : (3 / 56 ≤ a ∧ a ≤ 1 / 18) ∨ (3 / 49 ≤ a ∧ a ≤ 4 / 63) ∨ (2 / 27 ≤ a ∧ a ≤ 19 / 252) ∨
      (23 / 294 ≤ a ∧ a ≤ 783 / 10000) ∨ (3 / 35 ≤ a ∧ a ≤ 19 / 210) ∨
      (23 / 252 ≤ a ∧ a ≤ 4633 / 50000)) : False := by
  have ha₀ : 1 / 25 ≤ a := by rcases ha with h | h | h | h | h | h <;> linarith [h.1]
  have tile := @tiling_false U S P a hP hclass hexcess ha₀
  have plain : ∀ q, (none : Option ℕ) = some q → NoSat P a q := fun _ h => nomatch h
  have plain' : ∀ q, (none : Option ℕ) = some q → ¬ NoSat P a q := fun _ h => nomatch h
  have triple {q : ℕ} (h : NoSat P a q) : ∀ q', some q = some q' → NoSat P a q' := by
    rintro _ ⟨⟩
    exact h
  have dens {q : ℕ} (h : ¬ NoSat P a q) : ∀ q', some q = some q' → ¬ NoSat P a q' := by
    rintro _ ⟨⟩
    exact h
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact tile Row6Mid.tiling_g1_ok (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith) plain plain'
  · exact tile Row6Mid.tiling_g2_ok (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith) plain plain'
  · rcases le_or_gt a (149 / 2000) with h₃ | h₃
    · exact tile Row6Mid.tiling_g3_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain plain'
    by_cases h4 : NoSat P a 4
    · exact tile Row6Mid.tiling_g3t4_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h4) plain'
    · exact tile Row6Mid.tiling_g3d4_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h4)
  · by_cases h4 : NoSat P a 4
    · exact tile Row6Mid.tiling_g4t4_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h4) plain'
    · exact tile Row6Mid.tiling_g4d4_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h4)
  · by_cases h3 : NoSat P a 3
    · exact tile Row6Mid.tiling_g5t3_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h3) plain'
    · exact tile Row6Mid.tiling_g5d3_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h3)
  · by_cases h3 : NoSat P a 3
    · exact tile Row6Mid.tiling_g6t3_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h3) plain'
    rcases le_or_gt a (463 / 5000) with h₃ | h₃
    · exact tile Row6Mid.tiling_g6d3_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h3)
    by_cases h4 : NoSat P a 4
    · exact tile Row6Mid.tiling_g6dt34_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) (triple h4) (dens h3)
    · exact tile Row6Mid.tiling_g6d4_ok (by norm_num [NQ.val, NQ.den]; linarith)
        (by norm_num [NQ.val, NQ.den]; linarith) plain (dens h4)

/-- **Row 6 on the mid range.** On multiples of `4620`, every least scale in `[1/24, 783/10000]`
or `[4/49, 4633/50000]` gives `P(37/84) ≤ 3/28`: the window pieces and the gaps cover both. -/
theorem profile_le_mid (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : (1 / 24 ≤ a ∧ a ≤ 783 / 10000) ∨ (4 / 49 ≤ a ∧ a ≤ 4633 / 50000)) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hw := fun h => not_le.mpr hexcess (profile_le_windowPieces hP hclass (a := a) h)
  have hg := gaps_false hP hclass hexcess
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases le_or_gt a (3 / 70) with h | h
    · exact hw (by left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 23) with h | h
    · exact hw (by right; left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 357) with h | h
    · exact hw (by (iterate 2 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 21) with h | h
    · exact hw (by (iterate 3 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 315) with h | h
    · exact hw (by (iterate 4 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (3 / 56) with h | h
    · exact hw (by (iterate 5 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 18) with h | h
    · exact hg (by left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 273) with h | h
    · exact hw (by (iterate 6 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (3 / 49) with h | h
    · exact hw (by (iterate 7 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (4 / 63) with h | h
    · exact hg (by right; left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 15) with h | h
    · exact hw (by (iterate 8 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 231) with h | h
    · exact hw (by (iterate 9 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (1 / 14) with h | h
    · exact hw (by (iterate 10 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (2 / 27) with h | h
    · exact hw (by (iterate 11 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (19 / 252) with h | h
    · exact hg (by (iterate 2 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (23 / 294) with h | h
    · exact hw (by (iterate 12 right); left; exact ⟨by linarith, by linarith⟩)
    exact hg (by (iterate 3 right); left; exact ⟨by linarith, by linarith⟩)
  · rcases le_or_gt a (1 / 12) with h | h
    · exact hw (by (iterate 13 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (16 / 189) with h | h
    · exact hw (by (iterate 14 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (3 / 35) with h | h
    · exact hw (by (iterate 15 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (19 / 210) with h | h
    · exact hg (by (iterate 4 right); left; exact ⟨by linarith, by linarith⟩)
    rcases le_or_gt a (23 / 252) with h | h
    · exact hw (by (iterate 16 right); exact ⟨by linarith, by linarith⟩)
    exact hg (by (iterate 5 right); exact ⟨by linarith, by linarith⟩)

end Erdos361.Row6
