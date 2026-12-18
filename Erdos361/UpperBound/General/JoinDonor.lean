module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The donor at a join cutoff

At the join `u = 59/140` the benchmark is `1/10`. Rows 5 and 23 use a general cutoff `σ` and
benchmark `B` with `P(σ) > B`. With `t = (1 + 2a)/3`, `q = (1 - 4a)/3` and the vacancy
`L = (σ - t) - P(σ) + P(t)` of the shell `(t n, σ n]`, the pure triple of period `2 x_n` gives
`P(q) > c₀ + L` for `c₀ = B - σ + 1/3`. Lev's limiting block of the donor `D_n` then packs its
type, and a word `h D_n + g_n` on the class of `n` cannot straddle `n`. The words exclude the
donor types `(1,1)`, `(1,2)`, `(1,3)` and `(4,1)` on parts of `[23/196, 25/196]` at the join. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared

/-- The vacancy `L = (σ - t) - P(σ) + P(t)` of the shell `(t n, σ n]`, `t = (1 + 2a)/3`. -/
noncomputable def shellVacancy (P : ℝ → ℝ) (σ a : ℝ) : ℝ :=
  (σ - (1 + 2 * a) / 3) - P σ + P ((1 + 2 * a) / 3)

/-- The donor has eventual difference step `d` and Lev parameter `j`. -/
def DonorType (U : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (d j : ℕ) : Prop :=
  ∀ᶠ n in U, differenceStep (donor (S n) n) (leastPositive (S n)) = d ∧
    levParameter (((donor (S n) n).sup id - leastPositive (S n)) / d) (donor (S n) n).card = j

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Donor entry at a general cutoff.** On eventual multiples of 420, excess `P(σ) > B` with
`1/9 ≤ a ≤ 1/4` and `t ≤ σ` gives `P(t) - P(q) ≤ 2a/3`, `L ≥ 0` and `P(q) > c₀ + L` for
`c₀ = B - σ + 1/3`. -/
theorem joinDonorEntry (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 1 / 4) (ht : (1 + 2 * a) / 3 ≤ σ) :
    P ((1 + 2 * a) / 3) - P ((1 - 4 * a) / 3) ≤ 2 * a / 3 ∧ 0 ≤ shellVacancy P σ a ∧
      B - σ + 1 / 3 + shellVacancy P σ a < P ((1 - 4 * a) / 3) := by
  have hy : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    refine ⟨Eventually.of_forall ?_, ?_, by linarith⟩
    · intro n
      classical
      have hx : leastPositive (S n) ∈ S n := by
        by_cases h : {x : ℕ | 0 < x ∧ x ∈ S n}.Nonempty
        · exact (Nat.sInf_mem h).2
        · rw [Set.not_nonempty_iff_eq_empty] at h
          simp [leastPositive, h]
      simpa only [two_mul] using (S n).add_mem hx hx
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul hP.scale
  have htriple := pureTriple U S P a _ (2 * a) ((1 + 2 * a) / 3) hP h420 hy
    (by linarith) (by linarith) (by linarith)
  have hql : (1 + 2 * a) / 3 - 2 * a = (1 - 4 * a) / 3 := by ring
  rw [windowMass, hql] at htriple
  have hsite := profile_sub_le hP.toIsProfile ht
  unfold shellVacancy
  exact ⟨htriple, by linarith, by linarith⟩

/-- **The donor type at a join.** A donor of positive mass and eventual type `(d, j)` has
`d, j ≥ 1`, `d j p ≤ w ≤ d (j + 1) p` and `β ≤ q`, where `w = β - a`. -/
theorem donorType_bounds (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {d j : ℕ} (hType : DonorType U S d j) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    1 ≤ d ∧ 1 ≤ j ∧ d * j * P ((1 - 4 * a) / 3) ≤ β - a ∧
      β - a ≤ d * (j + 1) * P ((1 - 4 * a) / 3) ∧ β ≤ (1 - 4 * a) / 3 := by
  obtain ⟨-, hd, hj, -, hlo, hhi, -, -⟩ := donorLevBlock hP ha₀ ha hp hType hβ
  refine ⟨hd, hj, hlo, hhi, le_of_tendsto_of_tendsto hβ
    (donorUpperCutoff_tendsto hP.le_atTop hP.scale ha) ?_⟩
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (donorSup_le_cutoff (S n) n)) (Nat.cast_nonneg n)

/-- **The block test.** Let the donor have positive mass `p` and eventual type `(d, j)`, and let
`g_n ∈ S_n` with `g_n/n → γ`. If eventually `n ≡ h x_n + g_n (mod d)` with `h ≥ 2j`, the shifted
word `h D_n + g_n` does not straddle `n`: `A_h + γ ≥ 1` or `Z_h + γ ≤ 1`, with
`A_h = h a + 2 j w - j (j + 1) d p` and `Z_h = h a + (h - 2j) w + j (j + 1) d p`. -/
theorem donorWord_omitted (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {d j : ℕ} (hType : DonorType U S d j) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    {h : ℕ} (hh : 2 * j ≤ h) {g : ℕ → ℕ} {γ : ℝ} (hg : ∀ᶠ n in U, g n ∈ S n)
    (hgγ : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 γ))
    (hclass : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((h * leastPositive (S n) + g n : ℕ) : ZMod d)) :
    1 ≤ h * a + 2 * j * (β - a) - j * (j + 1) * d * P ((1 - 4 * a) / 3) + γ ∨
      h * a + (h - 2 * j) * (β - a) + j * (j + 1) * d * P ((1 - 4 * a) / 3) + γ ≤ 1 := by
  classical
  obtain ⟨ρ, -, -, hρ, -, -, hfill, hlim⟩ := donorLevBlock hP ha₀ ha hp hType hβ
  by_contra hno
  push Not at hno
  obtain ⟨hA, hZ⟩ := hno
  set lo := fun n => leastPositive (S n)
  set hi := fun n => (donor (S n) n).sup id
  set γn := fun n => levEndpoint (((donor (S n) n).sup id - leastPositive (S n)) / d)
    (donor (S n) n).card
  obtain ⟨hAlim, hZlim⟩ := hlim h
  have hAlim' := hAlim.add hgγ
  have hZlim' := hZlim.add hgγ
  have hhit := strictStraddle U S d
    (fun n => ((h * lo n + d * γn n : ℕ) : ℝ) + g n)
    (fun n => ((h * hi n : ℕ) : ℝ) - ((d * γn n : ℕ) : ℝ) + g n) _ _ hP.le_atTop
    (hAlim'.congr fun n => by rw [add_div]) (hZlim'.congr fun n => by rw [add_div, sub_div])
    hA hZ (by
      filter_upwards [hfill h hh, hρ, hclass, hg] with n hfn hρn hcn hgn
      intro z hzA hzZ hz
      have hgz : g n ≤ z := by
        have : (g n : ℝ) ≤ z := by
          have := Nat.cast_nonneg (α := ℝ) (h * lo n + d * γn n)
          linarith
        exact_mod_cast this
      obtain ⟨z', rfl⟩ := Nat.exists_eq_add_of_le' hgz
      have hz'S : z' ∈ S n := by
        refine mem_of_mem_nsmul (fun x hx => (Finset.mem_filter.mp hx).2) (hfn z' ?_ ?_ ?_)
        · have hc : ((z' + g n : ℕ) : ZMod d) = ((h * lo n + g n : ℕ) : ZMod d) :=
            hz.trans hcn
          push_cast at hc
          rw [← hρn]
          exact add_right_cancel hc
        · have : ((h * lo n + d * γn n : ℕ) : ℝ) ≤ z' := by push_cast at hzA ⊢; linarith
          exact_mod_cast this
        · have : ((z' + d * γn n : ℕ) : ℝ) ≤ ((h * hi n : ℕ) : ℝ) := by
            push_cast at hzZ ⊢
            linarith
          exact_mod_cast this
      exact (S n).add_mem hz'S hgn)
  obtain ⟨n, hn, hn'⟩ := (hhit.and hP.omits).exists
  exact hn' hn

end Erdos361
