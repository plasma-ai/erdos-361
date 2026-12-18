module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row0Ranges.Physical
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Forcing from two fibers that share one hole budget -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- A pair that pays for at most `D` holes fills its tail. Each remaining label
takes one member of its fiber, also at a cost of at most `D` holes. -/
theorem lt_of_fiber_pair_word {S : AddSubmonoid ℕ} {n x e T D K : ℕ}
    {B : Finset (ZMod e)} {α β : ZMod e} (hx : x ∈ S) (he : 0 < e) (hex : e ∣ x)
    (hn : n ∉ S) (hD : D < x / e)
    (hpair : windowHoles S x e T α + windowHoles S x e T β ≤ D)
    (hholes : ∀ c ∈ B, windowHoles S x e T c ≤ D)
    (hrest : (n : ZMod e) - (α + β) ∈ K • B) :
    (n : ℤ) < ((K : ℤ) + 2) * ((T : ℤ) - x + e) + ((K : ℤ) + 1) * (e * D) := by
  let V : ℤ := (T : ℤ) - x + e * (D + 1)
  have hsingle (c : ZMod e) (hc : c ∈ B) : A1.LabelRun S e c V 0 :=
    A1.labelRun_single he hex hD (hholes c hc)
  obtain ⟨W, hW, hWV, hrun⟩ := A1.labelRun_nsmul_mem hsingle K _ hrest
  obtain ⟨rest, hrestS, hrestW⟩ := hrun 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hrestW
  have hrestBound : (rest : ℤ) ≤ K * V := hrestW.le.trans hWV
  have hrestMod : (rest : ZMod e) = (n : ZMod e) - (α + β) := by
    rwa [← hrestW, Int.cast_natCast] at hW
  obtain ⟨u, hu⟩ := Shared.exists_windowStart he T x α
  obtain ⟨v, hv⟩ := Shared.exists_windowStart he T x β
  let H : ℕ := windowHoles S x e T α + windowHoles S x e T β
  have hH : H < x / e := hpair.trans_lt hD
  have hpairLo : 0 ≤ u + v + (e : ℤ) * H := by
    obtain ⟨m₀, _, _, hm₀⟩ := Row0Ranges.exists_mem_le_of_holes (S := S) he hex hu
      (by dsimp [H] at hH; omega)
    obtain ⟨m₁, _, _, hm₁⟩ := Row0Ranges.exists_mem_le_of_holes (S := S) he hex hv
      (by dsimp [H] at hH; omega)
    dsimp [H]
    linarith only [hm₀, hm₁, (Nat.cast_nonneg m₀ : (0 : ℤ) ≤ m₀), (Nat.cast_nonneg m₁ : (0 : ℤ) ≤ m₁)]
  have hpairHi : u + v + (e : ℤ) * H ≤ 2 * ((T : ℤ) - x + e) + e * D := by
    have hmul : (e : ℤ) * H ≤ e * D := by
      exact_mod_cast Nat.mul_le_mul_left e (show H ≤ D from hpair)
    linarith only [hu.2.2, hv.2.2, hmul]
  by_contra! hnot
  have hnRest : (rest : ℤ) + (u + v + (e : ℤ) * H) ≤ n := by
    dsimp [V] at hrestBound
    nlinarith only [hrestBound, hpairHi, hnot]
  have hre : rest ≤ n := by
    exact_mod_cast (show (rest : ℤ) ≤ n by linarith only [hnRest, hpairLo])
  have hmod : ((n - rest : ℕ) : ZMod e) = α + β := by
    rw [Nat.cast_sub hre, hrestMod]
    abel
  have hs : n - rest ∈ S := Row0Ranges.mem_of_two_fibers hx he hex hu hv hH hmod (by
    rw [Nat.cast_sub hre]
    linarith only [hnRest])
  exact hn (by simpa only [Nat.sub_add_cancel hre] using S.add_mem hs hrestS)

/-- A short word hitting the target can use a label other than the most
deficient one whenever the two partial sets overlap in more than one label. -/
theorem pair_word_of_growth {e h : ℕ} [NeZero e] {B : Finset (ZMod e)} {w b : ZMod e}
    (hw : w ∈ B) (hh : 1 ≤ h)
    (hgrow : h * B.card ≤ (h • B).card + (h - 1))
    (hroom : e < B.card + h * (B.card - 1)) :
    ∃ α ∈ B, ∃ β ∈ B, β ≠ w ∧ b - (α + β) ∈ (h - 1) • B := by
  classical
  have hr : 1 ≤ B.card := Finset.card_pos.mpr ⟨w, hw⟩
  have hmul : h * (B.card - 1) + h = h * B.card := by
    simpa only [Nat.mul_add, Nat.mul_one] using congrArg (h * ·) (Nat.sub_add_cancel hr)
  have hcard : Fintype.card (ZMod e) < (h • B).card + (B.erase w).card := by
    rw [ZMod.card, Finset.card_erase_of_mem hw]
    omega
  obtain ⟨c, hc, β, hβ, hsum⟩ := Shared.exists_add_eq_of_card_lt hcard b
  rw [show h = (h - 1) + 1 by omega, succ_nsmul] at hc
  obtain ⟨r, hr, α, hα, rfl⟩ := Finset.mem_add.mp hc
  obtain ⟨hβw, hβB⟩ := Finset.mem_erase.mp hβ
  refine ⟨α, hα, β, hβB, hβw, ?_⟩
  rw [← hsum, show r + α + β - (α + β) = r by abel]
  exact hr

/-- In the actual fixed quotient, the two selected fibers pay at most the total
holes once. A forced word of length `h + 1` then charges at most `h` copies
of the total hole budget. -/
theorem forced_pair_cost_of_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {x T : ℕ → ℕ} {a t z : ℝ} {e h : ℕ} [NeZero e]
    {B : Finset (ZMod e)} {w b : ZMod e} {a₀ : ℝ} (hP : StandingProfile U S P a₀)
    (hy : IsActualPeriod U S x a) (he : 0 < e) (hh : 1 ≤ h)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hfix : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = B)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hw : w ∈ B) (hmax : ∀ᶠ n in U, ∀ c ∈ B,
      windowHoles (S n) (x n) e (T n) c ≤ windowHoles (S n) (x n) e (T n) w)
    (hgrow : h * B.card ≤ (h • B).card + (h - 1))
    (hroom : e < B.card + h * (B.card - 1)) (hgate : (B.card : ℝ) * a - e * z < a) :
    1 ≤ ((h : ℝ) + 1) * (t - a) + h * ((B.card : ℝ) * a - e * z) := by
  classical
  obtain ⟨α, hα, β, hβ, hβw, hrest⟩ := pair_word_of_growth hw hh hgrow hroom
  let D (n : ℕ) := ∑ c ∈ B, windowHoles (S n) (x n) e (T n) c
  have hD : Tendsto (fun n => (e : ℝ) * (D n : ℝ) / n) U
      (𝓝 ((B.card : ℝ) * a - e * z)) :=
    A1.tendsto_holes he hy.tendsto hz hfix
  have hsmall := A1.eventually_lt_of_tendsto hP.le_atTop hD hy.tendsto hgate
  have hlim := A1.tendsto_runStart hP.le_atTop hT hy.tendsto hD
    ((h : ℝ) + 1) (h : ℝ) ((h : ℝ) + 1)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop
      (Eventually.of_forall fun n => by simp)
  by_contra! hcost
  have hshort := A1.eventually_lt_of_tendsto hP.le_atTop hlim hone hcost
  have hfalse : ∀ᶠ n in (U : Filter ℕ), False := by
    filter_upwards [hfix, hsmall, hshort, hb, hmax, hP.omits] with n hn hsmallN hshortN hbn hmaxN hno
    obtain ⟨-, hxS, hex, -⟩ := hn
    have hsmallNat : e * D n < x n := by exact_mod_cast hsmallN
    have hmul : e * D n < e * (x n / e) := by
      rwa [Nat.mul_div_cancel' hex]
    have hDN : D n < x n / e := Nat.lt_of_mul_lt_mul_left hmul
    have hgood : α ≠ β ∨ α ≠ w := by
      by_cases hne : α = β
      · exact Or.inr (fun h => hβw (hne.symm.trans h))
      · exact Or.inl hne
    have hpair := A1.holes_pair_le hmaxN hw hα hβ hgood
    have hholes (c : ZMod e) (hc : c ∈ B) :
        windowHoles (S n) (x n) e (T n) c ≤ D n :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
    have hlt := lt_of_fiber_pair_word (K := h - 1) hxS he hex hno hDN hpair hholes (by
      simpa only [hbn] using hrest)
    have hcast : (n : ℝ) <
        (((h - 1 : ℕ) : ℝ) + 2) * ((T n : ℝ) - x n + e) +
          (((h - 1 : ℕ) : ℝ) + 1) * (e * D n) := by exact_mod_cast hlt
    rw [Nat.cast_sub hh, Nat.cast_one] at hcast
    nlinarith only [hcast, hshortN]
  exact hfalse.exists.choose_spec

end Erdos361.Row0
