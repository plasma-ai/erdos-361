module

public import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.GapVacancies
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PurePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pure window rows for Row 25

Every pure row used by the High duals has period equal to the minimum
and target equal to the original omitted integer. A large-order word
gives the Kneser rate. At fixed order the packing and the cost of a
forced word bound the window mass.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The rank and physical estimates supplied by a fixed pure-window quotient. -/
structure HighPureBounds (a t m : ℝ) (h e r : ℕ) : Prop where
  order_pos : 0 < e
  order_omits : ¬ e ∣ 4620
  rank_pos : 1 ≤ r
  rank_le : h * (r - 1) + 2 ≤ e
  rank_even : Even h → h * (r - 1) + 2 + high_fixedPoints e ≤ e
  low_rank : (e = 8 ∨ e = 9) → 6 ≤ h → r = 1
  packing : m * e ≤ r * min a (t - a)
  forced : ∀ H : ℕ, 2 ≤ H → H ≤ 2 * h →
    (e < H * (r - 1) + 2 ∨ Even H ∧ e < H * (r - 1) + 2 + high_fixedPoints e) →
    (r : ℝ) * a - e * m < a / 2 →
    1 ≤ (H : ℝ) * (t + ((r : ℝ) - 1) * a - e * m)

/-- A pure window above the growing-order rate admits the fixed-order
rank and physical estimates. -/
theorem high_pureBounds (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) {t : ℝ} (ht : a ≤ t) {h : ℕ} (hh : 0 < h)
    (hbudget : (h : ℝ) * t ≤ 1 + a) (hlarge : a / (h : ℝ) < windowMass P a t) :
    ∃ e r : ℕ, HighPureBounds a t (windowMass P a t) h e r := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  obtain ⟨e, T, b, w, B, he, hD, _, hrank, hodd, heven, h0, _, hmiss, hgrow, hT, hmass, hfix⟩ :=
    Row3.exists_powerIndexOn (β := 1 / (h : ℝ)) hP hx h4620 (by decide) hh
      (by rw [mul_one_div_cancel hhR]) (ha.le.trans ht) hbudget
      (by simpa only [one_div_mul_eq_div] using hlarge)
  let _ : NeZero e := ⟨he.ne'⟩
  have hr : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hrmul (k : ℕ) : k * (B.card - 1) + k = k * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hr]
  have hbB : b ∉ B := fun hb => hmiss (by
    simpa using Row3.natCast_mul_mem_nsmul h0 hb (i := 1) hh)
  have hb0 : b ≠ 0 := fun h => hbB (h.symm ▸ h0)
  obtain ⟨n, hDn, hbn⟩ := (h4620.and (hfix.mono fun _ hn => hn.1)).exists
  have hbnEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hDn)
  have hdiv : Nat.gcd 4620 e ∣ b.val := by
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hDn)
  have hfixed := hfix.mono fun _ hn =>
    And.intro hn.2.1 (And.intro hn.2.2.1 (And.intro hn.2.2.2.1 hn.2.2.2.2.1))
  have hpacking := high_window_le_of_support hP ha.le ha.le ht hT
    (hfixed.mono fun _ hn => hn.2.2)
  have hphysical := Row0.forced_cost_of_reserve hP hx he hT ht hmass hfixed
    (hfix.mono fun _ hn => hn.1) h0 hbB (v := fun _ => 0) (fee := 0)
    (by simp) (Eventually.of_forall fun _ => by positivity)
  refine ⟨e, B.card, he, hD, hr, by have := hrmul h; omega, ?_, ?_, hpacking, ?_⟩
  · intro hev
    unfold high_fixedPoints
    rcases Nat.mod_two_eq_zero_or_one e with hp | hp
    · have := heven hev hp
      have := hrmul h
      omega
    · have := hodd hev hp
      have := hrmul h
      omega
  · intro he' hh'
    exact high_short_rank (h := h) (k := 0) hb0 hdiv h0 (Finset.Subset.refl _)
      (by simpa using hmiss) he' (by simpa using hh')
  · intro H hH hHh hcredit hholes
    have hhit : b ∈ H • B := by
      rcases hcredit with hcard | ⟨hEven, hcard⟩
      · let k := H / 2
        let l := H - k
        have hsum : k + l = H := by dsimp [k, l]; omega
        rw [← hsum]
        apply Row0.mem_add_power_of_growth
          (hgrow k (by dsimp [k]; omega) (by dsimp [k]; omega))
          (hgrow l (by dsimp [l, k]; omega) (by dsimp [l, k]; omega)) _ b
        have hkr := hrmul k
        have hlr := hrmul l
        rw [← hsum, Nat.add_mul] at hcard
        omega
      · obtain ⟨j, rfl⟩ := hEven
        have hj : 1 ≤ j := by omega
        by_contra hmiss'
        have hhalf := Shared.halfWordZMod e n (j • B) (by
          rw [← add_nsmul, hbn]
          exact hmiss')
        have hg := hgrow j (by omega) hj
        have hjr := hrmul j
        rw [Nat.add_mul] at hcard
        unfold high_fixedPoints at hcard
        rcases Nat.mod_two_eq_zero_or_one e with hp | hp
        · have hcap := hhalf.2 (Nat.even_iff.mpr hp) hbnEven
          omega
        · have hcap := hhalf.1 (Nat.odd_iff.mpr hp)
          omega
    have hf := hphysical.2 (show 0 < H by omega) hhit (by linarith)
    nlinarith only [hf]

end Erdos361.Row25
