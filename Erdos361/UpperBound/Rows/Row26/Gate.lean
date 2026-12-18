module

public import Erdos361.UpperBound.Rows.Row26.GateSpecialOrders
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row26.GateComposite
import Erdos361.UpperBound.Rows.Row26.GateReflected
import Erdos361.UpperBound.Rows.Row26.GateLarge
import Erdos361.UpperBound.Rows.Row26.GateOrdinary
import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the moving doubled gate

Gate G of row 26: on multiples of `4620` with `a ≥ 133/5720` and `s ∈ [133/440, 7/23]`, an
excess `R13 s < P s` caps every doubled window pair through `s`. A violating pair gives a
contracted doubled quotient of odd order `d ≥ 9` outside the divisors of `4620` whose tails
start at height `1/2 - a` (`A15.exists_contracted_doubled_tails_of_excess`), and the moving
cap at that order bounds the profile at `s` by `R13 s`. Orders from `301` use the two large
caps split at `303/1000`; the ordinary and composite orders use their caps through `7/23`
against `3/55`; the orders `9, 13, 17, 19` use the special census and, at `9` and `13`, the
reflected payments.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared A15 Certificates.Row26Doubled

private theorem three_fiftyfive_le_bound {s : ℝ} (hs : 133 / 440 ≤ s) : (3 / 55 : ℝ) ≤ bound s := by
  unfold bound
  linarith only [hs]

/-- A cap through `7/23` against `3/55` is a moving cap. -/
private theorem movingTailCap_of_cutoff {d : ℕ} (hcap : TailCap (7 / 23) (3 / 55) d) :
    MovingTailCap d :=
  movingTailCap_of_tailCaps (c₀ := 7 / 23) hcap hcap
    (fun _ hs₁ hs => ⟨hs, three_fiftyfive_le_bound hs₁⟩)
    (fun _ hs hs₂ => ⟨hs₂,
      three_fiftyfive_le_bound ((by norm_num : (133 / 440 : ℝ) ≤ 7 / 23).trans hs)⟩)

/-- Every contracted doubled order of row 26 has the moving cap. -/
theorem movingTailCap_of_order {d : ℕ} (hd : 9 ≤ d) (hodd : Odd d) (hd4620 : ¬ d ∣ 4620) :
    MovingTailCap d := by
  by_cases hlarge : 301 ≤ d
  · exact movingTailCap_of_tailCaps (c₀ := 303 / 1000) (large_tailCap_low hlarge)
      (large_tailCap_high hlarge)
      (fun _ hs₁ hs => ⟨hs, three_fiftyfive_le_bound hs₁⟩)
      (fun _ hs hs₂ => ⟨hs₂, by unfold bound; linarith only [hs]⟩)
  by_cases hexc : d ∈ exceptionalOrders
  · simp only [exceptionalOrders, List.mem_cons, List.not_mem_nil, or_false] at hexc
    rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact movingTailCap_nine reflectedCap_nine
    · exact movingTailCap_thirteen reflectedCap_thirteen
    · exact movingTailCap_seventeen
    · exact movingTailCap_nineteen
    all_goals exact movingTailCap_of_cutoff (composite_tailCap (by decide))
  have h2 : d % 2 = 1 := Nat.odd_iff.mp hodd
  have h4620 : 4620 % d ≠ 0 := fun h => hd4620 (Nat.dvd_of_mod_eq_zero h)
  refine movingTailCap_of_cutoff (ordinary_tailCap (List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨hd, by omega⟩, ?_⟩))
  simp [h2, h4620, hexc]

/-- Contracted quotient comparisons give the moving doubled gate. -/
theorem movingDoubled_of_tailCaps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 133 / 5720 ≤ a)
    (hex : bound s < P s)
    (hcap : ∀ d : ℕ, 9 ≤ d → ¬ d ∣ 4620 →
      ∀ (L : Finset (ZMod d)) (b : ZMod d), 0 ∈ L → 2 * L.card + 1 = d → b ∉ L + L →
        ContractedTailRanks L b → (∀ᶠ n : ℕ in U, (n : ZMod d) = b) →
        (∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) → P s ≤ bound s) :
    WindowPairCapUpTo P a s := by
  intro t u ht _ hu _ hbudget
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 133 / 5720).trans_le ha
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n :=
    hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  obtain ⟨d, L, b, θ, hd, -, hL₀, hL, hb, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP (leastPositive_actualPeriod hP ha₀) h420 ht hu
      hbudget hviol
  have hb' : ∀ᶠ n : ℕ in U, (n : ZMod d) = b := hraw.mono fun _ hn => hn.2.1
  -- The target is nonzero, so `d` does not divide the class modulus.
  have hd4620 : ¬ d ∣ 4620 := by
    intro hdv
    obtain ⟨n, hn, hnb⟩ := (hclass.and hb').exists
    apply hb
    refine Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, ?_⟩
    rw [add_zero, ← hnb, (ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn)]
  have htail (r : ZMod d) (hr : r ∈ L) : ProfileTail U S (1 : ZMod d) r (1 / 2 - a) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : t + u - 3 * a / 2 ≤ (1 / 2 : ℝ) - a := by linarith only [hbudget]
    have hz' : (z : ZMod d) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (hz'.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  exact (not_le_of_gt hex) (hcap d hd hd4620 L b hL₀ hL hb hc hb' htail)

/-- **Gate G.** On multiples of `4620` with `a ≥ 133/5720` and `s ∈ [133/440, 7/23]`, an
excess over row 26's bound caps every doubled window pair through `s`. -/
theorem movingDoubled {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 133 / 5720 ≤ a)
    (hs₁ : 133 / 440 ≤ s) (hs₂ : s ≤ 7 / 23) (hex : bound s < P s) :
    WindowPairCapUpTo P a s := by
  apply movingDoubled_of_tailCaps hP hclass ha hex
  intro d hd hd4620 L b hL₀ hL hb hc hb' htail
  exact movingTailCap_of_order hd ⟨L.card, by omega⟩ hd4620
    U S P a s hP hclass ha hs₁ hs₂ L b hL₀ hL hb hc hb' htail

end Erdos361.Row26
