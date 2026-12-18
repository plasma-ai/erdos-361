module

public import Erdos361.Exact.ThirteenJoinData
import all Erdos361.UpperBound.Rows.Row21.DoubledGate
import all Erdos361.UpperBound.Rows.Row26.GateReflected
import all Erdos361.UpperBound.Rows.Row26.GateRight
import Erdos361.UpperBound.Rows.Row26.GateRightBase
import Erdos361.Certificates.Row26Doubled.SpecialNineteen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The doubled-window comparison at eleven thirty-sixths

The order-thirteen quotient has a larger allowance through seven
twenty-thirds. Its last layer uses only seven of the thirteen classes.
All other orders use at most five ninths of that layer.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row26 Certificates.Row26Doubled

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The four special orders have a strict bound at the transition. -/
private theorem thirteen_join_special {e : ℕ} (D : ThirteenJoinData U S P a)
    (ha : 133 / 5720 ≤ a) (he : e ∈ ([9, 13, 17, 19] : List ℕ))
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hmiss : b ∉ L + L) (hcontracted : ContractedTailRanks L b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  have hleft : P (7 / 23) ≤ specialJoinBound e := by
    rcases he with rfl | rfl | rfl | rfl
    · have hc := specialTailCap_nine_on (modulus := 4620) (lo := 133 / 440) (v := fun _ => 3 / 55)
        (by decide) (by intro _ _; norm_num) reflectedCap_nine_low
      exact hc U S P a (7 / 23) D.hP D.hD ha (by norm_num) le_rfl L b hL₀ hL hmiss hcontracted
        hb htail
    · have hc := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 37553 / 684112) (by decide : Nat.Prime 13) (by decide) (by decide)
        special_ok_13_1 (by intro _ _; norm_num) reflectedCap_thirteen_at_join
      exact hc U S P a (7 / 23) D.hP D.hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hc := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 3 / 55) (by decide : Nat.Prime 17) (by decide) (by decide) special_ok_17_1
        (by intro _ _; norm_num)
        (reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h)
      exact hc U S P a (7 / 23) D.hP D.hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
    · have hc := specialTailCap_of_prime_on (modulus := 4620) (lo := 7 / 23)
        (v := fun _ => 3 / 55) (by decide : Nat.Prime 19) (by decide) (by decide) special_ok_19_1
        (by intro _ _; norm_num)
        (reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h)
      exact hc U S P a (7 / 23) D.hP D.hD ha le_rfl le_rfl L b hL₀ hL hmiss hcontracted hb htail
  have h := rightLayer_le D.hP (by omega) ha (by norm_num) le_rfl hb htail
  rw [D.hm, show e - L.card = (e + 1) / 2 by omega] at h
  rcases he with rfl | rfl | rfl | rfl <;>
    norm_num [specialJoinBound] at hleft h <;> linarith only [hleft, h]

theorem thirteen_join_doubled (D : ThirteenJoinData U S P a) (ha : 133 / 5720 ≤ a) :
    WindowPairCapUpTo P a (11 / 36) := by
  intro t u ht _ hu _ hbudget
  by_contra! hviol
  have h420 := D.hD.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  obtain ⟨d, L, b, hd, -, hL₀, hL, hmiss, hc, hb, htail⟩ :=
    Row21.moving_contracted_tails D.hP h420 D.ha ht hu hbudget hviol
  by_cases hs : d ∈ ([9, 13, 17, 19] : List ℕ)
  · exact thirteen_join_special D ha hs L b hL₀ hL hmiss hc hb htail
  have hd4620 : ¬ d ∣ 4620 := by
    intro hdv
    obtain ⟨n, hn, hnb⟩ := (D.hD.and hb).exists
    apply hmiss
    refine Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, ?_⟩
    rw [add_zero, ← hnb, (ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn)]
  have hleft := right_left_cap hd ⟨L.card, by omega⟩ hd4620 hs
    U S P a D.hP D.hD ha L b hL₀ hL hmiss hc hb htail
  have hpos : 0 < d := by omega
  have hratio : ((d - L.card : ℕ) : ℝ) / d ≤ 5 / 9 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr
    rw [Nat.cast_sub (by omega : L.card ≤ d)]
    have hcard : 2 * (L.card : ℝ) + 1 = d := by exact_mod_cast hL
    have hd' : (9 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hcard, hd']
  have h := rightLayer_le D.hP hpos ha (by norm_num) le_rfl hb htail
  linarith only [D.hm, hleft, h, hratio]

end Erdos361.Reciprocal
