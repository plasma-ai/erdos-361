module

public import Erdos361.UpperBound.Rows.Row26.Gate
public import Erdos361.UpperBound.Rows.Row26.TripledCores
public import Erdos361.UpperBound.Rows.Row26.TripledEight
public import Erdos361.UpperBound.Rows.Row26.TripledHeights

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the pair gates

Under strict excess at `s`, a budgeted pair of windows through
`t ≤ u ≤ s` with mass above `48a/133` is an actual tripled pair (`exists_tripledPair`). At
order eight its tails bound the profile (`TripledPair.profile_le_of_eight`). At the other
orders a unit carries its core to a listed key (`TripledPair.core_listed`), whose labels have
tails from `tailHeight` (`TripledPair.tail`), and the moving width comparison at the listed
keys (`CoreWidths`) bounds the profile. The doubled gate `movingDoubled` is restated in the
same form.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row26

open Shared A15 Certificates.T6TripledWidths

/-- A budgeted pair cap on multiples of `4620` in the scale range `[lo, hi]`: the window samples
run up to `t`, the budget is `h (u + v) ≤ 1 + a`, and the strict excess is tested at the cutoff
`s` (`Row20.Joint.PairGateOn` at a moving cutoff). -/
def PairGate4620On (s lo hi t : ℝ) (h : ℕ) (rate : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
      lo ≤ a → a ≤ hi → bound s < P s →
      ∀ u v : ℝ, 0 ≤ u → u ≤ t → 0 ≤ v → v ≤ t → (h : ℝ) * (u + v) ≤ 1 + a →
        windowMass P a u + windowMass P a v ≤ rate * a

/-- **The moving width comparison at the listed keys**. At minimum scales in `[lo s, c s]`,
tails of `k • C`, `k = 1, 2, 3`, from `tailHeight e k s (c s)` in the class `w n = b` of a
listed key at a tripled order bound the profile at `s` by `R13(s)`. -/
def CoreWidths (sLo sHi : ℝ) (lo c : ℝ → ℝ) : Prop :=
  ∀ key ∈ knownKeys, ∀ e w : ℕ, key.order = e → e ∈ tripledOrders → IsUnit (w : ZMod e) →
    ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
      StandingProfile U S P a → sLo ≤ s → s ≤ sHi → lo s ≤ a → a ≤ c s →
      (∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target) →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ r ∈ sumFinset (fun _ : Fin k =>
        key.support.toFinset.image (Nat.cast : ℕ → ZMod e)),
          ProfileTail U S (w : ZMod e) r (tailHeight e k s (c s))) →
      P s ≤ bound s

private theorem mem_sumFinset_image_mul {d k : ℕ} {C : Finset (ZMod d)} {w r : ZMod d}
    (hr : r ∈ sumFinset (fun _ : Fin k => C.image (w * ·))) :
    ∃ r' ∈ sumFinset (fun _ : Fin k => C), r = w * r' := by
  obtain ⟨f, hf, rfl⟩ := (mem_sumFinset_iff _ r).mp hr
  choose g hg hgf using fun i => Finset.mem_image.mp (hf i)
  refine ⟨∑ i, g i, (mem_sumFinset_iff _ _).mpr ⟨g, hg, rfl⟩, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hgf i).symm

/-- **The tripled cap.** Under strict excess at `s ∈ [133/440, 11/36]`, a pair of windows through
`t ≤ u ≤ s` with `3 (t + u) ≤ 1 + a`, and `t + u ≤ s + 2a` below `A_s`, has mass at most
`48a/133`, given the width comparison on the scale range. -/
theorem tripled_cap {sLo sHi : ℝ} {lo c : ℝ → ℝ} (hwidths : CoreWidths sLo sHi lo c) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) (hs₀ : 133 / 440 ≤ s)
    (hs₁ : s ≤ 11 / 36) (hleft : sLo ≤ s) (hright : s ≤ sHi) (ha : 0 < a)
    (hlo : lo s ≤ a) (hac : a ≤ c s) (hc : c s ≤ 1 / 25)
    (hex : bound s < P s) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hus : u ≤ s)
    (hb : 3 * (t + u) ≤ 1 + a) (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) :
    windowMass P a t + windowMass P a u ≤ 48 / 133 * a := by
  by_contra! hviol
  obtain ⟨e, ⟨Q⟩⟩ := exists_tripledPair hP ha hclass ht htu hb hviol
  by_cases he : e = 8
  · subst he
    exact hex.not_ge (Q.profile_le_of_eight hP hclass (hac.trans hc) hs₀ hs₁ hus)
  obtain ⟨key, hkey, w, hord, hw, htarget, himage⟩ := Q.core_listed he (hclass.mono fun _ h => h.1)
  obtain ⟨hord', -, -⟩ := Q.saturated he
  refine hex.not_ge (hwidths key hkey e w hord hord' hw U S P a s hP hleft hright hlo hac ?_ ?_)
  · filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget]
  · intro k hk _ r hr
    rw [himage] at hr
    obtain ⟨r', hr', rfl⟩ := mem_sumFinset_image_mul hr
    have htail := Q.tail hP (hclass.mono fun _ h => h.2) ha he hsum hb hac (by omega : 0 < k) hr'
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hzH
    exact hn z (by rw [one_mul]; exact hw.mul_left_cancel hz) hzH

/-- **The small-minimum tripled gate**: below `A_s`, pairs through
`s` with sum at most `s + 2a` and `3 (t + u) ≤ 1 + a` have mass at most `48a/133`. -/
theorem smallTripledGate {sLo sHi : ℝ}
    (hwidths : CoreWidths sLo sHi (fun _ => 0) fun s => (1 - 3 * s) / 5)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (hleft : sLo ≤ s) (hright : s ≤ sHi)
    (ha : 0 < a) (haA : a ≤ (1 - 3 * s) / 5)
    (hex : bound s < P s) {u v : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hv : 0 ≤ v) (hvs : v ≤ s)
    (hsum : u + v ≤ s + 2 * a) (hb : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ 48 / 133 * a := by
  have hc : (1 - 3 * s) / 5 ≤ 1 / 25 := by linarith
  rcases le_total u v with huv | hvu
  · exact tripled_cap hwidths hP hclass hs₀ hs₁ hleft hright ha ha.le haA hc hex hu huv hvs hb (Or.inl hsum)
  · rw [add_comm]
    exact tripled_cap hwidths hP hclass hs₀ hs₁ hleft hright ha ha.le haA hc hex hv hvu hus (by linarith)
      (Or.inl (by linarith))

/-- **The tripled gate**: from `A_s` to `7/250`, budgeted pairs through `s` have mass at most
`48a/133`. -/
theorem tripledGate
    (hwidths : CoreWidths (133 / 440) (7 / 23) (fun s => (1 - 3 * s) / 5) fun _ => 7 / 250) {s : ℝ}
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    PairGate4620On s ((1 - 3 * s) / 5) (7 / 250) s 3 (48 / 133) := by
  intro U S P a hP hclass hlo hhi hex u v hu hus hv hvs hb
  have ha : 0 < a := lt_of_lt_of_le (by linarith) hlo
  have hb' : 3 * (u + v) ≤ 1 + a := by exact_mod_cast hb
  rcases le_total u v with huv | hvu
  · exact tripled_cap hwidths hP hclass hs₀ (by linarith) hs₀ hs₁ ha hlo hhi (by norm_num) hex hu huv hvs hb'
      (Or.inr hlo)
  · rw [add_comm]
    exact tripled_cap hwidths hP hclass hs₀ (by linarith) hs₀ hs₁ ha hlo hhi (by norm_num) hex hv hvu hus
      (by linarith) (Or.inr hlo)

/-- **The doubled gate** (`doubledGate`): `movingDoubled` in the pair-gate
form the cells use, from `A = 133/5720` to `1/25`. -/
theorem doubledGate {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) :
    PairGate4620On s (133 / 5720) (1 / 25) s 2 (1 / 2) := by
  intro U S P a hP hclass hlo _ hex u v hu hus hv hvs hb
  have h := movingDoubled hP (hclass.mono fun _ h => h.1) hlo hs₀ hs₁ hex u v hu hus hv hvs
    (by exact_mod_cast hb)
  linarith

end Erdos361.Row26
