module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinEight
import Erdos361.Exact.ThirteenJoinWidths
import all Erdos361.UpperBound.Rows.Row26.TripledGate
import Erdos361.UpperBound.General.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tripled pairs at eleven thirty-sixths

A violation forces order eight or a listed core with the prescribed
tails. At positive minimum the zero label cannot attain full width,
so even the exceptional small-scale core is excluded.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared A15 Row26 Certificates.T6TripledWidths

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u v : ℝ}

private theorem tripled_ordered (D : ThirteenJoinData U S P a)
    (ha : a ≤ 7 / 250) (ht : 0 ≤ t) (htu : t ≤ u) (hus : u ≤ 11 / 36)
    (hsum : t + u ≤ 11 / 36 + 2 * a ∨ (1 - 3 * (11 / 36)) / 5 ≤ a)
    (hb : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u ≤ 48 / 133 * a := by
  by_contra! hviol
  obtain ⟨e, ⟨Q⟩⟩ := exists_tripledPair D.hP D.ha D.hS ht htu hb hviol
  by_cases he : e = 8
  · subst e
    have h := thirteen_join_eight_actual Q.orderEight D.hP D.hS (by linarith) hus
    linarith only [D.hm, h]
  obtain ⟨key, hkey, w, hord, hw, htarget, himage⟩ := Q.core_listed he D.hD
  obtain ⟨hord', -, -⟩ := Q.saturated he
  have hlabel : ∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target := by
    filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget]
  have htails {c : ℝ} (hac : a ≤ c) (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ 3)
      (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k =>
        key.support.toFinset.image (Nat.cast : ℕ → ZMod e))) :
      ProfileTail U S (w : ZMod e) r (tailHeight e k (11 / 36) c) := by
    rw [himage] at hr
    obtain ⟨r', hr', rfl⟩ := mem_sumFinset_image_mul hr
    have htail := Q.tail D.hP (D.hS.mono fun _ h => h.2) D.ha he hsum hb hac hk hr'
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hzH
    exact hn z (by rw [one_mul]; exact hw.mul_left_cancel hz) hzH
  rcases le_total a ((1 - 3 * (11 / 36)) / 5) with h | h
  · obtain ⟨-, μ, lam, hL, hfull⟩ := thirteen_join_widths_small key hkey e w hord hord' hw
      D.hP D.ha.le h D.hm hlabel (htails h)
    have hwidth := labelMass_le_width (by decide) D.hP (by norm_num) hL 0
    rw [hfull] at hwidth
    exact (max_lt (by norm_num) (sub_lt_self _ D.ha)).not_ge hwidth
  · exact thirteen_join_widths_shifted key hkey e w hord hord' hw D.hP h ha D.hm hlabel
      (htails ha)

private theorem tripled_pair (D : ThirteenJoinData U S P a)
    (ha : a ≤ 7 / 250) (hu : 0 ≤ u) (hus : u ≤ 11 / 36) (hv : 0 ≤ v) (hvs : v ≤ 11 / 36)
    (hsum : u + v ≤ 11 / 36 + 2 * a ∨ (1 - 3 * (11 / 36)) / 5 ≤ a)
    (hb : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ 48 / 133 * a := by
  rcases le_total u v with h | h
  · exact tripled_ordered D ha hu h hvs hsum hb
  · rw [add_comm u v] at hsum hb
    rw [add_comm]
    exact tripled_ordered D ha hv h hus hsum hb

theorem thirteen_join_tripled_small (D : ThirteenJoinData U S P a)
    (ha : a ≤ 1 / 60) (hu : 0 ≤ u) (hus : u ≤ 11 / 36) (hv : 0 ≤ v) (hvs : v ≤ 11 / 36)
    (hsum : u + v ≤ 11 / 36 + 2 * a) (hb : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ 48 / 133 * a :=
  tripled_pair D (by linarith) hu hus hv hvs (Or.inl hsum) hb

theorem thirteen_join_tripled_shifted (D : ThirteenJoinData U S P a)
    (ha : 1 / 60 ≤ a) (ha' : a ≤ 7 / 250) (hu : 0 ≤ u) (hus : u ≤ 11 / 36)
    (hv : 0 ≤ v) (hvs : v ≤ 11 / 36) (hb : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v ≤ 48 / 133 * a :=
  tripled_pair D ha' hu hus hv hvs (Or.inr (by linarith)) hb

end Erdos361.Reciprocal
