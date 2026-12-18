module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Exact.TenSideSmallEight
import Erdos361.Exact.TenSideSmallTripledTail
import Erdos361.Exact.TenSideSmallWidths
import all Erdos361.UpperBound.Rows.Row26.TripledGate
import all Erdos361.UpperBound.Rows.Row26.TripledRated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict tripled pair bounds on the order-thirteen ramp

Extract the quotient at rate 359/1000. At rate 48/133 the two
extra orders 25 and 50 are impossible even at equality. Every
other core has the required tails, and the small-scale equality
case would fill the zero label despite positive minimum.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared A15 Row26 Certificates.T6TripledWidths

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t u v : ℝ}

private theorem tripled_orders {e : ℕ} (D : TenSideSmallData U S P a s)
    (Q : RatedTripledPair U S P a t u TripledStrength.full.rate e) (ha : 0 < a)
    (hviol : 48 / 133 * a ≤ windowMass P a t + windowMass P a u)
    (he : e ∈ TripledStrength.full.orders)
    (hslots : Q.leftLabels.card + Q.rightLabels.card = (e + 1) / 3 + 1) :
    e ∈ tripledOrders := by
  let _ : NeZero e := ⟨Q.order_pos.ne'⟩
  have hL := window_le_width (w := 1) D.hP ha zero_le_one (Or.inl rfl) Q.smaller_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hR := window_le_width (w := 1) D.hP ha zero_le_one (Or.inl rfl) Q.larger_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.2.2⟩)
  have hsum : 48 / 133 * e ≤ (((e + 1) / 3 : ℕ) : ℝ) + 1 := by
    have hc : (Q.leftLabels.card : ℝ) + Q.rightLabels.card =
        (((e + 1) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hslots
    rw [← hc]
    apply le_of_mul_le_mul_right _ ha
    linarith only [hL, hR, mul_le_mul_of_nonneg_left hviol (Nat.cast_nonneg (α := ℝ) e)]
  simp only [TripledStrength.orders, Finset.mem_insert] at he
  rcases he with rfl | rfl | h
  · norm_num at hsum
  · norm_num at hsum
  · exact h

private theorem tripled_ordered (D : TenSideSmallData U S P a s)
    (ha : 0 < a) (hac : a ≤ 7 / 250) (ht : 0 ≤ t) (htu : t ≤ u) (hus : u ≤ s)
    (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a)
    (hb : 3 * (t + u) ≤ 1 + a) :
    windowMass P a t + windowMass P a u < 48 / 133 * a := by
  by_contra! hviol
  have hrate : 71 / 200 ≤ (TripledStrength.full.rate : ℝ) := by norm_num [TripledStrength.rate]
  have hweak : (TripledStrength.full.rate : ℝ) < 48 / 133 := by norm_num [TripledStrength.rate]
  obtain ⟨e, ⟨Q⟩⟩ := exists_ratedTripledPair D.hP ha hrate D.hS ht htu hb
    ((mul_lt_mul_of_pos_right hweak ha).trans_le hviol)
  rcases Q.ranks D.hP ha D.hD (Or.inl rfl) with rfl | ⟨he, hcore, hslots⟩
  · exact ten_side_small_eight_rated D Q hrate ha (by linarith) hus
  have he' := tripled_orders D Q ha hviol he hslots
  obtain ⟨n, hn, hlab⟩ := (D.hD.and Q.labels).exists
  have hz : (0 : ZMod e) ∈ Q.leftLabels + Q.rightLabels :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  obtain ⟨key, hkey, w, hord, hw, htarget, himage⟩ :=
    core_listed he' hcore hz Q.omits Q.aperiodic hn hlab.2.1
  have hlabel : ∀ᶠ n : ℕ in U, (w : ZMod e) * n = key.target := by
    filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget]
  have htails {c : ℝ} (hc : a ≤ c) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3)
      (r : ZMod e) (hr : r ∈ sumFinset (fun _ : Fin k =>
        key.support.toFinset.image (Nat.cast : ℕ → ZMod e))) :
      ProfileTail U S (w : ZMod e) r (tailHeight e k s c) := by
    rw [himage] at hr
    obtain ⟨r', hr', rfl⟩ := mem_sumFinset_image_mul hr
    have htail := ten_side_tripled_tail D Q ha he' hslots hviol hsum hb hc hk hk' hr'
    intro ε hε
    filter_upwards [htail ε hε] with m hm z hz hzH
    exact hm z (by rw [one_mul]; exact hw.mul_left_cancel hz) hzH
  rcases le_total a ((1 - 3 * s) / 5) with h | h
  · obtain ⟨-, μ, lam, hL, hfull⟩ := ten_side_widths_small key hkey e w hord he' hw
      D h hlabel (htails h)
    have hs : 0 < s := by linarith only [D.hl]
    have hwidth := labelMass_le_width (by decide) D.hP hs.le hL 0
    rw [hfull] at hwidth
    exact (max_lt hs (sub_lt_self _ ha)).not_ge hwidth
  · exact ten_side_widths_shifted key hkey e w hord he' hw D h hac hlabel (htails hac)

private theorem tripled_pair (D : TenSideSmallData U S P a s)
    (ha : 0 < a) (hac : a ≤ 7 / 250) (hu : 0 ≤ u) (hus : u ≤ s) (hv : 0 ≤ v) (hvs : v ≤ s)
    (hsum : u + v ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) (hb : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v < 48 / 133 * a := by
  rcases le_total u v with h | h
  · exact tripled_ordered D ha hac hu h hvs hsum hb
  · rw [add_comm u v] at hsum hb
    rw [add_comm]
    exact tripled_ordered D ha hac hv h hus hsum hb

theorem ten_side_tripled_small (D : TenSideSmallData U S P a s)
    (ha : 0 < a) (hb : a ≤ (1 - 3 * s) / 5)
    (hu : 0 ≤ u) (hus : u ≤ s) (hv : 0 ≤ v) (hvs : v ≤ s)
    (hsum : u + v ≤ s + 2 * a) (hbud : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v < 48 / 133 * a :=
  tripled_pair D ha (by linarith only [D.hl, hb]) hu hus hv hvs (Or.inl hsum) hbud

theorem ten_side_tripled_shifted (D : TenSideSmallData U S P a s)
    (ha : (1 - 3 * s) / 5 ≤ a) (hb : a ≤ 7 / 250)
    (hu : 0 ≤ u) (hus : u ≤ s) (hv : 0 ≤ v) (hvs : v ≤ s) (hbud : 3 * (u + v) ≤ 1 + a) :
    windowMass P a u + windowMass P a v < 48 / 133 * a :=
  tripled_pair D (by linarith only [D.hu, ha]) hb hu hus hv hvs (Or.inr ha) hbud

end Erdos361.Reciprocal
