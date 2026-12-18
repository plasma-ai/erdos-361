module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Algebra.Group.Submonoid.Defs
import Erdos361.UpperBound.General.LevConductor
import Erdos361.Exact.RigidLevNormalize
import Mathlib.Tactic.Linarith

/-!
# Dense cores below the first critical ratio

When the Lev parameter reaches q, the crude bound by q times the span
can exceed the target. The inclusive endpoint bounds the excess over
(q - 1) times the span by the loss relative to the multiples model.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Control Lev's conductor after scaling back by d. -/
private theorem outer_lev_bound {q d L m N : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (hm : 2 ≤ m) (hL : d * L ≤ N) (hdense : N < (q + 1) * (m - 1)) :
    d * levEndpoint L (m + 1) ≤ (q - 1) * N + q * (q + 1) * (N / q - m + 3) := by
  have hκ : levParameter L (m + 1) ≤ q := by
    apply Nat.le_of_lt_succ
    unfold levParameter
    rw [show m + 1 - 2 = m - 1 by omega]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m - 1)).mpr
    exact ((Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_left _ hd).trans hL)).trans_lt hdense
  rcases hκ.lt_or_eq with hlt | heq
  · calc
      d * levEndpoint L (m + 1) ≤ d * (levParameter L (m + 1) * L) :=
        Nat.mul_le_mul_left _ (levEndpoint_le_parameter_mul_span _ _ (by omega))
      _ = levParameter L (m + 1) * (d * L) := Nat.mul_left_comm _ _ _
      _ ≤ (q - 1) * N := Nat.mul_le_mul (by omega) hL
      _ ≤ _ := Nat.le_add_right _ _
  let H := N / q - m + 3
  have hcoverage : N ≤ q * (m - 1) + q * H := by
    have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_self (N / q))
    rw [Nat.mul_comm] at hdiv
    rw [← Nat.mul_add]
    exact hdiv.le.trans (Nat.mul_le_mul_left _ (by unfold H; omega))
  unfold levEndpoint
  rw [heq, show m + 1 - 2 = m - 1 by omega, Nat.mul_left_comm d q]
  have hspan : d * (2 * L - 2 - (q + 1) * (m - 1)) ≤ 2 * N - (q + 1) * (m - 1) := by
    rw [Nat.mul_sub]
    have hleft : d * (2 * L - 2) ≤ 2 * N := by
      apply (Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hL
    have hright := Nat.le_mul_of_pos_left ((q + 1) * (m - 1)) hd
    omega
  apply (Nat.mul_le_mul_left q hspan).trans
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  have hsplit : (q - 1) * N + N = q * N := by
    rw [← Nat.succ_mul, show (q - 1).succ = q by omega]
  change q * (2 * N) ≤ (q - 1) * N + q * (q + 1) * H + q * ((q + 1) * (m - 1))
  linarith only [hsplit, Nat.mul_le_mul_left (q + 1) hcoverage]

/-- A core of size close to N/q consists of multiples of q if the
gap n - (q - 1)N covers its loss. -/
theorem outer_core {S : AddSubmonoid ℕ} {G : Finset ℕ} {q N n : ℕ}
    (hq : q = leastNondivisor n) (hG : G ⊆ Finset.Icc 1 N)
    (hGS : ∀ x ∈ G, x ∈ S) (hn : n ∉ S) (hcard : 2 ≤ G.card)
    (hdense : N < (q + 1) * (G.card - 1))
    (hmargin : (q - 1) * N + q * (q + 1) * (N / q - G.card + 3) ≤ n) :
    ∀ x ∈ G, q ∣ x := by
  obtain ⟨d, L, B, hdg, hd, hm, _, hL, hzero, htop, hsub, hgcd, hsize, hscale, _⟩ :=
    rigid_lev_normalize hG hcard
  have hdq : d ≤ q := by
    by_contra! hlt
    exact hdense.not_ge ((Nat.mul_le_mul hlt ((Nat.sub_le G.card 1).trans hm)).trans hL)
  rcases hdq.eq_or_lt with heq | hlt
  · rw [← heq, hdg]
    exact fun _ hx => Finset.gcd_dvd (f := id) hx
  have hmem (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
    by_cases hx0 : x = 0
    · simp [hx0]
    exact hGS _ (hscale x hx hx0)
  have hdiv := dvd_of_lt_leastNondivisor hd (hlt.trans_eq hq)
  have hq2 : 2 ≤ q := hq ▸ two_le_leastNondivisor n
  exfalso
  apply hn
  apply mem_of_levEndpoint_le hd hmem hzero htop hsub hgcd (by omega) hdiv
  rw [hsize]
  exact (outer_lev_bound hq2 hd hcard hL hdense).trans hmargin

end Erdos361.Reciprocal
