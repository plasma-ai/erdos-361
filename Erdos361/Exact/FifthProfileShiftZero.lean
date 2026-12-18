module

public import Erdos361.Exact.FifthProfileData
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Tactic.Linarith

/-! # The zero class at an even quotient of the target -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Five copies give a quotient of order at least three. Each of its
occupied labels takes at most the reciprocal of its order in the prefix. -/
private theorem even_prefix_cap {S : AddSubmonoid ℕ} {n x E : ℕ} (hn : n ∉ S) (hev : 2 ∣ n)
    (hx : 0 < x) (hxS : x ∈ S) (hle : ∀ y, 0 < y → y ∈ S → x ≤ y)
    (hE : 5 * E ≤ n) : 5 * semigroupPrefixCard S E ≤ 2 * E := by
  classical
  obtain ⟨d, hdx, hdn, hd, hrow, -⟩ := exists_rowQuotient hn hxS hx (by norm_num : 0 < 5)
    (by omega : 5 * E < n + x)
  let : NeZero d := ⟨hd.ne'⟩
  let A := rowResidues S d E
  have hc : 5 * A.card ≤ 2 * d := by
    have h3 : 3 ≤ d := by
      by_contra! h
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · exact hdn (one_dvd _)
      · exact hdn hev
    have h := hrow.card
    unfold A
    omega
  have hsum : semigroupPrefixCard S E = ∑ r ∈ A, (labelMembers S E d r).card := by
    rw [← sum_labelMembers_card (e := d)]
    symm
    refine Finset.sum_subset (Finset.subset_univ A) ?_
    intro c _ hc
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨-, hE, hyS, hyc⟩ := mem_labelMembers.mp hy
    exact hc (mem_rowResidues_iff.mpr ⟨y, hE, hyS, hyc⟩)
  have hcard (r : ZMod d) (_ : r ∈ A) : d * (labelMembers S E d r).card ≤ E := by
    have hmin (z : ℕ) (hz : z ∈ labelMembers S E d r) : d ≤ z ∧ z ≤ E ∧ (z : ZMod d) = r := by
      obtain ⟨hpos, hzE, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact ⟨(Nat.le_of_dvd hx hdx).trans (hle z hpos hzS), hzE, hzr⟩
    rcases (labelMembers S E d r).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · simp [h]
    have hz' := hmin z hz
    have := card_mul_le_of_same_label hd _ r hmin
    omega
  have hbound : d * semigroupPrefixCard S E ≤ A.card * E := by
    rw [hsum, Finset.mul_sum]
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hcard
  apply Nat.le_of_mul_le_mul_left _ hd
  nlinarith [Nat.mul_le_mul_right E hc]

/-- Apply the prefix cap after dividing the zero class and target by six. -/
theorem fifth_profile_six_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : FifthProfileData U S P a s) (hdiv : ∀ᶠ n in U, 6 ∣ leastPositive (S n))
    {μ lam : ZMod 6 → ℝ} (hL : LabelProfile U S (4 / 21) 6 μ lam) :
    μ 0 ≤ 2 / 5 * (4 / 21) := by
  refine le_of_tendsto (hL.mass 0) ?_
  filter_upwards [D.hd, D.hx, D.hP.omits, hdiv, D.hP.le_atTop (eventually_gt_atTop 0)]
    with n hn hx ho hdx hn0
  let T : AddSubmonoid ℕ := {
    carrier := {z | 6 * z ∈ S n}
    zero_mem' := by simp
    add_mem' := by
      intro y z hy hz
      change 6 * (y + z) ∈ S n
      rw [Nat.mul_add]
      exact (S n).add_mem hy hz }
  let E := ⌊(4 / 21 : ℝ) * n⌋₊
  let x := leastPositive (S n) / 6
  have ht : n / 6 ∉ T := fun h => ho (by
    change 6 * (n / 6) ∈ S n at h
    rwa [Nat.mul_div_cancel' (by omega : 6 ∣ n)] at h)
  have htx : x ∈ T := by
    change 6 * (leastPositive (S n) / 6) ∈ S n
    rw [Nat.mul_div_cancel' hdx]
    exact leastPositive_mem hx
  have hmin (y : ℕ) (hy : 0 < y) (hyT : y ∈ T) : x ≤ y := by
    have h : leastPositive (S n) ≤ 6 * y := Nat.sInf_le ⟨by omega, hyT⟩
    unfold x
    omega
  have hE : (E : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  have hE' : 5 * E ≤ n := by
    exact_mod_cast (show (5 : ℝ) * E ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcap := even_prefix_cap ht (by omega) (show 0 < x by unfold x; omega)
    htx hmin (by omega : 5 * (E / 6) ≤ n / 6)
  have hcard : (labelMembers (S n) E 6 0).card ≤ (prefixMembers T (E / 6)).card := by
    refine Finset.card_le_card_of_injOn (fun y => y / 6) ?_ ?_
    · intro y hy
      obtain ⟨hy0, hyE, hyS, hy6⟩ := mem_labelMembers.mp hy
      have hd := (ZMod.natCast_eq_zero_iff y 6).mp hy6
      change y / 6 ∈ prefixMembers T (E / 6)
      refine mem_prefixMembers.mpr ⟨⟨by omega, by omega⟩, ?_⟩
      change 6 * (y / 6) ∈ S n
      rwa [Nat.mul_div_cancel' hd]
    · intro y hy z hz heq
      have hy' := (ZMod.natCast_eq_zero_iff y 6).mp (mem_labelMembers.mp hy).2.2.2
      have hz' := (ZMod.natCast_eq_zero_iff z 6).mp (mem_labelMembers.mp hz).2.2.2
      change y / 6 = z / 6 at heq
      omega
  rw [card_prefixMembers] at hcard
  have hbound : (30 : ℝ) * (labelMembers (S n) E 6 0).card ≤ 2 * E :=
    by exact_mod_cast (show 30 * (labelMembers (S n) E 6 0).card ≤ 2 * E by omega)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn0)]
  change (6 : ℕ) * ((labelMembers (S n) E 6 0).card : ℝ) ≤ _
  push_cast
  linarith

end Erdos361.Reciprocal
