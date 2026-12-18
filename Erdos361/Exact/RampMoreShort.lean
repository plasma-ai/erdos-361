module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.MiddleGamma
import Erdos361.Reciprocal.Lower
import Erdos361.Exact.RigidLevNormalize
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The reflected prefix on multiples of six

In the order-five growth argument, a short prefix above the affine
bound must have gcd four. In that case all monoid elements through
three eighths of the target are multiples of four. This contradicts
the ramp mass at the original cutoff, even at its upper endpoint.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The exceptional gcd forces an entire prefix into the multiples of four. -/
theorem ramp_more_short_four {S : AddSubmonoid ℕ} {E n : ℕ}
    (hdiv : 6 ∣ n) (hn : n ∉ S) (hthird : 3 * E ≤ n)
    (hlarge : E < 5 * (semigroupPrefixCard S E - 1))
    (haffine : 8 * E < 20 * (semigroupPrefixCard S E - 1) + n) :
    ∀ z ∈ S, 8 * z ≤ 3 * n → 4 ∣ z := by
  classical
  let A := (Finset.Icc 1 E).filter (· ∈ S)
  change E < 5 * (A.card - 1) at hlarge
  change 8 * E < 20 * (A.card - 1) + n at haffine
  obtain ⟨d, L, B, _, hd, hcard, _, hLE, hzero, htop, hB, hg, hcount, hscale, _⟩ :=
    rigid_lev_normalize (A := A) (Finset.filter_subset _ _) (by omega)
  have hLd : L ≤ d * L := Nat.le_mul_of_pos_left _ hd
  have hd4 : d ≤ 4 := by
    by_contra! h
    have := Nat.mul_le_mul_right L (show 5 ≤ d by omega)
    omega
  let m := B.card - 2
  have hm : m = A.card - 1 := by unfold m; omega
  have hmpos : 0 < m := by omega
  let k := (L - 1) / m
  have hk : k < 5 := (Nat.div_lt_iff_lt_mul hmpos).mpr (by omega)
  have hlow : k * m < L := (Nat.div_mul_le_self (L - 1) m).trans_lt (by omega)
  have hhigh : L ≤ (k + 1) * m := by
    have : L - 1 < (k + 1) * m := (Nat.div_lt_iff_lt_mul hmpos).mp (Nat.lt_succ_self k)
    omega
  let f : ℕ →+ ℕ :=
    { toFun := (d * ·)
      map_zero' := Nat.mul_zero d
      map_add' := Nat.mul_add d }
  have hmem : ∀ x ∈ B, x ∈ S.comap f := by
    intro x hx
    change d * x ∈ S
    by_cases hx0 : x = 0
    · simp [hx0]
    exact (Finset.mem_filter.mp (hscale x hx hx0)).2
  have htail (w : ℕ) (hw : d ∣ w)
      (hmargin : 2 * (k * L) ≤ w / d + k * ((k + 1) * m + 2)) : w ∈ S := by
    have h : d * (w / d) ∈ S := mem_submonoid_of_lev_growth (S := S.comap f)
      hzero htop hB hg (by omega) hmem hlow hhigh hmargin
    rwa [Nat.mul_div_cancel' hw] at h
  have hnd : ¬ d ∣ n := by
    intro hdn
    apply hn
    apply htail _ hdn
    by_cases hk3 : k ≤ 3
    · have hleft : k * L ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by
        rw [Nat.mul_assoc, Nat.mul_comm L d]
        exact (Nat.mul_le_mul hk3 hLE).trans hthird)
      have hright := Nat.mul_le_mul_left k (show L ≤ (k + 1) * m + 2 by omega)
      omega
    · rw [show k = 4 by omega]
      interval_cases d <;> omega
  have he : d = 4 := by
    by_contra hne
    apply hnd
    exact dvd_trans (by interval_cases d <;> first | contradiction | decide : d ∣ 6) hdiv
  have hk1 : k = 1 := by
    rw [he] at hLE
    have hup : k < 2 := (Nat.div_lt_iff_lt_mul hmpos).mpr (by omega)
    have hlo : 1 ≤ k := (Nat.le_div_iff_mul_le hmpos).mpr (by omega)
    omega
  have hall (w : ℕ) (hw : 4 ∣ w) (hw' : n / 4 ≤ w) : w ∈ S := by
    apply htail _ (he.symm ▸ hw)
    rw [he, hk1]
    rw [he] at hLE
    omega
  intro z hz hsmall
  rw [he] at hnd
  by_contra hz4
  apply hn
  by_cases hz2 : z % 4 = 2
  · have hw := hall (n - z) (by omega) (by omega)
    simpa [Nat.add_sub_of_le (by omega : z ≤ n)] using S.add_mem hz hw
  · have hw := hall (n - (z + z)) (by omega) (by omega)
    simpa [Nat.add_sub_of_le (by omega : z + z ≤ n)] using S.add_mem (S.add_mem hz hz) hw

/-- The reflected cutoff satisfies the affine cap whenever the longer
prefix has at least the order-five mass. -/
theorem ramp_more_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n) (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8)
    (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    P (1 - 2 * c) ≤ (2 * (1 - 2 * c) - 1 / 4) / 5 := by
  classical
  let t := 1 - 2 * c
  have ht : 1 / 4 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 / 3 := by unfold t; linarith
  by_contra! h
  have hgt : (2 * t - 1 / 4) / 5 < P t := h
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have htlim := (hP.tendsto t).sub hone
  rw [sub_zero] at htlim
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hd, hn, hn0, hs, hlarge⟩ := (hdiv.and (hP.omits.and
    (hnpos.and ((htlim.eventually (lt_mem_nhds hgt)).and
      ((hP.tendsto c).eventually (lt_mem_nhds (by linarith : c / 4 < P c))))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  let E := ⌊t * n⌋₊
  have hE : (E : ℝ) ≤ t * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hthird : 3 * E ≤ n := by
    exact_mod_cast (show 3 * (E : ℝ) ≤ n by linarith [mul_le_mul_of_nonneg_right ht' hn'.le])
  change (2 * t - 1 / 4) / 5 < (semigroupPrefixCard (S n) E : ℝ) / n - 1 / n at hs
  rw [← sub_div, lt_div_iff₀ hn'] at hs
  have hpack : E + 5 < 5 * semigroupPrefixCard (S n) E := by
    exact_mod_cast (show (E : ℝ) + 5 < 5 * (semigroupPrefixCard (S n) E : ℝ)
      by linarith [mul_le_mul_of_nonneg_right ht hn'.le])
  have hbound : 8 * E + 20 < 20 * semigroupPrefixCard (S n) E + n := by
    exact_mod_cast (show 8 * (E : ℝ) + 20 < 20 * (semigroupPrefixCard (S n) E : ℝ) + n
      by linarith)
  have hfour := ramp_more_short_four hd hn hthird (by omega) (by omega)
  let M := ⌊c * n⌋₊
  have hM : (M : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hcut : 8 * M ≤ 3 * n := by
    exact_mod_cast (show 8 * (M : ℝ) ≤ 3 * n by linarith [mul_le_mul_of_nonneg_right hc' hn'.le])
  have hsub : (Finset.Icc 1 M).filter (· ∈ S n) ⊆ multiplesInInterval M 4 := by
    intro x hx
    obtain ⟨hxM, hxS⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxM⟩ := Finset.mem_Icc.mp hxM
    obtain ⟨j, rfl⟩ := hfour x hxS (by omega)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hcount : semigroupPrefixCard (S n) M ≤ M / 4 :=
    (Finset.card_le_card hsub).trans_eq (multiplesInInterval_card _ (by decide : 0 < 4))
  have hcap : 4 * (semigroupPrefixCard (S n) M : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show 4 * semigroupPrefixCard (S n) M ≤ M by omega)
  change c / 4 < (semigroupPrefixCard (S n) M : ℝ) / n at hlarge
  linarith [(lt_div_iff₀ hn').mp hlarge]

end Erdos361.Reciprocal
