module

public import Erdos361.Exact.OuterSparseSupportData
public import Erdos361.UpperBound.Outer.Sparse
import Erdos361.Exact.OuterSparseSupportOutsideCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A projection with three labels from a four-label outer support -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- If two distinct nonzero labels add inside the prefix, they are negatives
of one another. Doubling the smaller member then forces every label to be
annihilated by three, contrary to the gcd of the prefix. -/
private theorem outer_sparse_outside_ordered {S : AddSubmonoid ℕ} {E e y z : ℕ}
    (he : 3 < e) (hg : (prefixMembers S E).gcd id = 1) (hc : (rowResidues S e E).card = 3)
    (hy : y ∈ S) (hz : z ∈ S) (hy₀ : (y : ZMod e) ≠ 0) (hz₀ : (z : ZMod e) ≠ 0)
    (hne : (y : ZMod e) ≠ z) (hle : y ≤ z) : E < y + z := by
  by_contra! hsum
  have hrow : rowResidues S e E = {0, (y : ZMod e), (z : ZMod e)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨zero_mem_rowResidues _ _ _, natCast_mem_rowResidues hy (by omega),
        natCast_mem_rowResidues hz (by omega)⟩
    · rw [hc, Finset.card_insert_of_notMem (by simp [hy₀.symm, hz₀.symm]), Finset.card_pair hne]
  have hmem (m : ℕ) (hm : m ∈ S) (hmE : m ≤ E) :
      (m : ZMod e) = 0 ∨ (m : ZMod e) = y ∨ (m : ZMod e) = z := by
    simpa only [hrow, Finset.mem_insert, Finset.mem_singleton] using natCast_mem_rowResidues (x := e) hm hmE
  have hzero : (y : ZMod e) + z = 0 := by
    have h := hmem (y + z) (S.add_mem hy hz) hsum
    rw [Nat.cast_add] at h
    rcases h with h | h | h
    · exact h
    · exact (hz₀ (by simpa using h)).elim
    · exact (hy₀ (by simpa using h)).elim
  have hdbl : (y : ZMod e) + y = z := by
    have h := hmem (y + y) (S.add_mem hy hy) (by omega)
    rw [Nat.cast_add] at h
    rcases h with h | h | h
    · exact (hne (add_left_cancel (h.trans hzero.symm))).elim
    · exact (hy₀ (by simpa using h)).elim
    · exact h
  have hy₃ : 3 * (y : ZMod e) = 0 := calc
    _ = (y : ZMod e) + (y + y) := by ring
    _ = 0 := by rw [hdbl, hzero]
  have hz₃ : 3 * (z : ZMod e) = 0 := by rw [← hdbl, mul_add, hy₃, add_zero]
  have hdiv : e ∣ (prefixMembers S E).gcd (fun m => 3 * id m) := by
    apply Finset.dvd_gcd
    intro m hm
    obtain ⟨⟨-, hmE⟩, hmS⟩ := mem_prefixMembers.mp hm
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [id_eq, Nat.cast_mul, Nat.cast_ofNat]
    rcases hmem m hmS hmE with h | h | h
    · rw [h, mul_zero]
    · rwa [h]
    · rwa [h]
  rw [Finset.gcd_mul_left, hg] at hdiv
  have hd : e ∣ 3 := by simpa using hdiv
  exact he.not_ge (Nat.le_of_dvd (by decide) hd)

/-- With four fine labels and three projected labels, the sparse zero
class and the two disjoint nonzero classes cost less than the band base. -/
theorem outer_sparse_outside {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k) (hk : 10 ≤ k)
    (hg : OuterGcd U S s)
    (hsp : ∀ᶠ n in U, SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2))
    {d e : ℕ} (he : k + 2 ≤ e) (he' : e < 2 * k - 2) (hed : e ∣ d)
    (hord : d = 2 * e ∨ d = 3 * e) (hrank : 3 * k + 2 ≤ d) (_hhi : 3 * d ≤ 10 * k)
    (hfix : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ ¬ e ∣ n ∧
      (rowResidues (S n) d ⌊s * n⌋₊).card = 4 ∧ (rowResidues (S n) e ⌊s * n⌋₊).card = 3 ∧
      ∃ r ∈ rowResidues (S n) d ⌊s * n⌋₊, r ≠ 0 ∧ (r.cast : ZMod e) = 0) : False := by
  have he₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hcoeff : (2 * (e : ℝ) + d) * (k + 3) < 2 * e * d := by
    rcases hord with h | h
    · have hlt : (k : ℝ) + 3 < e := by exact_mod_cast (show k + 3 < e by omega)
      rw [h, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [mul_lt_mul_of_pos_left hlt he₀]
    · have hlt : 5 * ((k : ℝ) + 3) < 6 * e := by
        exact_mod_cast (show 5 * (k + 3) < 6 * e by omega)
      rw [h, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [mul_lt_mul_of_pos_left hlt he₀]
  have hm : 0 < P s := (sub_pos.mpr D.hl).trans_le ((le_max_right _ _).trans D.hm)
  have hs := (le_mul_bandBase k s).trans (mul_le_mul_of_nonneg_left D.hm (by positivity))
  have hgap : (2 * (e : ℝ) + d) * s + 0 < 2 * e * d * P s := by
    linarith only [mul_lt_mul_of_pos_right hcoeff hm,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (e : ℝ) + d by positivity)]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (4 * (e : ℝ) * d)).mono_left D.hP.le_atTop
  have hlarge := (hlim.const_add ((2 * (e : ℝ) + d) * s)).eventually_lt
    ((D.hP.tendsto s).const_mul (2 * (e : ℝ) * d)) hgap
  have hnat : ∀ᶠ n : ℕ in U, 0 < n := D.hP.le_atTop (eventually_gt_atTop 0)
  unfold OuterGcd at hg
  obtain ⟨n, hx, hn, hg, hsp, ⟨hdx, -, hen, hd, hc, hr⟩, hlt⟩ :=
    (D.hx.and (hnat.and (hg.and (hsp.and (hfix.and hlarge))))).exists
  have hcount := outer_sparse_outside_count hx (fun _ hS hpos => Nat.sInf_le ⟨hpos, hS⟩)
    hdx hen he' hed hsp hd hc hr (by
      intro y z hy hz _ _ hy₀ hz₀ hne
      rcases le_total y z with h | h
      · exact outer_sparse_outside_ordered (by omega) hg hc hy hz hy₀ hz₀ hne h
      · rw [add_comm]
        exact outer_sparse_outside_ordered (by omega) hg hc hz hy hz₀ hy₀ hne.symm h)
  let E := ⌊s * n⌋₊
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (D.ha.trans D.hs) hn₀.le)
  have hreal : 2 * (e : ℝ) * d * semigroupPrefixCard (S n) E ≤
      (2 * (e : ℝ) + d) * E + 4 * e * d := by exact_mod_cast hcount
  change (2 * (e : ℝ) + d) * s + (4 * (e : ℝ) * d) / n <
    2 * (e : ℝ) * d * ((semigroupPrefixCard (S n) E : ℝ) / n) at hlt
  rw [← mul_div_assoc, lt_div_iff₀ hn₀, add_mul, div_mul_cancel₀ _ hn₀.ne'] at hlt
  linarith only [hreal, hlt, mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * (e : ℝ) + d by positivity)]

end Erdos361.Reciprocal
