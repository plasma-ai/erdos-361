module

public import Erdos361.UpperBound.Outer.Band
public import Erdos361.UpperBound.Outer.Envelope
public import Erdos361.UpperBound.Outer.Kneser
public import Erdos361.UpperBound.Outer.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outer bound without a dense phase

Let `x` be the least positive member of a submonoid `S` that omits `n`, and suppose every
integer through `k + 1` divides `n`. Put `J = 2k - 2`. The phases are sparse when every coset of
a subgroup of index below `J` that misses `n` holds at most half of its points in the residues
modulo `x` of `S` through the cutoff. Kneser's theorem bounds each row of the exact row count by
the envelope, and the right-endpoint sums of the envelope give an integral bound. For `k ≥ 550`
and a least element below `96 / 1000` of the cutoff, the count is strictly below the band base. -/

@[expose] public section

namespace Erdos361

open Classical in
/-- Every coset of a subgroup of the residues modulo `x` that misses `n` and has index below `J`
holds at most half of its points in the row through `E`. -/
def SparsePhases (S : AddSubmonoid ℕ) (n x E J : ℕ) : Prop :=
  ∀ H : AddSubgroup (ZMod x), (n : ZMod x) ∉ H → H.index < J → ∀ g : ZMod x,
    2 * ((rowResidues S x E).filter fun u => u - g ∈ H).card ≤ Nat.card H

/-- One row through `Y ≤ E` whose arity `h ≥ k` keeps its sums below `n + x` has at most
`x E(y) / J` residues whenever `J ≤ h y`. -/
theorem row_card_le_sparseEnvelope {S : AddSubmonoid ℕ} {n x E k h Y : ℕ} {y : ℝ}
    (hk : 2 ≤ k) (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hsparse : SparsePhases S n x E (2 * k - 2))
    (hYE : Y ≤ E) (hhk : k ≤ h) (hhY : h * Y < n + x)
    (hJy : ((2 * k - 2 : ℕ) : ℝ) ≤ h * y) :
    ((2 * k - 2 : ℕ) : ℝ) * (rowResidues S x Y).card ≤ x * sparseEnvelope y := by
  have : NeZero x := ⟨hx.ne'⟩
  obtain ⟨H, hnH, j, hj, hkn, -⟩ := exists_addSubgroup_of_notMem_sumFinset
    (zero_mem_rowResidues S x Y) (by omega : 1 ≤ h)
    (natCast_notMem_sumFinset_rowResidues hxS hn hhY)
  have hcard : Nat.card H * H.index = x := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
  have hd0 : 0 < H.index := by
    rcases Nat.eq_zero_or_pos H.index with h0 | h0
    · rw [h0, Nat.mul_zero] at hcard
      omega
    · exact h0
  have hd : k + 2 ≤ H.index := by
    by_contra hlt
    exact not_index_dvd_of_natCast_notMem hnH (hdiv _ hd0 (by omega))
  have hsub : (rowResidues S x Y).card ≤ j * Nat.card H := by
    rw [← hj]
    apply Finset.card_le_card
    intro u hu
    exact Finset.mem_add.mpr ⟨u, hu, 0, OpenMathAgents.zero_mem_subFin H, add_zero u⟩
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hpos : 0 < (rowResidues S x Y).card := Finset.card_pos.mpr ⟨0, zero_mem_rowResidues S x Y⟩
    rw [show j = 0 by omega, Nat.zero_mul] at hsub
    omega
  have hJ : ((2 * k - 2 : ℕ) : ℝ) = 2 * k - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hdR : (k : ℝ) + 2 ≤ H.index := by exact_mod_cast hd
  have hηR : (0 : ℝ) < Nat.card H := by
    have : 0 < Nat.card H := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hcard; omega
    exact_mod_cast this
  have hxR : (x : ℝ) = Nat.card H * H.index := by exact_mod_cast hcard.symm
  have hsubR : ((rowResidues S x Y).card : ℝ) ≤ j * Nat.card H := by exact_mod_cast hsub
  have hone := one_le_sparseEnvelope y
  rw [hJ] at hJy ⊢
  rw [hxR]
  rcases lt_or_ge H.index (2 * k - 2) with hsmall | hlarge
  · -- A small index is sparse: `D` has at most half the points of its cosets, and `j ≤ 2`.
    have hhalf := two_mul_card_le_card_add_subFin (rowResidues_mono S x hYE)
      (hsparse H hnH hsmall)
    rw [hj] at hhalf
    have hhalfR : 2 * ((rowResidues S x Y).card : ℝ) ≤ j * Nat.card H := by exact_mod_cast hhalf
    have hj2 : j ≤ 2 := by
      by_contra hj3
      have := Nat.mul_le_mul_left h (show 2 ≤ j - 1 by omega)
      omega
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · push_cast at hhalfR
      nlinarith
    · -- Two cosets force `h + 2 ≤ index < J ≤ h y`, so `y > 1` and the envelope is two.
      have hhd : (h : ℝ) + 2 ≤ 2 * k - 2 := by
        have : h + 2 < 2 * k - 2 + 1 := by omega
        have hcast : ((h + 2 : ℕ) : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        push_cast at hcast
        rw [Nat.cast_sub (by omega)] at hcast
        push_cast at hcast
        linarith
      have hy1 : 1 ≤ y := by
        by_contra hy
        have hh0 : (0 : ℝ) ≤ h := by positivity
        nlinarith
      have htwo : 2 ≤ sparseEnvelope y := by
        have hmin : min (2 * y) 2 = 2 := min_eq_right (by linarith)
        unfold sparseEnvelope
        rw [hmin]
        exact (le_max_right 1 2).trans (le_max_left _ _)
      push_cast at hhalfR
      nlinarith
  · -- A large index `d = r J` gives `J j / d ≤ E(y)` from `j - 1 ≤ r y`.
    have hlargeR : (2 * k - 2 : ℝ) ≤ H.index := by
      have hcast : ((2 * k - 2 : ℕ) : ℝ) ≤ H.index := by exact_mod_cast hlarge
      rw [Nat.cast_sub (by omega)] at hcast
      push_cast at hcast
      exact hcast
    have hJpos : (0 : ℝ) < 2 * k - 2 := by linarith
    have hrank : ((j : ℝ) - 1) * h ≤ H.index := by
      have hnat : h * (j - 1) ≤ H.index := by omega
      have hcast : ((h * (j - 1) : ℕ) : ℝ) ≤ H.index := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub hj1] at hcast
      push_cast at hcast
      linarith
    have hy0 : 0 ≤ y := by
      by_contra hneg
      have : (h : ℝ) * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg h) (not_le.mp hneg).le
      linarith
    have hratio : (j : ℝ) - 1 ≤ H.index / (2 * k - 2) * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hJpos]
      have hj1R : (0 : ℝ) ≤ j - 1 := by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      calc ((j : ℝ) - 1) * (2 * k - 2) ≤ (j - 1) * (h * y) := mul_le_mul_of_nonneg_left hJy hj1R
        _ = (j - 1) * h * y := by ring
        _ ≤ H.index * y := mul_le_mul_of_nonneg_right hrank hy0
    have henv := div_le_sparseEnvelope hj1 ((one_le_div hJpos).mpr hlargeR) hratio
    rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)] at henv
    nlinarith

/-- The count without a dense phase, as the integral of the envelope plus the rectangle errors.
With `J = 2k - 2` and `λ = J s / (1 - s)`, the positive members of `S` through `⌊s n⌋` number
at most `n (1 - s) (3 λ² / 4 + 7 / 12) / J² + λ x / J`. -/
theorem semigroupPrefixCard_le_of_sparsePhases {S : AddSubmonoid ℕ} {n x k : ℕ} {s : ℝ}
    (hk : 3 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hsparse : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)) :
    let J : ℝ := 2 * k - 2
    let top := J * s / (1 - s)
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤
      n * ((1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12)) + top * x / J := by
  intro J top
  set E := ⌊s * n⌋₊
  set M := E / x
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hks' : 1 ≤ ((k : ℝ) + 1) * s := by
    have h := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ k + 1 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 < s := by nlinarith
  have hu : 0 < 1 - s := by nlinarith
  have hJ : 0 < J := by simp only [J]; linarith
  have hJcast : ((2 * k - 2 : ℕ) : ℝ) = J := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hkE : k * E ≤ n := by
    have : (k : ℝ) * E ≤ n := by nlinarith
    exact_mod_cast this
  have hMx : M * x ≤ E := Nat.div_mul_le_self E x
  have hMxR : (M : ℝ) * x ≤ E := by exact_mod_cast hMx
  have htop : 4 / 3 ≤ top := by
    simp only [top, J]
    rw [le_div_iff₀ hu]
    nlinarith
  -- The heights `y i = J (E - i x) / (n (1 - s))` step down by `w = J x / (n (1 - s))`.
  set y₀ := J * E / (n * (1 - s))
  set w := J * x / (n * (1 - s))
  have hw : 0 < w := by positivity
  have hy₀ : y₀ ≤ top := by
    simp only [y₀, top]
    rw [div_le_div_iff₀ (by positivity) hu]
    nlinarith
  have hMw : M * w ≤ y₀ := by
    simp only [w, y₀]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hrow (i : ℕ) (hi : i ∈ Finset.range M) :
      J * (rowResidues S x (E - i * x)).card ≤ x * sparseEnvelope (y₀ - i * w) := by
    have hiM := Finset.mem_range.mp hi
    have hix : i * x + x ≤ E := by
      have := Nat.mul_le_mul_right x (show i + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this
      omega
    obtain ⟨Y, hYdef⟩ : ∃ Y, Y = E - i * x := ⟨_, rfl⟩
    rw [← hYdef]
    have hY : x ≤ Y := by omega
    have hYpos : 0 < Y := by omega
    -- The arity `h = ⌊(n + x - 1) / Y⌋` keeps `h Y < n + x ≤ (h + 1) Y`.
    obtain ⟨h, hhY, hhY'⟩ : ∃ h, h * Y < n + x ∧ n + x ≤ (h + 1) * Y := by
      refine ⟨(n + x - 1) / Y, ?_, ?_⟩
      · have := Nat.div_mul_le_self (n + x - 1) Y
        omega
      · have := Nat.lt_div_mul_add (a := n + x - 1) hYpos
        rw [Nat.add_one_mul]
        omega
    have hhk : k ≤ h := by
      have hlt : k * Y < (h + 1) * Y := by
        have := Nat.mul_le_mul_left k (show Y ≤ E by omega)
        omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
    have hheight : y₀ - i * w = J * Y / (n * (1 - s)) := by
      have hcast : (Y : ℝ) = E - i * x := by
        rw [hYdef, Nat.cast_sub (by omega), Nat.cast_mul]
      rw [hcast]
      simp only [y₀, w]
      field_simp
    have hJy : ((2 * k - 2 : ℕ) : ℝ) ≤ h * (y₀ - i * w) := by
      rw [hJcast, hheight, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hcover : (n : ℝ) + x ≤ (h + 1) * Y := by exact_mod_cast hhY'
      have hYE : (Y : ℝ) ≤ E := by exact_mod_cast (show Y ≤ E by omega)
      nlinarith
    have hbound := row_card_le_sparseEnvelope (by omega) hn hxS hx hdiv hsparse
      (show Y ≤ E by omega) hhk hhY hJy
    rwa [hJcast] at hbound
  have hsum := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hriemann := sum_sparseEnvelope_le_integral hw.le hMw hy₀
  rw [integral_sparseEnvelope htop, ← Finset.mul_sum] at hriemann
  have hcount := semigroupPrefixCard_eq_sum_rowResidues hxS hx hmin E
  have hcountR : (semigroupPrefixCard S E : ℝ) =
      ∑ i ∈ Finset.range M, ((rowResidues S x (E - i * x)).card : ℝ) := by
    rw [hcount, Nat.cast_sum]
  rw [← hcountR] at hsum
  -- Combine: `J c ≤ x Σ E(y i) ≤ (x / w) (F(λ) + M w²)` and `M w ≤ λ`.
  have hxw : (x : ℝ) = w * (n * (1 - s) / J) := by
    simp only [w]
    field_simp
  have hMw2 : (M : ℝ) * w ^ 2 ≤ top * w := by nlinarith
  have hfactor : 0 ≤ n * (1 - s) / J := by positivity
  have hmain : J * (semigroupPrefixCard S E : ℝ) ≤
      n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12) + top * x := by
    calc J * (semigroupPrefixCard S E : ℝ)
        ≤ x * ∑ i ∈ Finset.range M, sparseEnvelope (y₀ - i * w) := hsum
      _ = n * (1 - s) / J * (w * ∑ i ∈ Finset.range M, sparseEnvelope (y₀ - i * w)) := by
          rw [hxw]
          ring
      _ ≤ n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12 + M * w ^ 2) :=
          mul_le_mul_of_nonneg_left hriemann hfactor
      _ ≤ n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12 + top * w) :=
          mul_le_mul_of_nonneg_left (by linarith) hfactor
      _ = n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12) + top * x := by
          rw [hxw]
          ring
  rw [← le_div_iff₀' hJ] at hmain
  calc (semigroupPrefixCard S E : ℝ)
      ≤ (n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12) + top * x) / J := hmain
    _ = n * ((1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12)) + top * x / J := by
        field_simp

/-- Without a dense phase, on a band of index `k ≥ 550` and with least element below
`96 / 1000` of the cutoff, the count is strictly below the band base. -/
theorem semigroupPrefixCard_lt_bandBase_of_sparsePhases {S : AddSubmonoid ℕ} {n x k : ℕ}
    {s : ℝ} (hk : 550 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hsparse : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)) (hlow : 1000 * (x : ℝ) < 96 * s * n) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) < n * bandBase k s := by
  have hbound := semigroupPrefixCard_le_of_sparsePhases (by omega) hs hs' hn hxS hx hmin hdiv
    hsparse
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hclose := sparse_closing hk hs hs' (a := x / n) (by positivity)
    (by rw [mul_div_assoc', div_lt_iff₀ hnR]; linarith)
  simp only at hbound hclose
  set J : ℝ := 2 * k - 2
  set top := J * s / (1 - s)
  have hn' : (n : ℝ) ≠ 0 := hnR.ne'
  calc (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ)
      ≤ n * ((1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12)) + top * x / J := hbound
    _ = n * ((1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) + top * (x / n) / J) := by
        field_simp
    _ < n * bandBase k s := mul_lt_mul_of_pos_left hclose hnR

end Erdos361
