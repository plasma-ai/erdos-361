module

public import Erdos361.UpperBound.Outer.CandidateBounds
public import Erdos361.UpperBound.Outer.LevLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer bound with a large least element

Let `x ≥ 96 s n / 1000` be the least positive member of a submonoid `S` that omits `n`, and let
`A` be the positive members of `S` through `E = ⌊s n⌋`, with greatest point `β`. Suppose
`|A| > n L + 2`, where `L` is the candidate and `B ≤ L` the base of the band. All points of `A`
lie in the class of `x` modulo the gcd `d` of the differences. If `gcd(x, d)` does not divide
`n`, all points are multiples of it and `|A| ≤ n L`. Otherwise put `T = d (|A| - 1)`,
`P = x + β + T` and `Q = x + β - T`, and let `κ` be Lev's parameter.

The convex quadratic `(s n + T)² - x² - n (T - d)` is at most zero on `[n B, s n]` once
`n ≥ 10000 (k + 3)³`, since `(s + B)² - B < (96 / 1000)² s²`. This gives `(κ + 1) P ≤ n`. The
least multiplier `H` with `H x ≡ n (mod d)` and `2 n ≤ H P` then also has `H Q ≤ 2 n`, as
consecutive candidates `2 n / H` are closer than `2 T`. Lev's Theorem 2 puts `n` into `S`, a
contradiction. -/

@[expose] public section

namespace Erdos361

/-- The closing inequality of the large minimum. With `n ≥ 10000 (k + 3)³`, `1 ≤ d ≤ k + 3`,
`1000 x ≥ 96 s n`, `β ≤ s n`, `n B ≤ T ≤ β - x`, `2 d ≤ T` and
`(κ + 1)(T - d) ≤ β - x + T - 2 d`, the product `(κ + 1)(x + β + T)` is at most `n`. -/
theorem succ_mul_le_of_large {k : ℕ} (hk : 550 ≤ k) {s : ℝ} (hs : 1 / ((k : ℝ) + 1) ≤ s)
    (hs' : s ≤ 1 / k) {n x β T d κ : ℝ} (hN : 10000 * ((k : ℝ) + 3) ^ 3 ≤ n) (hd : 1 ≤ d)
    (hdk : d ≤ k + 3) (hx : 96 * s * n ≤ 1000 * x) (hβ : β ≤ s * n)
    (hTlo : n * bandBase k s ≤ T) (hTβ : T ≤ β - x) (hTd : 2 * d ≤ T)
    (hκ : (κ + 1) * (T - d) ≤ β - x + T - 2 * d) : (κ + 1) * (x + β + T) ≤ n := by
  set B := bandBase k s
  have hk' : (550 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs550 : s ≤ 1 / 550 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hB' : B ≤ s ^ 2 := bandBase_le_sq (by omega) hs hs'
  have hmargin := sq_add_bandBase_sub_le hk hs hs'
  have hn0 : 0 ≤ n := le_trans (by positivity) hN
  -- On `[n B, s n]` the quadratic `(s n + T)² - n T` is largest at `T = n B`.
  have hfac : T + n * B + 2 * (s * n) - n ≤ 0 := by
    have h₁ : n * B ≤ n * s ^ 2 := mul_le_mul_of_nonneg_left hB' hn0
    have hss : s ^ 2 ≤ s := by
      rw [sq]
      exact mul_le_of_le_one_left hs0.le (by linarith)
    have h₂ : n * s ^ 2 ≤ n * s := mul_le_mul_of_nonneg_left hss hn0
    have h₃ : n * s ≤ n * (1 / 550) := mul_le_mul_of_nonneg_left hs550 hn0
    linarith
  have hprod : (T - n * B) * (T + n * B + 2 * (s * n) - n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
  have hφ₁ : (s * n + T) ^ 2 - n * T ≤ (s * n + n * B) ^ 2 - n * (n * B) := by linarith
  have hφ₂ : (s * n + n * B) ^ 2 - n * (n * B) ≤ 2751 / 302500 * s ^ 2 * n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmargin (sq_nonneg n)
    linarith
  have hx2 : (96 / 1000 * s * n) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hβT : (β + T) ^ 2 ≤ (s * n + T) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- `d ≤ (96² / 10⁶ - 2751 / 302500) s² n`, since `n ≥ 10000 (k + 3)³` and `(k + 1) s ≥ 1`.
  have hs1 : 1 ≤ ((k : ℝ) + 1) * s := by
    rw [div_le_iff₀ (by positivity)] at hs
    linarith
  have hsq : 1 ≤ (((k : ℝ) + 1) * s) ^ 2 := one_le_pow₀ hs1
  have hcube : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) ^ 3 := by
    have h : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 3) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ((k : ℝ) + 3) ^ 3 := by ring
  have hsn : 10000 * ((k : ℝ) + 3) ≤ s ^ 2 * n := by
    calc 10000 * ((k : ℝ) + 3) ≤ 10000 * ((k : ℝ) + 3) * (((k : ℝ) + 1) * s) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hsq
      _ = s ^ 2 * (10000 * (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 3))) := by ring
      _ ≤ s ^ 2 * (10000 * ((k : ℝ) + 3) ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
      _ ≤ s ^ 2 * n := mul_le_mul_of_nonneg_left hN (sq_nonneg s)
  have hdδ : n * d ≤ (9216 / 1000000 - 2751 / 302500) * s ^ 2 * n ^ 2 := by
    have h₁ : d ≤ (9216 / 1000000 - 2751 / 302500) * (s ^ 2 * n) := by linarith
    have := mul_le_mul_of_nonneg_left h₁ hn0
    linarith
  have hφ : (β + T) ^ 2 - x ^ 2 ≤ n * (T - d) := by linarith
  -- `(κ + 1) P (T - d) ≤ ((β + T)² - x²) ≤ n (T - d)`.
  have hP0 : 0 ≤ x + β + T := by linarith
  have h₁ : (κ + 1) * (T - d) * (x + β + T) ≤ (β - x + T - 2 * d) * (x + β + T) :=
    mul_le_mul_of_nonneg_right hκ hP0
  have h₂ : (β - x + T - 2 * d) * (x + β + T) ≤ (β + T) ^ 2 - x ^ 2 := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * d) hP0]
  have hmain : (κ + 1) * (x + β + T) * (T - d) ≤ n * (T - d) := by linarith
  exact le_of_mul_le_mul_right hmain (by linarith)

/-- The least multiplier `H` with `H x ≡ n (mod d)` and `2 n ≤ H P` lies in the window
`H Q ≤ 2 n ≤ H P` and has `H ≥ 2 (κ + 1)`. This needs `(κ + 1) P ≤ n`, the bound
`(k + d) Q ≤ 2 n` for small `H`, and the gap bound for `H - d ≥ k + 1`. -/
theorem exists_mul_mem_window {n d x P Q κ k : ℕ} (hd : 0 < d) (hP : 0 < P)
    (hκP : (κ + 1) * P ≤ n) (hsmall : (k + d) * Q ≤ 2 * n)
    (hgap : ∀ H', k + 1 ≤ H' → H' * P < 2 * n → (H' + d) * Q ≤ 2 * n)
    (hH₀ : ∃ H₀, H₀ * x ≡ n [MOD d]) :
    ∃ H, 2 * (κ + 1) ≤ H ∧ H * x ≡ n [MOD d] ∧ H * Q ≤ 2 * n ∧ 2 * n ≤ H * P := by
  classical
  obtain ⟨H₀, hH₀⟩ := hH₀
  have hex : ∃ H, H * x ≡ n [MOD d] ∧ 2 * n ≤ H * P := by
    refine ⟨H₀ + d * (2 * n), ?_, ?_⟩
    · have heq : (H₀ + d * (2 * n)) * x = H₀ * x + d * (2 * n * x) := by ring
      rw [heq]
      show (H₀ * x + d * (2 * n * x)) % d = n % d
      rw [Nat.add_mul_mod_self_left]
      exact hH₀
    · have h₁ : 2 * n ≤ d * (2 * n) := Nat.le_mul_of_pos_left _ hd
      have h₂ : d * (2 * n) ≤ d * (2 * n) * P := Nat.le_mul_of_pos_right _ hP
      have h₃ : d * (2 * n) * P ≤ (H₀ + d * (2 * n)) * P :=
        Nat.mul_le_mul_right P (Nat.le_add_left _ _)
      omega
  obtain ⟨H, ⟨hHx, hHP⟩, hHmin⟩ : ∃ H, (H * x ≡ n [MOD d] ∧ 2 * n ≤ H * P) ∧
      ∀ H' < H, ¬ (H' * x ≡ n [MOD d] ∧ 2 * n ≤ H' * P) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun H' h => Nat.find_min hex h⟩
  refine ⟨H, ?_, hHx, ?_, hHP⟩
  · have : 2 * (κ + 1) * P ≤ H * P := by
      calc 2 * (κ + 1) * P = 2 * ((κ + 1) * P) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hκP
        _ ≤ H * P := hHP
    exact Nat.le_of_mul_le_mul_right this hP
  · rcases Nat.lt_or_ge (k + d) H with hlt | hle
    · -- The previous eligible multiplier `H - d ≥ k + 1` falls short of `2 n`.
      have hH'x : (H - d) * x ≡ n [MOD d] := by
        have heq : (H - d) * x + d * x = H * x := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hshift : (H - d) * x ≡ H * x [MOD d] := by
          show (H - d) * x % d = H * x % d
          rw [← heq, Nat.add_mul_mod_self_left]
        exact hshift.trans hHx
      have hH'P : (H - d) * P < 2 * n := by
        by_contra hge
        exact hHmin (H - d) (by omega) ⟨hH'x, not_lt.mp hge⟩
      have := hgap (H - d) (by omega) hH'P
      rwa [Nat.sub_add_cancel (by omega)] at this
    · exact (Nat.mul_le_mul_right Q hle).trans hsmall

/-- Lev's window gives the candidate count with an additive error of two if
`(κ + 1)(x + β + T) ≤ n` holds for every admissible greatest point `β`, spread `T`,
lattice step `d` and Lev parameter `κ`. -/
theorem semigroupPrefixCard_le_of_levWindow {S : AddSubmonoid ℕ} {n x k : ℕ} {s : ℝ}
    (hk : 2 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hn : n ∉ S) (hxS : x ∈ S)
    (hx0 : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hbound : ∀ {β T d κ : ℝ}, 1 ≤ d → d ≤ k + 3 → β ≤ s * n → n * bandBase k s ≤ T →
      T ≤ β - x → 2 * d ≤ T → (κ + 1) * (T - d) ≤ β - x + T - 2 * d →
      (κ + 1) * (x + β + T) ≤ n) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 2 := by
  classical
  set E := ⌊s * n⌋₊
  set A := (Finset.Icc 1 E).filter (· ∈ S)
  have hcA : semigroupPrefixCard S E = A.card := by
    unfold semigroupPrefixCard
    rfl
  obtain ⟨c, hc⟩ : ∃ c, c = A.card := ⟨_, rfl⟩
  rw [hcA, ← hc]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs2 : s ≤ 1 / 2 :=
    hs'.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  set B := bandBase k s
  set L := lowCutoffCandidate s n
  have hBL : B ≤ L := bandBase_le_lowCutoffCandidate (by omega) hs hs' hs2 n
  have hB1 : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB1
  by_contra hexc
  rw [not_le] at hexc
  have hnBL : (n : ℝ) * B ≤ n * L := mul_le_mul_of_nonneg_left hBL hnR.le
  have hnB0 : 0 < (n : ℝ) * B := mul_pos hnR hBpos
  have hcB : (n : ℝ) * B + 1 < (c : ℝ) - 1 := by linarith
  have hc3 : 3 ≤ c := by
    have h₁ : (2 : ℝ) < c := by linarith
    have h₂ : 2 < c := by exact_mod_cast h₁
    omega
  -- `x` is the least point of `A`.
  have hAmem (a : ℕ) (ha : a ∈ A) : 1 ≤ a ∧ a ≤ E ∧ a ∈ S := by
    obtain ⟨haI, haS⟩ := Finset.mem_filter.mp ha
    have := Finset.mem_Icc.mp haI
    exact ⟨this.1, this.2, haS⟩
  have hxa (a : ℕ) (ha : a ∈ A) : x ≤ a := hmin a (hAmem a ha).2.2 (hAmem a ha).1
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hxE : x ≤ E := (hxa a₀ ha₀).trans (hAmem a₀ ha₀).2.1
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, hxE⟩, hxS⟩
  -- All points lie in the class of `x` modulo the gcd `d` of the differences.
  set d := A.gcd fun a => a - x
  have hdvd (a : ℕ) (ha : a ∈ A) : d ∣ a - x := Finset.gcd_dvd ha
  have hd0 : 0 < d := by
    by_contra h0
    have hall := Finset.gcd_eq_zero_iff.mp (show d = 0 by omega)
    have hsub : A ⊆ {x} := fun a ha => Finset.mem_singleton.mpr (by
      have := hall a ha
      have := hxa a ha
      omega)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hmod (a : ℕ) (ha : a ∈ A) : a ≡ x [MOD d] :=
    ((Nat.modEq_iff_dvd' (hxa a ha)).mpr (hdvd a ha)).symm
  set β := A.max' ⟨x, hxA⟩
  have hβA : β ∈ A := A.max'_mem _
  have hβE : β ≤ E := (hAmem β hβA).2.1
  have hA (a : ℕ) (ha : a ∈ A) : x ≤ a ∧ a ≤ β ∧ a ≡ x [MOD d] :=
    ⟨hxa a ha, A.le_max' a ha, hmod a ha⟩
  have hβR : (β : ℝ) ≤ s * n := le_trans (by exact_mod_cast hβE) hER
  -- If `gcd(x, d)` does not divide `n`, all points are multiples of it.
  by_cases hg : Nat.gcd x d ∣ n
  swap
  · have hg0 : 0 < Nat.gcd x d := Nat.gcd_pos_of_pos_right x hd0
    have hcard := card_le_div (T := A) (a := 0) (b := E) hg0 fun a ha =>
      ⟨(hAmem a ha).1, (hAmem a ha).2.1, ((hmod a ha).of_dvd (Nat.gcd_dvd_right x d)).trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left x d))⟩
    rw [Nat.sub_zero, ← hc] at hcard
    have hcR : (c : ℝ) ≤ (E : ℝ) / Nat.gcd x d := (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
    have hsg := div_le_lowCutoffCandidate hs0 hs2 hn0 hg0 hg
    have hEg : (E : ℝ) / Nat.gcd x d ≤ n * (s / Nat.gcd x d) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hsg hnR.le]
  obtain ⟨H₀, hH₀⟩ := exists_mul_modEq_of_gcd_dvd hd0 hg
  -- The normalized set has gcd one.
  have hgcd : (A.image fun a => (a - x) / d).gcd id = 1 := by
    obtain ⟨g', hg'⟩ : ∃ g', g' = (A.image fun a => (a - x) / d).gcd id := ⟨_, rfl⟩
    rw [← hg']
    have hdvd' : g' * d ∣ d := Finset.dvd_gcd fun a ha => by
      have h₁ : g' ∣ (a - x) / d := by
        rw [hg']
        exact Finset.gcd_dvd (f := id) (Finset.mem_image_of_mem _ ha)
      have h₂ := Nat.mul_dvd_mul_right h₁ d
      rwa [Nat.div_mul_cancel (hdvd a ha)] at h₂
    have hle := Nat.le_of_dvd hd0 hdvd'
    rcases Nat.lt_or_ge g' 2 with hlt | hge
    · rcases Nat.lt_or_ge g' 1 with h0 | h1
      · rw [show g' = 0 by omega, Nat.zero_mul, Nat.zero_dvd] at hdvd'
        omega
      · omega
    · have := Nat.mul_le_mul_right d hge
      omega
  -- Lev's parameter `κ` and the spread `T = d (c - 1) ≤ β - x`.
  obtain ⟨hcardA', -, -, hsubA', -⟩ := normalize_facts hxA hβA hA
  obtain ⟨L', hL'⟩ : ∃ L', L' = (β - x) / d := ⟨_, rfl⟩
  rw [← hL'] at hsubA'
  rw [← hc] at hcardA'
  have hxβ : x ≤ β := hxa β hβA
  have hdL : d * L' = β - x := by
    rw [hL']
    exact Nat.mul_div_cancel' (hdvd β hβA)
  have hcL : c ≤ L' + 1 := by
    have := Finset.card_le_card hsubA'
    rw [Nat.card_Icc, hcardA'] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (L' - 1) / (c - 2) := ⟨_, rfl⟩
  have hκ1 : κ * (c - 2) ≤ L' - 1 := hκ ▸ Nat.div_mul_le_self _ _
  obtain ⟨T, hT⟩ : ∃ T, T = d * (c - 1) := ⟨_, rfl⟩
  have hTβ : T ≤ β - x := by
    rw [hT, ← hdL]
    exact Nat.mul_le_mul_left d (by omega)
  have hTd : 2 * d ≤ T := by
    have := Nat.mul_le_mul_left d (show 2 ≤ c - 1 by omega)
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hTR : (T : ℝ) = d * ((c : ℝ) - 1) := by
    rw [hT, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
  have hβxR : ((β - x : ℕ) : ℝ) = (β : ℝ) - x := Nat.cast_sub hxβ
  have hTβR : (T : ℝ) ≤ (β : ℝ) - x := by
    rw [← hβxR]
    exact_mod_cast hTβ
  have hTlo : (d : ℝ) * (n * B) ≤ T := by
    rw [hTR]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hTnB : (n : ℝ) * B ≤ T := (le_mul_of_one_le_left hnB0.le hdR).trans hTlo
  have hdk : (d : ℝ) ≤ k + 3 := by
    have hsB := mul_le_mul_of_nonneg_right (le_mul_bandBase k s) hnR.le
    have h₁ : (d : ℝ) * (n * B) ≤ ((k : ℝ) + 3) * (n * B) := by
      have hx0R : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      linarith
    exact le_of_mul_le_mul_right h₁ hnB0
  have hκR : ((κ : ℝ) + 1) * (T - d) ≤ β - x + T - 2 * d := by
    have h₁ : (κ : ℝ) * ((c : ℝ) - 2) ≤ (L' : ℝ) - 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hκ1
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_two,
        Nat.cast_one] at h
    have h₂ : (d : ℝ) * L' = β - x := by
      rw [← hβxR, ← hdL, Nat.cast_mul]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ d)
    rw [hTR]
    linarith
  have hκP := hbound hdR hdk hβR hTnB hTβR (by exact_mod_cast hTd) hκR
  -- The window `[Q, P]` for `2 n / H`, with `P = x + β + T` and `Q = x + β - T`.
  obtain ⟨P, hP⟩ : ∃ P, P = x + β + T := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x + β - T := ⟨_, rfl⟩
  have hQP : Q + 2 * T = P := by omega
  have hQβ : Q + 2 * T ≤ 2 * β := by omega
  have hκPN : (κ + 1) * P ≤ n := by
    rw [hP]
    exact_mod_cast hκP
  have hP0 : 0 < P := by omega
  have hQR : (Q : ℝ) ≤ 2 * (n * (s - d * B)) := by
    have h : ((Q + 2 * T : ℕ) : ℝ) ≤ ((2 * β : ℕ) : ℝ) := by exact_mod_cast hQβ
    push_cast at h
    linarith
  have hsmall : (k + d) * Q ≤ 2 * n := by
    have hkd : (0 : ℝ) < (k : ℝ) + d := by positivity
    have h₁ : ((k : ℝ) + d) * (s - d * B) ≤ 1 := by
      have h := sub_le_mul_bandBase k hd0 s
      have : s - d * B ≤ 1 / ((k : ℝ) + d) := by linarith
      calc ((k : ℝ) + d) * (s - d * B) ≤ ((k : ℝ) + d) * (1 / ((k : ℝ) + d)) :=
            mul_le_mul_of_nonneg_left this hkd.le
        _ = 1 := mul_one_div_cancel hkd.ne'
    have h₂ : ((k : ℝ) + d) * Q ≤ 2 * n := by
      calc ((k : ℝ) + d) * Q ≤ ((k : ℝ) + d) * (2 * (n * (s - d * B))) :=
            mul_le_mul_of_nonneg_left hQR hkd.le
        _ = 2 * n * (((k : ℝ) + d) * (s - d * B)) := by ring
        _ ≤ 2 * n * 1 := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = 2 * n := mul_one _
    exact_mod_cast h₂
  have hgap (H' : ℕ) (hH' : k + 1 ≤ H') (hH'P : H' * P < 2 * n) : (H' + d) * Q ≤ 2 * n := by
    have hH'PR : (H' : ℝ) * P < 2 * n := by exact_mod_cast hH'P
    have hH'R : (k : ℝ) + 1 ≤ H' := by exact_mod_cast hH'
    have hPk : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    have hBP : 1 ≤ B * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := (div_le_iff₀ hPk).mp hB1
    have hprod : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ H' * (H' + d) :=
      mul_le_mul hH'R (by linarith) (by positivity) (by positivity)
    have h₂ : (d : ℝ) * n ≤ T * (H' * (H' + d)) := by
      calc (d : ℝ) * n = d * n * 1 := (mul_one _).symm
        _ ≤ d * n * (B * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hBP (by positivity)
        _ = d * (n * B) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by ring
        _ ≤ T * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := mul_le_mul_of_nonneg_right hTlo hPk.le
        _ ≤ T * (H' * (H' + d)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    have h₃ : (d : ℝ) * (H' * P) < d * (2 * n) := mul_lt_mul_of_pos_left hH'PR (by positivity)
    have h₄ : (H' : ℝ) * (d * P) < H' * (2 * T * (H' + d)) := by linarith
    have h₅ : (d : ℝ) * P < 2 * T * (H' + d) := lt_of_mul_lt_mul_left h₄ (Nat.cast_nonneg H')
    have hQ' : (Q : ℝ) = P - 2 * T := by
      have : ((Q + 2 * T : ℕ) : ℝ) = P := by exact_mod_cast hQP
      push_cast at this
      linarith
    have h₆ : ((H' : ℝ) + d) * Q ≤ 2 * n := by
      rw [hQ']
      linarith
    exact_mod_cast h₆
  obtain ⟨H, hH, hHx, hHQ, hHP⟩ := exists_mul_mem_window hd0 hP0 hκPN hsmall hgap ⟨H₀, hH₀⟩
  -- Lev's interval puts `n` into `S`.
  apply hn
  refine mem_of_window hd0 (fun a ha => (hAmem a ha).2.2) hxA hβA hA hgcd (by omega) ?_
    hHx.symm ?_ ?_
  · rw [← hL', ← hc, ← hκ]
    exact hH
  · rw [← hc, ← hT, ← hQ]
    exact hHQ
  · rw [← hc, ← hT, ← hP]
    exact hHP

/-- The count with a large least element. On the band of index `k ≥ 550`, let `x` be the least
positive member of a submonoid `S` that omits `n`, with `1000 x ≥ 96 s n`. If
`n ≥ 10000 (k + 3)³`, the positive members of `S` through `⌊s n⌋` number at most `n L + 2`,
where `L` is the candidate. -/
theorem semigroupPrefixCard_le_of_large {S : AddSubmonoid ℕ} {n x k : ℕ} {s : ℝ}
    (hk : 550 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hn : n ∉ S) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hlarge : 96 * s * n ≤ 1000 * (x : ℝ))
    (hN : 10000 * ((k : ℝ) + 3) ^ 3 ≤ n) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hx0 : 0 < x := by
    by_contra h0
    rw [show x = 0 by omega, Nat.cast_zero, mul_zero] at hlarge
    have : 0 < 96 * s * n := by positivity
    linarith
  refine semigroupPrefixCard_le_of_levWindow (by omega) hs hs' hn hxS hx0 hmin ?_
  intro β T d κ hd hdk hβ hTlo hTβ hTd hκ
  exact succ_mul_le_of_large hk hs hs' hN hd hdk hlarge hβ hTlo hTβ hTd hκ

end Erdos361
