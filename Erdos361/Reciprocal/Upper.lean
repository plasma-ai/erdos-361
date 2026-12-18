module

public import Erdos361.Reciprocal.GoodCore
public import Erdos361.Reciprocal.Lev
public import Erdos361.Reciprocal.Normalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace Erdos361.Reciprocal

/-- A dense set in the linear inverse range represents `n` using at most `h`
terms, allowing repetitions. The size and length assumptions give the two
endpoints of Lev's middle interval after normalization. -/
theorem exists_bounded_repeated_sum {A : Finset ℕ} {q n E h : ℕ} (hq : 2 ≤ q)
    (hdvd : ∀ d : ℕ, 0 < d → d < q → d ∣ n) (hrange : (q - 1) * E ≤ n)
    (hA : A ⊆ Finset.Icc 1 E) (hcard : 2 ≤ A.card) (hdense : E < q * (A.card - 1))
    (hlen : 2 * (q - 1) ≤ h) (hlarge : n ≤ (h - (q - 1)) * A.card) :
    ∃ xs : List ℕ, xs.length ≤ h ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n := by
  obtain ⟨d, L, B, hd, hdcount, hLcount, hLE, hzero, htop, hbounded, hgcd, hBcard, hscale⟩ :=
    exists_gcd_normalization hA hcard
  have hdlt : d < q := by
    by_contra! hqd
    have hmul : A.card * d ≤ E := (Nat.le_div_iff_mul_le hd).mp hdcount
    have hle := (Nat.mul_le_mul_left A.card hqd).trans hmul
    have hsub : q * (A.card - 1) ≤ A.card * q := by
      rw [Nat.mul_comm q]
      exact Nat.mul_le_mul_right q (Nat.sub_le _ _)
    exact (not_lt_of_ge (hsub.trans hle)) hdense
  have hdiv := hdvd d hd hdlt
  have hare : d * (n / d) = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have hκ : L - 1 < ((q - 1) + 1) * (B.card - 2) := by
    have hdL : L ≤ d * L := by
      simpa using Nat.mul_le_mul_right L (show 1 ≤ d by omega)
    rw [show q - 1 + 1 = q by omega, show B.card - 2 = A.card - 1 by omega]
    exact ((Nat.sub_le _ _).trans (hdL.trans hLE)).trans_lt hdense
  have hlower : (q - 1) * L ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    calc
      (q - 1) * L * d = (q - 1) * (d * L) := by ac_rfl
      _ ≤ (q - 1) * E := Nat.mul_le_mul_left _ hLE
      _ ≤ n := hrange
  have hupper : n / d + (q - 1) * L ≤ h * L := by
    have hmul : d * (n / d) ≤ d * ((h - (q - 1)) * L) := calc
      _ = n := hare
      _ ≤ (h - (q - 1)) * A.card := hlarge
      _ ≤ (h - (q - 1)) * (d * L) := Nat.mul_le_mul_left _ hLcount
      _ = _ := by ac_rfl
    have hright : n / d ≤ (h - (q - 1)) * L := Nat.le_of_mul_le_mul_left hmul hd
    have hsplit : (h - (q - 1)) * L + (q - 1) * L = h * L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : q - 1 ≤ h)]
    rw [← hsplit]
    exact Nat.add_le_add_right hright _
  obtain ⟨xs, hxs, hmem, hsum⟩ := exists_list_of_repeated_sum
    (lev_middle_interval hzero htop hbounded hgcd (by omega) hκ hlen hlower hupper) hscale
  exact ⟨xs, hxs, hmem, hsum.trans hare⟩

/-- The linear-range inverse bound for distinct subset sums, in a form uniform
in the endpoint `E` for each `q` and tolerance. -/
theorem linear_inverse_bound (q : ℕ) (η : ℚ) (hq : 2 ≤ q) (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ E : ℕ, (q - 1) * E ≤ n →
      (∀ d : ℕ, 0 < d → d < q → d ∣ n) →
      ∀ A ⊆ Finset.Icc 1 E, Avoids A n → (A.card : ℚ) ≤ (E : ℚ) / q + η * n := by
  obtain ⟨M, hM⟩ := exists_nat_ge (2 / η)
  let h := 2 * (q - 1) + M
  have hh : 0 < h := by dsimp [h]; omega
  obtain ⟨N, hN, hcore⟩ := exists_good_core h (η / 2) hh (by positivity)
  refine ⟨max N (2 * M), by omega, ?_⟩
  intro n hn E hrange hdvd A hA havoid
  by_contra! hdense
  have hEn : E ≤ n := calc
    E = 1 * E := by simp
    _ ≤ (q - 1) * E := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n := hrange
  obtain ⟨G, hGA, hcount, hdistinct⟩ := hcore n (by omega) E hEn A hA
  have hGdense : (E : ℚ) / q + (η / 2) * n < G.card := by linarith
  have hM' : (1 : ℚ) ≤ M * (η / 2) := by
    have := (div_le_iff₀ hη).mp hM
    linarith
  have hn' : (2 : ℚ) * M ≤ n := by exact_mod_cast (show 2 * M ≤ n by omega)
  have hηn : (2 : ℚ) ≤ (η / 2) * n := by nlinarith
  have hE0 : 0 ≤ (E : ℚ) / q := by positivity
  have hGcard : 2 ≤ G.card := by
    exact_mod_cast (show (2 : ℚ) ≤ G.card by linarith)
  have hGdensity : E < q * (G.card - 1) := by
    have hq' : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have hratio : (E : ℚ) / q < G.card - 1 := by linarith
    have hmul := (div_lt_iff₀ hq').mp hratio
    have hsub : ((G.card - 1 : ℕ) : ℚ) = (G.card : ℚ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ G.card by omega), Nat.cast_one]
    rw [← hsub, mul_comm] at hmul
    exact_mod_cast hmul
  have hreach : n ≤ (h - (q - 1)) * G.card := by
    have hMreach : (n : ℚ) ≤ M * G.card := calc
      (n : ℚ) = 1 * n := by simp
      _ ≤ (M * (η / 2)) * n := mul_le_mul_of_nonneg_right hM' (by positivity)
      _ ≤ M * G.card := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (show n ≤ M * G.card by exact_mod_cast hMreach).trans
      (Nat.mul_le_mul_right _ (by dsimp [h]; omega))
  obtain ⟨xs, hlen, hmem, hsum⟩ := exists_bounded_repeated_sum hq hdvd hrange (hGA.trans hA)
    hGcard hGdensity (by dsimp [h]; omega) hreach
  obtain ⟨S, hSA, _, hSsum⟩ := hdistinct xs hlen hmem
  exact havoid S (Finset.mem_powerset.mpr hSA) (hSsum.trans hsum)

/-- The supremum in the definition of the interval maximum is attained for positive targets. -/
theorem exists_intervalMaximumSize_avoider (E n : ℕ) (hn : 0 < n) :
    ∃ A ⊆ Finset.Icc 1 E, Avoids A n ∧ A.card = intervalMaximumSize E n := by
  classical
  let candidates := (Finset.Icc 1 E).powerset.filter (fun A => Avoids A n)
  have hempty : (∅ : Finset ℕ) ∈ candidates := by
    simpa [candidates, Avoids] using hn.ne
  obtain ⟨A, hA, hmax⟩ := candidates.exists_mem_eq_sup ⟨∅, hempty⟩ Finset.card
  obtain ⟨hsub, havoid⟩ := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hsub, havoid, hmax.symm⟩

/-- At `k = 1`, pair `x` with `n - x` below `n`, with a single possible
midpoint. This gives the upper bound without any sumset input. -/
theorem reciprocal_k_one_upper {n : ℕ} (hn : 0 < n) :
    (maximumSize (1 / (1 : ℚ)) n : ℚ) / n ≤ reciprocalCoefficient 1 n := by
  have hcard : intervalMaximumSize n n ≤ n / 2 := by
    apply intervalMaximumSize_le
    intro A hA havoid
    have hnA : n ∉ A := by
      intro h
      simpa using havoid {n} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h))
    let slot (x : ℕ) := min x (n - x)
    have hmaps : Set.MapsTo slot A (Finset.Icc 1 (n / 2)) := by
      intro x hx
      have hxb := Finset.mem_Icc.mp (hA hx)
      have hxn : x ≠ n := fun h => hnA (h ▸ hx)
      change slot x ∈ Finset.Icc 1 (n / 2)
      rw [Finset.mem_Icc]
      dsimp [slot]
      omega
    have hinj : (A : Set ℕ).InjOn slot := by
      intro x hx y hy heq
      by_contra hxy
      have hxb := (Finset.mem_Icc.mp (hA hx)).2
      have hyb := (Finset.mem_Icc.mp (hA hy)).2
      have hsub : {x, y} ⊆ A := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      have hpair : x + y ≠ n := by
        simpa [hxy] using havoid {x, y} (Finset.mem_powerset.mpr hsub)
      dsimp [slot] at heq
      omega
    simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn slot hmaps hinj
  have hmax : maximumSize (1 / (1 : ℚ)) n = intervalMaximumSize n n := by
    simpa using maximumSize_eq_intervalMaximumSize 1 n
  rw [hmax, reciprocalCoefficient, min_eq_right (two_le_leastNondivisor n)]
  norm_num only [Nat.cast_one, Nat.reduceAdd, Nat.cast_ofNat, one_mul]
  apply (div_le_iff₀ (by exact_mod_cast hn)).mpr
  have hfloor : ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
    rw [← Nat.floor_div_eq_div (K := ℚ) n 2]
    exact Nat.floor_le (by positivity)
  have hcast : (intervalMaximumSize n n : ℚ) ≤ ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hcard
  linarith

/-- The effective divisor equals the first missing divisor when it is at most
`k`, and is `k + 1` when every positive integer up to `k` divides `n`. -/
theorem reciprocal_cutoff_arithmetic {k : ℕ} (hk : 0 < k) (n : ℕ) :
    let q := min (leastNondivisor n) (k + 1)
    2 ≤ q ∧ q ≤ k + 1 ∧ (∀ d : ℕ, 0 < d → d < q → d ∣ n) ∧ (q - 1) * (n / k) ≤ n := by
  dsimp
  refine ⟨le_min (two_le_leastNondivisor n) (by omega), min_le_right _ _, ?_, ?_⟩
  · intro d hd hlt
    exact dvd_of_lt_leastNondivisor hd (hlt.trans_le (min_le_left _ _))
  · have hq : min (leastNondivisor n) (k + 1) ≤ k + 1 := min_le_right _ _
    calc
      _ ≤ k * (n / k) := Nat.mul_le_mul_right _ (by omega)
      _ = (n / k) * k := Nat.mul_comm _ _
      _ ≤ n := Nat.div_mul_le_self _ _

/-- The inclusive normalized maximum is eventually at most the reciprocal
coefficient plus any positive tolerance, with one cutoff for all `n`. -/
theorem reciprocal_leading_term_upper (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      (maximumSize (1 / (k : ℚ)) n : ℚ) / n ≤ reciprocalCoefficient k n + ε := by
  by_cases h₁ : k = 1
  · subst k
    exact ⟨1, Nat.one_pos, fun n hn => (reciprocal_k_one_upper hn).trans (le_add_of_nonneg_right hε.le)⟩
  classical
  choose N hN hbound using fun q : ℕ => linear_inverse_bound (max 2 q) ε (le_max_left _ _) hε
  let cutoff := max 1 ((Finset.range (k + 2)).sup N)
  refine ⟨cutoff, lt_of_lt_of_le Nat.one_pos (le_max_left _ _), ?_⟩
  intro n hn
  let q := min (leastNondivisor n) (k + 1)
  obtain ⟨hq, hqk, hdvd, hE⟩ := reciprocal_cutoff_arithmetic hk n
  have hqN : N q ≤ cutoff :=
    (Finset.le_sup (f := N) (Finset.mem_range.mpr (show q < k + 2 by omega))).trans (le_max_right _ _)
  have hnpos : 0 < n := (lt_of_lt_of_le Nat.one_pos (le_max_left _ _ : 1 ≤ cutoff)).trans_le hn
  obtain ⟨A, hA, havoid, hcard⟩ := exists_intervalMaximumSize_avoider (n / k) n hnpos
  have hmax := hbound q n (hqN.trans hn)
  rw [max_eq_right hq] at hmax
  have hsize := hmax (n / k) hE hdvd A hA havoid
  rw [hcard] at hsize
  have hfloor : ((n / k : ℕ) : ℚ) ≤ (n : ℚ) / k := by
    rw [← Nat.floor_div_eq_div (K := ℚ) n k]
    exact Nat.floor_le (by positivity)
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hq' : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmain : ((n : ℚ) / k) / q = reciprocalCoefficient k n * n := by
    change ((n : ℚ) / k) / q = (1 / ((k : ℚ) * q)) * n
    rw [div_div, div_mul_eq_mul_div, one_mul]
  rw [maximumSize_eq_intervalMaximumSize]
  apply (div_le_iff₀ (by exact_mod_cast hnpos)).mpr
  calc
    _ ≤ ((n / k : ℕ) : ℚ) / q + ε * n := hsize
    _ ≤ ((n : ℚ) / k) / q + ε * n :=
      add_le_add (div_le_div_of_nonneg_right hfloor hq'.le) le_rfl
    _ = _ := by rw [hmain, add_mul]

end Erdos361.Reciprocal
