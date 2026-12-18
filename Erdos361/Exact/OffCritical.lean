module

public import Erdos361.Exact.DenseCompletion
public import Erdos361.Exact.Davis
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact reciprocal cutoffs at or above the least nondivisor

The good core keeps almost all of a large avoiding set. Its gcd cannot
lie below the least nondivisor, since then Lev's interval represents the
target with a bounded number of terms. At equality the core supplies
enough multiples to complete every short residue sum.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Normalization either represents n with at most h terms or exhibits a
subset of the q-multiples of the same size as the core. -/
private theorem core_multiples {G : Finset ℕ} {q N n h : ℕ}
    (hq : q = leastNondivisor n) (hG : G ⊆ Finset.Icc 1 N) (hcard : 2 ≤ G.card)
    (hdense : N < (q + 1) * (G.card - 1)) (hlen : 2 * q ≤ h)
    (hlower : q * N ≤ n) (hupper : n ≤ (h - q) * G.card)
    (havoid : ∀ xs : List ℕ, xs.length ≤ h → (∀ x ∈ xs, x ∈ G) → xs.sum ≠ n) :
    ∃ C ⊆ Finset.Icc 1 (N / q), C.card = G.card ∧ ∀ x ∈ C, q * x ∈ G := by
  obtain ⟨d, L, B, hd, hdcount, hLcount, hLE, hzero, htop, hbounded, hgcd, hBcard, hscale⟩ :=
    exists_gcd_normalization hG hcard
  have hdq : d ≤ q := by
    by_contra! hlt
    have hmul := (Nat.le_div_iff_mul_le hd).mp hdcount
    rw [Nat.mul_comm] at hmul
    exact (not_lt_of_ge ((Nat.mul_le_mul hlt (Nat.sub_le G.card 1)).trans hmul)) hdense
  rcases hdq.eq_or_lt with heq | hlt
  · subst d
    refine ⟨B.erase 0, ?_, by rw [Finset.card_erase_of_mem hzero]; omega, ?_⟩
    · intro x hx
      obtain ⟨hx0, hxB⟩ := Finset.mem_erase.mp hx
      have hxL := (Finset.mem_Icc.mp (hbounded hxB)).2
      rw [Nat.mul_comm] at hLE
      exact Finset.mem_Icc.mpr ⟨by omega, hxL.trans ((Nat.le_div_iff_mul_le hd).mpr hLE)⟩
    · intro x hx
      exact hscale x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
  have hdiv := dvd_of_lt_leastNondivisor hd (hlt.trans_eq hq)
  have hκ : L - 1 < (q + 1) * (B.card - 2) := by
    have hdL := Nat.le_mul_of_pos_left L hd
    rw [show B.card - 2 = G.card - 1 by omega]
    exact ((Nat.sub_le _ _).trans (hdL.trans hLE)).trans_lt hdense
  have hlo : q * L ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_assoc, Nat.mul_comm L]
    exact (Nat.mul_le_mul_left q hLE).trans hlower
  have hhi : n / d + q * L ≤ h * L := by
    have hreach : n / d ≤ (h - q) * L := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [Nat.mul_div_cancel' hdiv, Nat.mul_left_comm d]
      exact hupper.trans (Nat.mul_le_mul_left _ hLcount)
    have hsplit : (h - q) * L + q * L = h * L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : q ≤ h)]
    exact (Nat.add_le_add_right hreach _).trans hsplit.le
  obtain ⟨xs, hx, hmem, hsum⟩ := exists_list_of_repeated_sum
    (lev_middle_interval hzero htop hbounded hgcd (by omega) hκ hlen hlo hhi) hscale
  exact (havoid xs hx hmem (hsum.trans (Nat.mul_div_cancel' hdiv))).elim

/-- A core losing at most N / (200k²) entries misses at most a 1/(100k)
fraction of the available multiples when the original set has at least N/q entries. -/
private theorem core_loss {k q N : ℕ} {A G : Finset ℕ} (hk : 2 ≤ k)
    (hq : 0 < q) (hqk : q ≤ k) (hP : 1 ≤ N / q) (hdense : N / q ≤ A.card)
    (hcount : (A.card : ℚ) ≤ G.card + (1 / (200 * (k : ℚ) * k)) * N) :
    100 * k * (N / q - G.card) ≤ N / q := by
  have hk0 : 0 < k := by omega
  by_cases hle : N / q ≤ G.card
  · simp [Nat.sub_eq_zero_of_le hle]
  have hden : (0 : ℚ) < 200 * k * k := by positivity
  have hquot : ((N / q : ℕ) : ℚ) - G.card ≤ N / (200 * (k : ℚ) * k) := by
    have hd : ((N / q : ℕ) : ℚ) ≤ A.card := by exact_mod_cast hdense
    rw [div_mul_eq_mul_div, one_mul] at hcount
    linarith
  have hloss := (le_div_iff₀ hden).mp hquot
  rw [← Nat.cast_sub (by omega : G.card ≤ N / q)] at hloss
  have hloss' : (N / q - G.card) * (200 * k * k) ≤ N := by exact_mod_cast hloss
  have hN : N ≤ 2 * k * (N / q) := calc
    N ≤ q * (N / q + 1) := by
      rw [Nat.mul_succ]
      have := Nat.mod_lt N hq
      have := Nat.mod_add_div N q
      omega
    _ ≤ k * (2 * (N / q)) := Nat.mul_le_mul hqk (by omega)
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * k by positivity)
  rw [show 2 * k * (100 * k * (N / q - G.card)) = (N / q - G.card) * (200 * k * k) by ring]
  exact hloss'.trans hN

private theorem core_size_bounds {k q N m : ℕ} (hq : 2 ≤ q) (hqk : q ≤ k)
    (hsize : 100 * k * k ≤ N / q) (hloss : 100 * k * (N / q - m) ≤ N / q) :
    2 ≤ m ∧ N < (q + 1) * (m - 1) ∧ k * (N + 1) ≤ (8 * k * k - q) * m := by
  have hk : 1 ≤ k := by omega
  have hkk : k ≤ k * k := by simpa using Nat.mul_le_mul_right k hk
  have hbig : 100 * q ≤ N / q := by linarith
  have hsmall : 100 * q * (N / q - m) ≤ N / q :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqk)).trans hloss
  have hqL : N / q - m ≤ q * (N / q - m) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc] at hsmall
  have hP : N / q + 1 ≤ 2 * m := by omega
  have hm : 2 ≤ m := by omega
  have hN : N + 1 ≤ q * (N / q + 1) := by
    have hmod := Nat.mod_lt N (by omega : 0 < q)
    have heq := Nat.mod_add_div N q
    rw [Nat.mul_succ]
    omega
  refine ⟨hm, ?_, ?_⟩
  · have hx : q * (N / q - m + 2) ≤ m - 1 := by
      rw [Nat.mul_add]
      omega
    calc
      N < q * (N / q + 1) := hN
      _ ≤ q * ((m - 1) + (N / q - m + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (q + 1) * (m - 1) := by
        rw [Nat.mul_add, Nat.succ_mul]
        exact Nat.add_le_add_left hx _
  · calc
      k * (N + 1) ≤ k * (k * (2 * m)) :=
        Nat.mul_le_mul_left _ (hN.trans (Nat.mul_le_mul hqk hP))
      _ = 2 * k * k * m := by ring
      _ ≤ (8 * k * k - q) * m := Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le (by linarith))

/-- For fixed k and large n, the exact formula holds at every endpoint
from the strict cutoff n/k up to the inclusive cutoff n/q, with q the
least nondivisor of n and q ≤ k. -/
theorem off_critical (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, leastNondivisor n ≤ k →
      ∀ N : ℕ, leastNondivisor n * N ≤ n → n ≤ k * (N + 1) →
        intervalMaximumSize N n = N / leastNondivisor n + leastNondivisor n - 2 := by
  have hk0 : 0 < k := by omega
  obtain ⟨R, _, hcore⟩ := exists_good_core (8 * k * k) (1 / (200 * (k : ℚ) * k))
    (by positivity) (by positivity)
  let L := max R (100 * k * k * k)
  refine ⟨k * (L + 1), by positivity, ?_⟩
  intro n hn hqk N hlo hhi
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let q := leastNondivisor n
  have hq : 2 ≤ q := two_le_leastNondivisor n
  have hq0 : 0 < q := by omega
  have hL : L ≤ N := Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left (hn.trans hhi) hk0)
  have hsize : 100 * k * k ≤ N / q := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    exact (Nat.mul_le_mul_left _ hqk).trans ((le_max_right _ _).trans hL)
  have hkk : k ≤ k * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
  have hqN : q * q ≤ N :=
    (Nat.mul_le_mul hqk hqk).trans ((show k * k ≤ N / q by linarith).trans (Nat.div_le_self N q))
  refine le_antisymm (intervalMaximumSize_le ?_)
    (signed_residue_lower hq (leastNondivisor_not_dvd hn0) hqN)
  intro A hA havoid
  by_cases hdense : N / q ≤ A.card
  · obtain ⟨G, hGA, hcount, htransfer⟩ := hcore N ((le_max_left _ _).trans hL) N le_rfl A hA
    have hP : 1 ≤ N / q := by linarith
    have hloss := core_loss hk hq0 hqk hP hdense hcount
    obtain ⟨hcard, hgrowth, hreach⟩ := core_size_bounds hq hqk hsize hloss
    have hlen : 2 * q ≤ 8 * k * k := by change q ≤ k at hqk; linarith
    have hrep (xs : List ℕ) (hx : xs.length ≤ 8 * k * k) (hmem : ∀ x ∈ xs, x ∈ G) :
        xs.sum ≠ n := by
      obtain ⟨S, hS, _, hsum⟩ := htransfer xs hx hmem
      exact fun heq => havoid S (Finset.mem_powerset.mpr hS) (hsum.trans heq)
    obtain ⟨C, hC, hCc, hmul⟩ := core_multiples (show q = leastNondivisor n from rfl)
      (hGA.trans hA) hcard hgrowth hlen hlo (hhi.trans hreach) hrep
    exact reciprocal_upper_of_dense rfl hqk hlo hhi hA havoid hC
      (fun x hx => hGA (hmul x hx)) hsize (by rw [hCc]; exact hloss)
  · change A.card ≤ N / q + q - 2
    omega

/-- Davis's off-critical formula at the book's strict endpoint and the
catalog's inclusive endpoint, with a single threshold for each k. -/
theorem davis_off_critical (k : ℕ) (hk : 2 ≤ k) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, leastNondivisor n ≤ k →
      strictMaximumSize k n = davisValue k n ((n - 1) / k) ∧
      maximumSize (1 / (k : ℚ)) n = davisValue k n (n / k) := by
  obtain ⟨n₀, hn₀, h⟩ := off_critical k hk
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn hqk
  have endpoint (m : ℕ) (hm : m ≤ n) (hm' : n ≤ m + 1) :
      intervalMaximumSize (m / k) n = davisValue k n (m / k) := by
    rw [davisValue, ite_eq_right (by omega : k ≠ 1), ite_eq_left hqk]
    apply h n hn hqk
    · exact (Nat.mul_le_mul_right _ hqk).trans ((Nat.mul_div_le m k).trans hm)
    · have hmod := Nat.mod_lt m (show 0 < k by omega)
      have heq := Nat.mod_add_div m k
      rw [Nat.mul_succ]
      omega
  rw [strictMaximumSize_eq_intervalMaximumSize, maximumSize_eq_intervalMaximumSize]
  exact ⟨endpoint (n - 1) (by omega) (by omega), endpoint n le_rfl (by omega)⟩

end Erdos361.Reciprocal
