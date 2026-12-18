module

public import Erdos361.UpperBound.EvenUpperReduction
public import Erdos361.Reciprocal.Upper
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Linarith

/-! # The linear range of the semigroup upper bound -/

@[expose] public section

namespace Erdos361

/-- In the linear range, every positive prefix of a submonoid missing the target has at most
one member more than the endpoint divided by q. -/
theorem semigroupPrefixCard_linear {q E n : ℕ} (hq : 2 ≤ q)
    (hdvd : ∀ d : ℕ, 0 < d → d < q → d ∣ n) (hE : (q - 1) * E ≤ n)
    (S : AddSubmonoid ℕ) (hmiss : n ∉ S) :
    q * (semigroupPrefixCard S E - 1) ≤ E := by
  classical
  let A := (Finset.Icc 1 E).filter (· ∈ S)
  change q * (A.card - 1) ≤ E
  by_contra! hdense
  have hcard : 2 ≤ A.card := by
    by_contra! hsmall
    have hz : A.card - 1 = 0 := by omega
    simp [hz] at hdense
  let h := 2 * (q - 1) + n
  have hlen : 2 * (q - 1) ≤ h := by dsimp [h]; omega
  have hlarge : n ≤ (h - (q - 1)) * A.card := by
    exact (show n ≤ h - (q - 1) by dsimp [h]; omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨xs, _, hmem, hsum⟩ := Reciprocal.exists_bounded_repeated_sum hq hdvd hE
    (Finset.filter_subset (s := Finset.Icc 1 E) (p := (· ∈ S))) hcard hdense hlen hlarge
  exact hmiss (hsum ▸ S.list_sum_mem (fun x hx => (Finset.mem_filter.mp (hmem x hx)).2))

/-- The prime-three construction contributes one third of the cutoff whenever three misses n. -/
theorem third_le_lowCutoffCandidate {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 2) {n : ℕ}
    (hthree : ¬ 3 ∣ n) : s / 3 ≤ lowCutoffCandidate s n := by
  have hr : primeRampScore 3 s = s / 3 := by
    simp [primeRampScore, Finset.sum_range_succ, max_eq_right hs.le,
      max_eq_left (show s - 1 ≤ 0 by linarith)]
    norm_num at *
    linarith
  have hscore : s / 3 ≤ constructionScore s n 3 := by
    classical
    simp only [constructionScore, ite_eq_right (by decide : (3 : ℕ) ≠ 0), ite_eq_right hthree,
      ite_eq_left (by decide : Nat.Prime 3), hr, le_max_right]
  exact hscore.trans (constructionScore_le_lowCutoffCandidate hs hu n 3)

/-- The upper bound for rational cutoffs through one half on multiples of six. -/
def SixDividesRationalCutoffUpper : Prop :=
  ∀ q : ℚ, 0 < q → q ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n →
    ∀ S : AddSubmonoid ℕ, n ∉ S →
      (semigroupPrefixCard S ⌊(q : ℝ) * n⌋₊ : ℝ) ≤ n * (lowCutoffCandidate q n + ε)

/-- The linear bound handles targets outside the multiples of six. -/
theorem generalLeadingTerm_iff_sixDividesRationalCutoffUpper :
    GeneralLeadingTerm ↔ SixDividesRationalCutoffUpper := by
  rw [generalLeadingTerm_iff_evenRationalCutoffSemigroupUpper]
  constructor
  · intro h q hq hu ε he
    obtain ⟨N, hN⟩ := h q hq hu ε he
    exact ⟨N, fun n hn h6 => hN n hn ((by decide : 2 ∣ 6).trans h6)⟩
  · intro h q hq hu ε he
    obtain ⟨N, hN⟩ := h q hq hu ε he
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N B, fun n hn heven S hmiss => ?_⟩
    by_cases hthree : 3 ∣ n
    · exact hN n ((le_max_left ..).trans hn) (by omega) S hmiss
    let s : ℝ := q
    have hs : 0 < s := by dsimp [s]; exact_mod_cast hq
    have hhalf : s ≤ 1 / 2 := by
      simpa only [s, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
    let E := ⌊s * n⌋₊
    have hnR := Nat.cast_nonneg (α := ℝ) n
    have hfloor : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs.le hnR)
    have hcap := mul_le_mul_of_nonneg_right hhalf hnR
    have hE : (3 - 1) * E ≤ n := by exact_mod_cast (show 2 * (E : ℝ) ≤ n by linarith)
    have hdiv (d : ℕ) (hd : 0 < d) (hlt : d < 3) : d ∣ n := by
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · exact one_dvd _
      · exact heven
    have hlin := semigroupPrefixCard_linear (by decide : 2 ≤ 3) hdiv hE S hmiss
    have hcard : 3 * (semigroupPrefixCard S E : ℝ) ≤ E + 3 := by
      exact_mod_cast (show 3 * semigroupPrefixCard S E ≤ E + 3 by omega)
    have hscore := mul_le_mul_of_nonneg_left (third_le_lowCutoffCandidate hs hhalf hthree) hnR
    have hBn : (B : ℝ) ≤ n := by exact_mod_cast (le_max_right N B).trans hn
    have hcost := (div_lt_iff₀ he).mp (hB.trans_le hBn)
    change (semigroupPrefixCard S E : ℝ) ≤ n * (lowCutoffCandidate s n + ε)
    nlinarith

end Erdos361
