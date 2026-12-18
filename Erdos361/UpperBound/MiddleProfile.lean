module

public import Erdos361.UpperBound.MiddleScores
public import Erdos361.UpperBound.MiddleThreshold
public import Erdos361.UpperBound.LowerBound
import Mathlib.Tactic.Linarith

/-! # The middle profile from thirteen explicit constructions -/

@[expose] public section

namespace Erdos361

def middleAvailable (n : ℕ) : Finset MiddleScore :=
  MiddleScore.all.toFinset.filter (fun d => d.Available n)

theorem middleAvailable_nonempty (n : ℕ) : (middleAvailable n).Nonempty := by
  refine ⟨.seed 2, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, ?_⟩⟩
  · decide
  · exact Nat.zero_lt_succ _

/-- Maximum of the available middle scores, with six seed and six prime indices. -/
noncomputable def middleCoefficient (n : ℕ) (s : ℝ) : ℝ :=
  (middleAvailable n).sup' (middleAvailable_nonempty n) (fun d => d.value s)

theorem value_le_middleCoefficient {n : ℕ} {d : MiddleScore} (hd : d ∈ MiddleScore.all)
    (hav : d.Available n) (s : ℝ) : d.value s ≤ middleCoefficient n s :=
  Finset.le_sup' (s := middleAvailable n) (fun d : MiddleScore => d.value s) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hav⟩)

theorem middleCoefficient_le_of_scores {n : ℕ} {s v : ℝ}
    (h : ∀ d ∈ MiddleScore.all, d.Available n → d.value s ≤ v) : middleCoefficient n s ≤ v := by
  apply Finset.sup'_le
  intro d hd
  obtain ⟨hmem, hav⟩ := Finset.mem_filter.mp hd
  exact h _ (List.mem_toFinset.mp hmem) hav

/-- Divisibility can only remove options from the maximum. -/
theorem middleCoefficient_antitone_dvd {n m : ℕ} (hdvd : n ∣ m) (s : ℝ) :
    middleCoefficient m s ≤ middleCoefficient n s := by
  apply middleCoefficient_le_of_scores
  intro d hd hav
  apply value_le_middleCoefficient hd _ s
  cases d with
  | seed k => exact hav
  | ramp p => exact ⟨hav.1, fun h => hav.2 (h.trans hdvd)⟩
  | four => exact fun h => hav (h.trans hdvd)

/-- Divisibility by the prime indices and by four is preserved by reduction modulo the period. -/
theorem middleCoefficient_gcd (s : ℝ) (n : ℕ) :
    middleCoefficient (n.gcd 60060) s = middleCoefficient n s := by
  apply le_antisymm _ (middleCoefficient_antitone_dvd (Nat.gcd_dvd_left ..) s)
  apply middleCoefficient_le_of_scores
  intro d hd hav
  apply value_le_middleCoefficient hd _ s
  have hperiod : ∀ d ∈ MiddleScore.all, (match d with
    | .seed _ => 1 | .ramp p => p | .four => 4) ∣ 60060 := by decide
  cases d with
  | seed k => exact hav
  | ramp p => exact ⟨hav.1, fun h => hav.2 (Nat.dvd_gcd h (hperiod _ hd))⟩
  | four => exact fun h => hav (Nat.dvd_gcd h (hperiod _ hd))

theorem middleCoefficient_le_lowCutoffCandidate {s : ℝ} (hs : 0 < s) (hu : s ≤ 1/2) (n : ℕ) :
    middleCoefficient n s ≤ lowCutoffCandidate s n := by
  apply middleCoefficient_le_of_scores
  exact fun d _ hav => d.value_le_candidate hav hs hu

/-- The exact thirteen-score asymptotic, on the closed middle interval. -/
def MiddleLeadingTerm : Prop :=
  ∀ s : ℝ, 1/5 ≤ s → s ≤ 1/2 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    |(maximumSizeReal s n : ℝ) / n - middleCoefficient n s| ≤ ε

/-- Upper estimates on the middle table imply its two-sided asymptotic via its lower constructions. -/
theorem middleLeadingTerm_of_upper
    (h : ∀ s : ℝ, 1/5 ≤ s → s ≤ 1/2 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (maximumSizeReal s n : ℝ) / n ≤ middleCoefficient n s + ε) : MiddleLeadingTerm := by
  intro s hl hu ε he
  have hs : 0 < s := by linarith
  obtain ⟨M, hM⟩ := h s hl hu ε he
  obtain ⟨N, hN⟩ := lowCutoffCandidate_asymptotic_lower hs.le he
  refine ⟨max M N, fun n hn => ?_⟩
  have hu' := hM n ((le_max_left ..).trans hn)
  have hl' := hN n ((le_max_right ..).trans hn)
  have hm := middleCoefficient_le_lowCutoffCandidate hs hu n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The table asymptotic also proves the middle part of the full candidate formula. -/
theorem middleLeadingTerm_lowCutoffCandidate (h : MiddleLeadingTerm) {s : ℝ}
    (hl : 1/5 ≤ s) (hu : s ≤ 1/2) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |(maximumSizeReal s n : ℝ) / n - lowCutoffCandidate s n| ≤ ε := by
  have hs : 0 < s := by linarith
  obtain ⟨M, hM⟩ := h s hl hu ε he
  obtain ⟨N, hN⟩ := lowCutoffCandidate_asymptotic_lower hs.le he
  refine ⟨max M N, fun n hn => ?_⟩
  have hu' := (abs_le.mp (hM n ((le_max_left ..).trans hn))).2
  have hl' := hN n ((le_max_right ..).trans hn)
  have hm := middleCoefficient_le_lowCutoffCandidate hs hu n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361
