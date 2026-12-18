module

public import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.SeedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The character and prime-power bounds on a reciprocal band -/

@[expose] public section

namespace Erdos361

/-- The contribution at order `d` to the finite character envelope on the band of index `k`. -/
noncomputable def bandCharacterScore (k : ℕ) (s : ℝ) (n d : ℕ) : ℝ := by
  classical
  exact if d ∣ n then 0 else if d.Prime ∧ d < 2 * k then primeRampScore d s
    else if d ≤ k + 2 ∧ ∃ p v : ℕ, p.Prime ∧ 2 ≤ v ∧ d = p ^ v then s / d else 0

/-- The maximum of the band base, the missing-prime ramps below `2k`, and the weights `s / d`
of the missing proper prime powers `d ≤ k + 2`. -/
noncomputable def bandCharacterBound (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  max (bandBase k s) ((Finset.range (max (2 * k) (k + 3))).sup'
    ⟨0, Finset.mem_range.mpr (by omega)⟩ (bandCharacterScore k s n))

/-- A missing prime contributes its entire ramp to the candidate. -/
theorem primeRampScore_le_lowCutoffCandidate {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    primeRampScore p s ≤ lowCutoffCandidate s n := by
  classical
  refine le_trans ?_ (constructionScore_le_lowCutoffCandidate hs hs' n p)
  simp [constructionScore, hp.ne_zero, hpn, hp]

/-- The finite character envelope of the band is at most the full candidate. -/
theorem bandCharacterBound_le_lowCutoffCandidate {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (n : ℕ) :
    bandCharacterBound k s n ≤ lowCutoffCandidate s n := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : s ≤ 1 / 2 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hB := bandBase_le_lowCutoffCandidate (by omega) hs hs' hs2 n
  have h0 : 0 ≤ lowCutoffCandidate s n := le_trans (by positivity :
    0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ((le_max_left _ _).trans hB)
  unfold bandCharacterBound
  refine max_le hB (Finset.sup'_le _ _ fun d _ => ?_)
  unfold bandCharacterScore
  split_ifs with hdn hp hpow
  · exact h0
  · exact primeRampScore_le_lowCutoffCandidate hs0 hs2 hp.1 hdn
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h => hdn (h ▸ dvd_zero d)
    obtain ⟨p, v, hprime, _, rfl⟩ := hpow.2
    exact div_le_lowCutoffCandidate hs0 hs2 hn (pow_pos hprime.pos v) hdn
  · exact h0

/-- The physical weight at a prime power on the band. Small orders have only their multiples
term, and the other orders have the two-class weight with arity `p ^ v - p ^ (v - 1)`. -/
noncomputable def bandPrimePowerWeight (k : ℕ) (s : ℝ) (p v : ℕ) : ℝ :=
  if p ^ v ≤ k + 1 then s / (p ^ v : ℕ)
  else (s + max 0 (s - 1 / ((p ^ v - p ^ (v - 1) : ℕ) : ℝ))) / (p ^ v : ℕ)

/-- The physical weight of a missing prime power is at most the candidate. -/
theorem bandPrimePowerWeight_le_lowCutoffCandidate {k : ℕ} (hk : 5 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) {n p v : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hdn : ¬ p ^ v ∣ n) :
    bandPrimePowerWeight k s p v ≤ lowCutoffCandidate s n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hdn (h ▸ dvd_zero (p ^ v))
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hs2 : s ≤ 1 / 2 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  unfold bandPrimePowerWeight
  split_ifs with hd
  · exact div_le_lowCutoffCandidate hs0 hs2 hn (pow_pos hp.pos v) hdn
  · have heq : p ^ v = p * p ^ (v - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hv]
    have hlt : p ^ (v - 1) < p ^ v := by
      rw [heq]
      have hpos : 0 < p ^ (v - 1) := pow_pos hp.pos _
      nlinarith [hp.two_le]
    exact twoClassWeight_le_lowCutoffCandidate hk hs hs' hp hv (by omega) hdn hn (by omega) le_rfl

end Erdos361
