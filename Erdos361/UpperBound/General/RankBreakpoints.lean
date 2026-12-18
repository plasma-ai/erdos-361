module

public import Erdos361.UpperBound.General.RankAggregation
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Class-specific rank breakpoints -/

@[expose] public section

namespace Erdos361

/-- The least normalized rank that passes the repeat test of arity `k` at order `d`. -/
def halfSupportRankThreshold (e d k : ℕ) : ℚ :=
  (((halfSupportRank e d + k - 1) / k : ℕ) : ℚ) / d

/-- The finite proper-divisor computation for a breakpoint, relative to a divisor `D` known
to divide the targets. The ambient quotient order is handled by the large-order inequality. -/
def ProperRankBreakpointsOK (D M k : ℕ) (θ : ℚ) : Prop :=
  ∀ d ∈ Finset.Icc 2 M, Odd d → ¬ d ∣ D → (((((d - 1) / 2 + k - 1) / k : ℕ) : ℚ) / d) ≤ θ

/-- The finitely many breakpoint candidates in this target class, including the analytic tail. -/
def rankBreakpointCandidates (D E₀ M k : ℕ) : Finset ℚ :=
  insert (1 / (2 * (k : ℚ)) + 1 / (E₀ : ℚ))
    (((Finset.Icc 2 M).filter (fun d => Odd d ∧ ¬ d ∣ D)).image fun d =>
      (((d - 1) / 2 + k - 1) / k : ℕ) / (d : ℚ))

/-- A valid breakpoint for repeat arity `k` in the class of multiples of `D`. -/
noncomputable def classRankBreakpoint (D E₀ M k : ℕ) : ℚ :=
  (rankBreakpointCandidates D E₀ M k).max' ⟨_, Finset.mem_insert_self _ _⟩

/-- A common upper bound for the proper quotient thresholds and the analytic tail
bounds the class breakpoint. -/
theorem classRankBreakpoint_le {D E₀ M k : ℕ} {θ : ℚ}
    (hfinite : ProperRankBreakpointsOK D M k θ) (htail : 1 / (2 * (k : ℚ)) + 1 / (E₀ : ℚ) ≤ θ) :
    classRankBreakpoint D E₀ M k ≤ θ := by
  unfold classRankBreakpoint rankBreakpointCandidates
  apply Finset.max'_le
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact htail
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hd, ho, hnd⟩ := Finset.mem_filter.mp hd
    exact hfinite d hd ho hnd

/-- The class breakpoint validates every candidate order and the analytic tail bound. -/
theorem classRankBreakpoint_spec (D E₀ M k : ℕ) :
    ProperRankBreakpointsOK D M k (classRankBreakpoint D E₀ M k) ∧
      1 / (2 * (k : ℚ)) + 1 / (E₀ : ℚ) ≤ classRankBreakpoint D E₀ M k := by
  constructor
  · intro d hd hodd hD
    have hmem : d ∈ (Finset.Icc 2 M).filter (fun d => Odd d ∧ ¬ d ∣ D) :=
      Finset.mem_filter.mpr ⟨hd, hodd, hD⟩
    have hmem' : (((((d - 1) / 2 + k - 1) / k : ℕ) : ℚ) / d) ∈ rankBreakpointCandidates D E₀ M k := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem (fun d : ℕ =>
        (((((d - 1) / 2 + k - 1) / k : ℕ) : ℚ) / d)) hmem
    unfold classRankBreakpoint
    exact Finset.le_max' _ _ hmem'
  · unfold classRankBreakpoint
    exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Both the proper-order and full-order threshold are within `1 / d` of `1 / (2k)`. -/
theorem halfSupportRankThreshold_le {e d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    halfSupportRankThreshold e d k ≤ 1 / (2 * (k : ℚ)) + 1 / (d : ℚ) := by
  let H := halfSupportRank e d
  let q := (H + k - 1) / k
  have hH : 2 * H ≤ d + 1 := by
    dsimp [H, halfSupportRank]
    split_ifs with h <;> omega
  have hq : q * k ≤ H + k - 1 := Nat.div_mul_le_self _ _
  have hNat : q * (2 * k) ≤ d + 2 * k := by
    calc
      _ = 2 * (q * k) := by ac_rfl
      _ ≤ _ := by omega
  have hQ : (q : ℚ) * (2 * (k : ℚ)) ≤ d + 2 * (k : ℚ) := by exact_mod_cast hNat
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  change (q : ℚ) / d ≤ _
  apply (div_le_iff₀ hd').mpr
  calc
    (q : ℚ) ≤ ((d : ℚ) + 2 * k) / (2 * k) := (le_div_iff₀ (by positivity)).mpr hQ
    _ = (1 / (2 * (k : ℚ)) + 1 / (d : ℚ)) * d := by field_simp

/-- **Repeat breakpoints.** Verify the finitely many relevant proper divisors through `M` and
use the analytic tail for all other orders. Any rank at or above the breakpoint then passes the
repeat test in the actual divisibility class. -/
theorem halfSupportRank_le_repeat_of_classBreakpoint {D E₀ M n e d j k : ℕ} {θ : ℚ}
    (hD : D ∣ n) (hE₀ : 0 < E₀) (hM : E₀ ≤ M) (he : E₀ ≤ e) (heOdd : Odd e)
    (hd : 1 < d) (hde : d ∣ e) (hdn : ¬ d ∣ n) (hk : 0 < k)
    (hsmall : ProperRankBreakpointsOK D M k θ)
    (hlarge : 1 / (2 * (k : ℚ)) + 1 / (E₀ : ℚ) ≤ θ) (hj : θ ≤ (j : ℚ) / e) :
    halfSupportRank e d ≤ k * (j * d / e) := by
  have hthreshold : halfSupportRankThreshold e d k ≤ θ := by
    by_cases h : d ≠ e ∧ d ≤ M
    · simpa only [halfSupportRankThreshold, halfSupportRank, ite_eq_right h.1] using
        hsmall d (Finset.mem_Icc.mpr ⟨hd, h.2⟩) (Odd.of_dvd_nat heOdd hde) (fun hD' => hdn (hD'.trans hD))
    · have hd₀ : E₀ ≤ d := by
        by_cases hde' : d = e
        · simpa [hde'] using he
        · have hMd : M < d := lt_of_not_ge fun h' => h ⟨hde', h'⟩
          exact hM.trans hMd.le
      have hmon : 1 / (d : ℚ) ≤ 1 / (E₀ : ℚ) :=
        div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hE₀) (by exact_mod_cast hd₀)
      exact (halfSupportRankThreshold_le hd.le hk).trans ((add_le_add le_rfl hmon).trans hlarge)
  have he' : (0 : ℚ) < e := by exact_mod_cast hE₀.trans_le he
  have hd' : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcross := (div_le_div_iff₀ hd' he').mp (hthreshold.trans hj)
  apply halfSupportRank_le_repeat_of_threshold (hE₀.trans_le he) hk
  rw [Nat.mul_comm e]
  exact_mod_cast hcross

/-- The candidate lower costs in the rank step envelope are the least-scale floor and the
repeat costs whose class breakpoints have been reached. -/
noncomputable def rankStepCandidates (D E₀ M K : ℕ) (a₀ ell t : ℝ) : Finset ℝ := by
  classical
  exact insert a₀ (((Finset.Icc 2 K).filter fun k => (classRankBreakpoint D E₀ M k : ℝ) ≤ t).image
    (fun k : ℕ => ell / (k : ℝ)))

/-- The piecewise constant lower bound on the least scale at normalized rank `t`. -/
noncomputable def classRankStep (D E₀ M K : ℕ) (a₀ ell t : ℝ) : ℝ := by
  classical
  exact (rankStepCandidates D E₀ M K a₀ ell t).max' ⟨_, Finset.mem_insert_self _ _⟩

/-- The certified rank step increases with the normalized rank. -/
theorem classRankStep_monotone (D E₀ M K : ℕ) (a₀ ell : ℝ) :
    Monotone (classRankStep D E₀ M K a₀ ell) := by
  classical
  intro t t' htt'
  unfold classRankStep
  apply Finset.max'_le
  intro x hx
  apply Finset.le_max' (rankStepCandidates D E₀ M K a₀ ell t')
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_insert_self _ _
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk₀, hk₁.trans htt'⟩))

/-- The class-dependent step envelope bounds a rank scale from below when each passing
repeat word costs at least `ell`. -/
theorem classRankStep_le_of_repeatCosts {D E₀ M K n e j : ℕ} {a₀ ell lam : ℝ}
    (hD : D ∣ n) (hE₀ : 0 < E₀) (hM : E₀ ≤ M) (he : E₀ ≤ e) (heOdd : Odd e)
    (hbase : a₀ ≤ lam) (hcost : ∀ k ∈ Finset.Icc 2 K,
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ n → halfSupportRank e d ≤ k * (j * d / e)) →
      ell ≤ k * lam) :
    classRankStep D E₀ M K a₀ ell ((j : ℝ) / e) ≤ lam := by
  classical
  unfold classRankStep
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hbase
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_filter.mp hk
    have hkpos : 0 < k := by have := (Finset.mem_Icc.mp hk₀).1; omega
    have hj : classRankBreakpoint D E₀ M k ≤ (j : ℚ) / e := by
      apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_div, Rat.cast_natCast] using hk₁
    obtain ⟨hsmall, hlarge⟩ := classRankBreakpoint_spec D E₀ M k
    apply (div_le_iff₀ (by exact_mod_cast hkpos : (0 : ℝ) < k)).mpr
    simpa only [mul_comm] using hcost k hk₀ (fun d hd hde hdn =>
      halfSupportRank_le_repeat_of_classBreakpoint hD hE₀ hM he heOdd hd hde hdn hkpos hsmall hlarge hj)

end Erdos361
