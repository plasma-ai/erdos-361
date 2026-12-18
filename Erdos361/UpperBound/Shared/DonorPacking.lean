module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Donor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Packing of donor types

The donor ends at `t_n - 2x_n`, whose scale is `q`. Its mass is `P q`, so Lev's lower
bound on its span bounds the product of its difference step and its Lev parameter. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Shared

/-- The donor cutoff has scale `(1 + 2a)/3` when `x_n/n` tends to `a`. -/
theorem donorCutoff_tendsto {l : Filter ℕ} {x : ℕ → ℕ} {a : ℝ} (hl : l ≤ atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) :
    Tendsto (fun n => (donorCutoff n (x n) : ℝ) / n) l (𝓝 ((1 + 2 * a) / 3)) := by
  have herr : Tendsto (fun n => ((donorCutoff n (x n) : ℝ) - (n + 2 * (x n : ℝ)) / 3) / n)
      l (𝓝 0) := by
    refine tendsto_div_of_abs_sub_le (K := 1) hl (Eventually.of_forall fun n => ?_)
    have hlo : 3 * donorCutoff n (x n) ≤ n + 2 * x n := by
      unfold donorCutoff
      omega
    have hhi : n + 2 * x n ≤ 3 * donorCutoff n (x n) + 3 := by
      unfold donorCutoff
      omega
    have hlo' : (3 : ℝ) * donorCutoff n (x n) ≤ n + 2 * (x n : ℝ) := by exact_mod_cast hlo
    have hhi' : (n : ℝ) + 2 * (x n : ℝ) ≤ 3 * donorCutoff n (x n) + 3 := by exact_mod_cast hhi
    simp only [zero_mul, sub_zero, abs_le]
    constructor <;> linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    simp [hn']
  rw [← zero_add ((1 + 2 * a) / 3)]
  exact (herr.add ((hn.add (hx.const_mul 2)).div_const 3)).congr fun n => by ring

/-- The upper endpoint of the donor window has scale `q = (1 - 4a)/3`. -/
theorem donorUpperCutoff_tendsto {l : Filter ℕ} {x : ℕ → ℕ} {a : ℝ} (hl : l ≤ atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (ha : a < 1 / 4) :
    Tendsto (fun n => ((donorCutoff n (x n) - 2 * x n : ℕ) : ℝ) / n) l
      (𝓝 ((1 - 4 * a) / 3)) := by
  have ht := donorCutoff_tendsto hl hx
  have hx₂ : Tendsto (fun n => ((2 * x n : ℕ) : ℝ) / n) l (𝓝 (2 * a)) :=
    (hx.const_mul 2).congr fun n => by
      push_cast
      ring
  rw [show (1 - 4 * a) / 3 = (1 + 2 * a) / 3 - 2 * a by ring]
  refine (ht.sub hx₂).congr' ?_
  filter_upwards [hx₂.eventually_lt ht (by linarith), hl (eventually_gt_atTop 0)] with n hlt hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : 2 * x n ≤ donorCutoff n (x n) :=
    Nat.cast_le.mp ((div_lt_div_iff_of_pos_right hn').mp hlt).le
  rw [Nat.cast_sub hle, sub_div]

/-- The donor mass tends to `P q`, since it counts the positive members through its upper cutoff. -/
theorem donorCard_tendsto {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile l S P a) (ha₀ : 0 < a) (ha : a < 1 / 4) :
    Tendsto (fun n => ((donor (S n) n).card : ℝ) / n) l (𝓝 (P ((1 - 4 * a) / 3))) := by
  classical
  have hcount := profileAlongCutoffs l S P hP.toIsProfile
    (fun n => donorCutoff n (leastPositive (S n)) - 2 * leastPositive (S n)) _
    (donorUpperCutoff_tendsto hP.le_atTop hP.scale ha)
  refine hcount.congr' ?_
  filter_upwards [hP.scale.eventually (lt_mem_nhds ha₀)] with n hn
  have hx : 0 < leastPositive (S n) := by
    have h := (div_pos_iff.mp hn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2
    exact_mod_cast h.1
  have heq : donor (S n) n =
      (Finset.Icc 1 (donorCutoff n (leastPositive (S n)) - 2 * leastPositive (S n))).filter
        (· ∈ S n) := by
    ext z
    simp only [donor, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hz, htop⟩, hzS⟩
      exact ⟨⟨hx.trans_le hz, htop⟩, hzS⟩
    · rintro ⟨⟨hz, htop⟩, hzS⟩
      exact ⟨⟨Nat.sInf_le (show z ∈ {x | 0 < x ∧ x ∈ S n} from ⟨hz, hzS⟩), htop⟩, hzS⟩
  rw [heq]
  rfl

/-- The greatest donor element lies at or below the upper cutoff. -/
theorem donorSup_le_cutoff (S : AddSubmonoid ℕ) (n : ℕ) :
    (donor S n).sup id ≤ donorCutoff n (leastPositive S) - 2 * leastPositive S := by
  classical
  refine Finset.sup_le fun z hz => ?_
  unfold donor at hz
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2

/-- A positive limiting donor mass gives the least and greatest donor elements eventually. -/
theorem donor_extrema {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {p : ℝ}
    (hcard : Tendsto (fun n => ((donor (S n) n).card : ℝ) / n) l (𝓝 p)) (hp : 0 < p) :
    ∀ᶠ n in l, leastPositive (S n) ∈ donor (S n) n ∧
      (donor (S n) n).sup id ∈ donor (S n) n ∧
      donor (S n) n ⊆ Finset.Icc (leastPositive (S n)) ((donor (S n) n).sup id) := by
  classical
  filter_upwards [hcard.eventually (lt_mem_nhds hp)] with n hn
  have hne : (donor (S n) n).Nonempty := Finset.card_pos.mp (by
    have h := (div_pos_iff.mp hn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2
    exact_mod_cast h.1)
  have hx : leastPositive (S n) ∈ S n := by
    rcases Set.eq_empty_or_nonempty {x | 0 < x ∧ x ∈ S n} with h | h
    · simp [leastPositive, h]
    · exact (Nat.sInf_mem h).2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hne
    unfold donor at hz ⊢
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hI.1.trans hI.2⟩, hx⟩
  · simpa only [Set.image_id, Finset.mem_coe] using Finset.sup_mem_of_nonempty (f := id) hne
  · intro z hz
    have hzlo : leastPositive (S n) ≤ z := by
      unfold donor at hz
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
    exact Finset.mem_Icc.mpr ⟨hzlo, Finset.le_sup (f := id) hz⟩

/-- The donor span has scale `β - a` when its greatest element has scale `β`. -/
theorem donorSpan_tendsto {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {a β : ℝ}
    (hx : Tendsto (fun n => (leastPositive (S n) : ℝ) / n) l (𝓝 a))
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) l (𝓝 β))
    (hlo : ∀ᶠ n in l, leastPositive (S n) ∈ donor (S n) n) :
    Tendsto (fun n => (((donor (S n) n).sup id - leastPositive (S n) : ℕ) : ℝ) / n) l
      (𝓝 (β - a)) := by
  refine (hβ.sub hx).congr' ?_
  filter_upwards [hlo] with n hn
  have hle : leastPositive (S n) ≤ (donor (S n) n).sup id := Finset.le_sup (f := id) hn
  rw [Nat.cast_sub hle, sub_div]

/-- Lev's limiting block for a donor of prescribed eventual type. -/
theorem donorLevBlock {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a β : ℝ}
    {d j : ℕ} (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3))
    (hType : ∀ᶠ n in U, differenceStep (donor (S n) n) (leastPositive (S n)) = d ∧
      levParameter (((donor (S n) n).sup id - leastPositive (S n)) / d) (donor (S n) n).card = j)
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    let p := P ((1 - 4 * a) / 3)
    let w := β - a
    let γ := fun n => levEndpoint (((donor (S n) n).sup id - leastPositive (S n)) / d)
      (donor (S n) n).card
    ∃ ρ : ZMod d, 1 ≤ d ∧ 1 ≤ j ∧
      (∀ᶠ n in U, (leastPositive (S n) : ZMod d) = ρ) ∧
      d * j * p ≤ w ∧ w ≤ d * (j + 1) * p ∧
      (∀ h : ℕ, 2 * j ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        h * leastPositive (S n) + d * γ n ≤ z →
        z + d * γ n ≤ h * (donor (S n) n).sup id → z ∈ h • donor (S n) n) ∧
      ∀ h : ℕ,
        Tendsto (fun n => ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) / n)
          U (𝓝 (h * a + 2 * j * w - j * (j + 1) * d * p)) ∧
        Tendsto (fun n => ((h * (donor (S n) n).sup id : ℕ) : ℝ) / n -
            ((d * γ n : ℕ) : ℝ) / n)
          U (𝓝 (h * a + (h - 2 * j) * w + j * (j + 1) * d * p)) := by
  have hcard := donorCard_tendsto hP ha₀ ha
  have hext := donor_extrema hcard hp
  have hspan := donorSpan_tendsto hP.scale hβ (hext.mono fun _ h => h.1)
  obtain ⟨d', j', ρ, hd, hj, -, -, hType', hlo, hhi, hfill, hlim⟩ :=
    levLimitingBlock U (fun n => donor (S n) n) (fun n => leastPositive (S n))
      (fun n => (donor (S n) n).sup id) _ a _ hP.le_atTop hext hcard hp hP.scale hspan
  obtain ⟨n, hn, hn'⟩ := (hType.and hType').exists
  have hd' : d' = d := hn'.1.symm.trans hn.1
  subst d'
  have hj' : j' = j := hn'.2.1.symm.trans hn.2
  subst j'
  exact ⟨ρ, hd, hj, hType'.mono (fun _ h => h.2.2), hlo, hhi, hfill, hlim⟩

/-- **Packing of donor types.** -/
theorem donorPacking : DonorPacking := by
  intro U S P a d j β hP h420 hs ha₁ ha₂ hType hβ
  obtain ⟨-, hL, hpL⟩ := donorEntry U S P a hP h420 hs ha₁ ha₂
  have hp : 1 / 84 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, hd, hj, -, hpack, -, -, -⟩ :=
    donorLevBlock hP (by linarith) (by linarith) (by linarith) hType hβ
  have hβq : β ≤ (1 - 4 * a) / 3 := by
    refine le_of_tendsto_of_tendsto hβ
      (donorUpperCutoff_tendsto hP.le_atTop hP.scale (by linarith)) ?_
    exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (donorSup_le_cutoff (S n) n)) (Nat.cast_nonneg n)
  have hwidth : β - a ≤ (1 - 7 * a) / 3 := by linarith
  have hdj : (0 : ℝ) < (d : ℝ) * j := by positivity
  have hlt : (d : ℝ) * j < 28 * (1 - 7 * a) := by
    have h := (mul_lt_mul_of_pos_left hp hdj).trans_le (hpack.trans hwidth)
    linarith
  refine ⟨hpack, hwidth, ?_, fun ha => ?_⟩
  · have h : (d : ℝ) * j < 7 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  · have h : (d : ℝ) * j < 4 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)

end Erdos361.Shared
