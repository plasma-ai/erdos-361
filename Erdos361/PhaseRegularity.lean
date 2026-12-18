module

public import Erdos361.CellProjection
public import Erdos361.PhaseCorrelation
public import Erdos361.RefinementIteration
public import Erdos361.CharacterBins
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace Erdos361

variable {α β γ ι : Type*} [Fintype α] [Nonempty α]

/-- A box is determined by its initial cell and the phase bins at the chosen frequencies. -/
def phaseLabel (π : α → β) (bins : ι → α → γ) (freqs : List ι) (x : α) :
    β × (Fin freqs.length → γ) :=
  (π x, fun i => bins (freqs.get i) x)

/-- Refining the partition so that a large test correlation is well approximated by a
step function increases the squared norm of the cell means. -/
theorem phase_energy_increment {π : α → β} {ρ : α → γ} (forget : γ → β)
    (href : ∀ x, π x = forget (ρ x)) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {v : α → ℂ} {w : γ → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (happr : ∀ x, ‖v x - w (ρ x)‖ ≤ η / 4)
    (hlarge : η < ‖phaseCorrelation (fun x => f x - cellMean π f x) v‖) :
    (𝔼 x, (cellMean π f x)^2) + η^2 / 4 ≤ 𝔼 x, (cellMean ρ f x)^2 := by
  let residual := fun x => f x - cellMean π f x
  let diff := fun x => cellMean ρ f x - cellMean π f x
  let step := fun x => w (ρ x)
  have hres (x : α) : |residual x| ≤ 1 := by
    obtain ⟨h0,h1⟩ := cellMean_unit_interval π f hf x
    dsimp [residual]
    exact abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
  have herr : ‖phaseCorrelation residual v - phaseCorrelation residual step‖ ≤ η / 4 := by
    rw [← phaseCorrelation_sub_right]
    exact norm_phaseCorrelation_le hres happr
  have horth := phaseCorrelation_eq_zero_of_orthogonal ρ _ (cellMean_sub_orthogonal ρ f) w
  have heq : phaseCorrelation residual step = phaseCorrelation diff step := by
    dsimp [residual, diff, step] at *
    rw [phaseCorrelation_sub_left] at horth
    rw [phaseCorrelation_sub_left, phaseCorrelation_sub_left, sub_eq_zero.mp horth]
  have htri := norm_sub_norm_le (phaseCorrelation residual v) (phaseCorrelation residual step)
  change η < ‖phaseCorrelation residual v‖ at hlarge
  have hhigh : η / 2 ≤ ‖phaseCorrelation diff step‖ := by
    rw [← heq]
    linarith
  have hcs := phaseCorrelation_sq_le (f := diff) (v := step) (fun x => hw (ρ x))
  have hsq := pow_le_pow_left₀ (show 0 ≤ η / 2 by linarith) hhigh 2
  rw [cellMean_energy_refinement π ρ forget href f]
  refine add_le_add le_rfl ?_
  change η ^ 2 / 4 ≤ 𝔼 x, diff x ^ 2
  nlinarith

/-- If a phase bin approximates its character uniformly within `η/4`, adding at
most `⌈4/η²⌉` frequencies makes every weighted residual correlation at most `η`.
A weight may be the indicator of any collection of the initial cells. -/
theorem exists_phase_regular_list (π : α → β) (χ : ι → α → ℂ) (bins : ι → α → γ)
    (center : γ → ℂ) (hcenter : ∀ b, ‖center b‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hbins : ∀ r x, ‖χ r x - center (bins r x)‖ ≤ η / 4)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ l : List ι, l.length ≤ ⌈4 / η^2⌉₊ ∧ ∀ (w : β → ℂ), (∀ b, ‖w b‖ ≤ 1) → ∀ r,
      ‖phaseCorrelation (fun x => f x - cellMean (phaseLabel π bins l) f x)
        (fun x => w (π x) * χ r x)‖ ≤ η := by
  let en (l : List ι) := 𝔼 x, (cellMean (phaseLabel π bins l) f x)^2
  let good (l : List ι) := ∀ (w : β → ℂ), (∀ b, ‖w b‖ ≤ 1) → ∀ r,
    ‖phaseCorrelation (fun x => f x - cellMean (phaseLabel π bins l) f x)
      (fun x => w (π x) * χ r x)‖ ≤ η
  have h0 : 0 ≤ en [] := (cellMean_energy_unit_interval (phaseLabel π bins []) f hf).1
  have h1 (l : List ι) : en l ≤ 1 := (cellMean_energy_unit_interval (phaseLabel π bins l) f hf).2
  have advance (l : List ι) (hbad : ¬ good l) : ∃ r, en l + η^2 / 4 ≤ en (r :: l) := by
    simp only [good, not_forall, not_le] at hbad
    obtain ⟨w, hw, r, hr⟩ := hbad
    refine ⟨r, ?_⟩
    let forget (y : β × (Fin (r :: l).length → γ)) : β × (Fin l.length → γ) :=
      (y.1, fun i => y.2 i.succ)
    let step (y : β × (Fin (r :: l).length → γ)) := w y.1 * center (y.2 0)
    have hstep (y) : ‖step y‖ ≤ 1 := by
      change ‖w y.1 * center (y.2 0)‖ ≤ 1
      rw [norm_mul]
      simpa using mul_le_mul (hw y.1) (hcenter (y.2 0)) (norm_nonneg _) zero_le_one
    apply phase_energy_increment (π := phaseLabel π bins l) (ρ := phaseLabel π bins (r :: l))
      forget (fun _ => rfl) hf hstep hη _ hr
    intro x
    change ‖w (π x) * χ r x - w (π x) * center (bins r x)‖ ≤ η / 4
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)).trans (by simpa using hbins r x)
  have hlength : 1 / (η^2 / 4) = 4 / η^2 := by ring
  simpa only [hlength] using
    exists_short_refinement en good (δ := η^2 / 4) (by positivity) h0 h1 advance

/-- For every precision, a single finite binning works for all finite domains,
all initial partitions and all families of unit-valued phases. -/
theorem exists_uniform_phase_bins {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, ∃ bin : ℂ → Fin B, ∀ {X Y R : Type*} [Fintype X] [Nonempty X]
      (π : X → Y) (χ : R → X → ℂ), (∀ r x, ‖χ r x‖ = 1) →
      ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∃ l : List R, l.length ≤ ⌈4 / η^2⌉₊ ∧
        ∀ (w : Y → ℂ), (∀ b, ‖w b‖ ≤ 1) → ∀ r,
          ‖phaseCorrelation (fun x => f x - cellMean (phaseLabel π (fun s y => bin (χ s y)) l) f x)
            (fun x => w (π x) * χ r x)‖ ≤ η := by
  obtain ⟨B, center, bin, hc, hb⟩ := exists_character_bins (show 0 < η / 4 by linarith)
  refine ⟨B, bin, ?_⟩
  intro X Y R _ _ π χ hχ f hf
  exact exists_phase_regular_list π χ _ center hc hη (fun r x => (hb (χ r x) (hχ r x)).le) f hf

end Erdos361
