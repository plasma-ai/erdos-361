module

public import Erdos361.UpperBound.Rows.Row22.DonorPacking
public import Erdos361.UpperBound.Rows.Row22.ShortDonor
import Mathlib.Tactic.Linarith

/-! # The second window in the step-three donor boxes -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

/-- The hypotheses shared by all boxes in the nonzero-residue step-three case. -/
structure StepThreeContext (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a s p w : ℝ) (ρ : ZMod 3) : Prop where
  profile : StandingProfile U S P a
  divisible : ∀ᶠ n in U, 420 ∣ n
  residue : ρ ≠ 0
  cutoff_lo : 91 / 240 ≤ s
  cutoff_hi : s ≤ 27 / 70
  scale_lo : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a
  scale_hi : a ≤ s / 3
  scale_ceiling : 9 * a ≤ 8 * (s - 3 * ((4 * s - 3 / 5) / 11))
  unsaturated : 2 * windowMass P a s + windowMass P a (s - a) ≤ a
  donor_mass : p = P (s - 2 * a)
  mass_lower : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ p
  span_lower : 3 * p ≤ w
  span_upper : w ≤ 6 * p
  span_cutoff : w ≤ s - 3 * a
  excess : (4 * s - 3 / 5) / 11 < P s
  fill : ∀ h : ℕ, 2 ≤ h → ∀ lo hi : ℝ,
    (h : ℝ) * a + 2 * w - 6 * p < lo → hi < (h : ℝ) * a + ((h : ℝ) - 2) * w + 6 * p →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 3) = h * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n

/-- The root limits of the subdivision follow from the ramp and Lev budgets. -/
theorem StepThreeContext.root_bounds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ) :
    1 / 9 ≤ a ∧ a ≤ 31 / 270 ∧ 5 / 432 ≤ p ∧ p ≤ 11 / 630 ∧ 5 / 144 ≤ w ∧ w ≤ 11 / 210 := by
  have ha₀ : 1 / 9 ≤ a := by linarith only [H.cutoff_lo, H.scale_lo]
  have ha₁ : a ≤ 31 / 270 := by linarith only [H.cutoff_lo, H.scale_ceiling]
  have hp₀ : 5 / 432 ≤ p := by linarith only [H.cutoff_lo, ha₁, H.mass_lower]
  have hw₁ : w ≤ 11 / 210 := by linarith only [H.cutoff_hi, ha₀, H.span_cutoff]
  exact ⟨ha₀, ha₁, hp₀, by linarith only [H.span_lower, hw₁],
    by linarith only [hp₀, H.span_lower], hw₁⟩

/-- The closed segments of one residue run head to tail, from l through u. -/
def StepThreeChain {ι : Type*} (c : ι → Fin 3) (L R : ι → ℝ) (r : Fin 3) :
    List ι → ℝ → ℝ → Prop
  | [], l, u => l = u
  | i :: is, l, u => L i = l ∧ c i = r ∧ StepThreeChain c L R r is (R i) u

private theorem chain_covers {ι : Type*} {c : ι → Fin 3} {L R : ι → ℝ}
    {r : Fin 3} {pieces : List ι} {l u x : ℝ}
    (hc : StepThreeChain c L R r pieces l u) (hx : x ∈ Set.Ioc l u) :
    ∃ i ∈ pieces, c i = r ∧ L i ≤ x ∧ x ≤ R i := by
  induction pieces generalizing l with
  | nil =>
    change l = u at hc
    subst u
    exact (not_lt_of_ge hx.2 hx.1).elim
  | cons i is ih =>
    obtain ⟨hL, hlabel, htail⟩ := hc
    rcases le_or_gt x (R i) with hr | hr
    · exact ⟨i, List.mem_cons_self, hlabel, by simpa only [hL] using hx.1.le, hr⟩
    · obtain ⟨j, hj, hJ⟩ := ih htail ⟨hr, hx.2⟩
      exact ⟨j, List.mem_cons_of_mem _ hj, hJ⟩

private theorem multipleLabels : ∀ ρ : ZMod 3, ρ ≠ 0 → ∀ z : ZMod 3,
    ∃ r : Fin 3, z = (r.val : ZMod 3) * ρ := by decide +kernel

/-- The three residue chains cover the window used in the box comparison. -/
theorem stepThree_shell_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {ρ : ZMod 3} (hρ : ρ ≠ 0) (hP : IsProfile U S P) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) {N : ℕ} (c : Fin N → Fin 3)
    (L R : Fin N → ℝ) (excluded : Fin N → Bool) (pieces : Fin 3 → List (Fin N))
    (hL : ∀ i, 0 ≤ L i) (hLR : ∀ i, L i ≤ R i)
    (hchains : ∀ r, StepThreeChain c L R r (pieces r) t T)
    (hforbid : ∀ i, excluded i = true → ∀ δ > 0,
      ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 3) = ((c i).val : ZMod 3) * ρ →
        (L i + δ) * n ≤ z → (z : ℝ) ≤ (R i - δ) * n → False) :
    3 * (P T - P t) ≤ ∑ i, if excluded i then 0 else R i - L i := by
  have hpartition : ∀ x ∈ Set.Ioc t T, ∀ z : ZMod 3,
      ∃ i ∈ (Finset.univ : Finset (Fin N)), z = ((c i).val : ZMod 3) * ρ ∧ L i ≤ x ∧ x ≤ R i := by
    intro x hx z
    obtain ⟨r, hr⟩ := multipleLabels ρ hρ z
    obtain ⟨i, _, hci, hI⟩ := chain_covers (hchains r) hx
    exact ⟨i, Finset.mem_univ i, by simpa only [hci] using hr, hI⟩
  simpa only [Nat.cast_ofNat] using
    shell_le_of_residue_partition (e := 3) (by decide) hP ht htT Finset.univ
      (fun i => ((c i).val : ZMod 3) * ρ) L R excluded
      (fun i _ => hL i) (fun i _ => hLR i) hpartition (fun i _ => hforbid i)

/-- A larger fixed receiver interval gives a bound on the actual second window. -/
theorem second_window_le_of_shell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t T K : ℝ} (hP : StandingProfile U S P a) (ht : t ≤ s - 2 * a) (hT : s - a ≤ T)
    (hsh : 3 * (P T - P t) ≤ 3 * K) : windowMass P a (s - a) ≤ K := by
  have hL := profile_monotone hP.toIsProfile ht
  have hR := profile_monotone hP.toIsProfile hT
  unfold windowMass
  rw [show s - a - a = s - 2 * a by ring]
  linarith only [hL, hR, hsh]

end Erdos361.Row22
