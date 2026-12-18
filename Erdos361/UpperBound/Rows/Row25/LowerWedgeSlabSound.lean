module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeCover
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the lower-wedge slab certificates -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Erdos361.Certificates.Row3Gap Shared

/-- Checked geometry and duals give the prefix bound from physical inequalities on the cells. -/
theorem scaled_lowerWedge_of_slab {cells : List (LowerWedgeCell × List Row)}
    {lo hi : ℚ} {chains : List (ℚ × List ℕ)} {s : ℝ}
    (hcover : lowerWedgeSlabCover cells (5 / 47) (1593 / 8000) lo hi chains = true)
    (hchecked : cells.all (fun cr => lowerWedgeGeometryOK cr.1 && lowerWedgeDualOK cr.1 cr.2) = true)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (hlo : (lo : ℝ) ≤ s) (hhi : s ≤ (hi : ℝ))
    (hrows : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → 1 / 40 ≤ a → a ≤ 1593 / 8000 * s →
      bound s < P s → ∀ (L : LowerWedgeCell) (rows : List Row), (L, rows) ∈ cells →
      (L.slo : ℝ) ≤ s → s ≤ (L.shi : ℝ) → (L.zlo : ℝ) * s ≤ a → a ≤ (L.zhi : ℝ) * s →
      ∀ r ∈ rows, ∑ i ∈ Finset.range L.windows,
        (coeff r i : ℝ) * windowMass P a (L.cutoff s a - (i : ℝ) * a) ≤ (r.cap : ℝ)) :
    ScaledPrefixBound 4620 s (bound s) (1 / 40) (1593 / 8000 * s) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha ha' hex => ?_
  have h4620 := hclass.mono fun _ hn => hn.1
  have hspos : 0 < s := by linarith
  have hratio := (lowerWedge_geometry hs hs' ha ha').1
  obtain ⟨⟨L, rows⟩, hmem, hsl, hsh, hzlo, hzhi⟩ :=
    lowerWedgeSlabCover_mem (z := a / s) hcover hlo hhi
      (by norm_num; exact (le_div_iff₀ hspos).2 hratio)
      (by norm_num; exact (div_le_iff₀ hspos).2 ha')
  have hz₀ := (le_div_iff₀ hspos).1 hzlo
  have hz₁ := (div_le_iff₀ hspos).1 hzhi
  have hcheck := List.all_eq_true.mp hchecked (L, rows) hmem
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨hp, hm⟩ := lowerWedge_cell_physical hcheck.1 hP h4620 hs hs' ha ha' hsh hz₀ hz₁ hex
  exact hex.not_ge (lowerWedge_le_of_checked_dual hcheck.2 _ hsl hp hm
    (hrows U S P a hP h4620 ha ha' hex L rows hmem hsl hsh hz₀ hz₁))

/-- Dispatch each ledger row to its checked auxiliary tag or its word recipe. -/
theorem scaled_lowerWedge_of_sources {α : Type*} {cells : List (LowerWedgeCell × List Row)}
    {lo hi : ℚ} {chains : List (ℚ × List ℕ)} {s : ℝ}
    {words : List ((ℕ × ℕ) × α)} {aux : List ((ℕ × ℕ) × LowerWedgeSelection)}
    (hcover : lowerWedgeSlabCover cells (5 / 47) (1593 / 8000) lo hi chains = true)
    (hchecked : cells.all (fun cr => lowerWedgeGeometryOK cr.1 && lowerWedgeDualOK cr.1 cr.2) = true)
    (hsource : lowerWedgeSourcesOK cells words aux = true)
    (haux : aux.all (lowerWedgeSelectionAt cells) = true)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (hlo : (lo : ℝ) ≤ s) (hhi : s ≤ (hi : ℝ))
    (hword : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → 1 / 40 ≤ a → a ≤ 1593 / 8000 * s →
      bound s < P s → ∀ {i j : ℕ} {L : LowerWedgeCell} {rows : List Row} {r : Row} {W : α},
      cells[i]? = some (L, rows) → rows[j]? = some r → ((i, j), W) ∈ words →
      (L.slo : ℝ) ≤ s → s ≤ (L.shi : ℝ) → (L.zlo : ℝ) * s ≤ a → a ≤ (L.zhi : ℝ) * s →
      ∑ t ∈ Finset.range L.windows, (coeff r t : ℝ) *
        windowMass P a (L.cutoff s a - (t : ℝ) * a) ≤ (r.cap : ℝ)) :
    ScaledPrefixBound 4620 s (bound s) (1 / 40) (1593 / 8000 * s) := by
  refine scaled_lowerWedge_of_slab hcover hchecked hs hs' hlo hhi ?_
  intro U S P a hP hdiv ha ha' hex L rows hmem hsl hsh hz₀ hz₁ r hr
  obtain ⟨i, j, hcell, hrow, htag⟩ := lowerWedge_sources_of_mem hsource hmem hr
  rcases htag with ⟨W, hW⟩ | ⟨k, hk⟩
  · exact hword U S P a hP hdiv ha ha' hex hcell hrow hW hsl hsh hz₀ hz₁
  · exact lowerWedge_selection_sound (lowerWedgeSelectionAt_checked haux hk hcell hrow)
      hP hdiv hs hs' ha ha' hex hsl hsh hz₀ hz₁

end Erdos361.Row25
