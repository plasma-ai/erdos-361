module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideLowestWindow
import Erdos361.Exact.TenSideMidMeshCells0
import Erdos361.Exact.TenSideMidMeshCells5
import Erdos361.Exact.TenSideMidMeshCells10
import Erdos361.Exact.TenSideMidMeshGap
import Erdos361.Exact.TenSideMidMeshGrid
import Erdos361.Exact.TenSideMidPower
import Erdos361.Exact.TenSideSmallStepDoubled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict middle meshes at the order-ten switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row3 Certificates.Row3Gap

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

namespace TenMesh

private theorem rows (D : Caps U S P a) (L : Cell) (T : Tree) (hmem : (L, T) ∈ records)
    (hlo : (L.lo : ℝ) ≤ a) (hhi : a < (L.hi : ℝ)) : GapRowsHold L T P a := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact gap_rows_0 D hlo hhi.le
  · exact gap_rows_1 D hlo hhi.le
  · exact gap_rows_2 D hlo hhi.le
  · exact gap_rows_3 D hlo hhi.le
  · exact gap_rows_4 D hlo hhi.le
  · exact gap_rows_5 D hlo hhi.le
  · exact gap_rows_6 D hlo hhi.le
  · exact gap_rows_7 D hlo hhi.le
  · exact gap_rows_8 D hlo hhi.le
  · exact gap_rows_9 D hlo hhi.le
  · exact gap_rows_10 D hlo hhi.le
  · exact gap_rows_11 D hlo hhi.le
  · exact gap_rows_12 D hlo hhi.le
  · exact gap_rows_13 D hlo hhi.le
  · exact gap_rows_14 D hlo hhi.le

private theorem gap_false (D : Caps U S P a)
    (hl : 2921 / 70400 ≤ a) (hu : a < 4283 / 100000) : False := by
  obtain ⟨L, hL, h₀, h₁⟩ := gap_chain _ _ records_chain
    (a := a) (by push_cast; exact hl) (by push_cast; exact hu)
  obtain ⟨⟨L', T⟩, hmem, heq⟩ := List.mem_map.mp hL
  change L' = L at heq
  subst L'
  have h := List.all_eq_true.mp records_ok (L, T) hmem
  simp only [Bool.and_eq_true] at h
  exact D.hm.not_lt (profile_lt_gap_cell D.hP (D.hS.mono fun _ hn => hn.1)
    h.1 h.2 h₀ h₁ (rows D L T hmem h₀ h₁))

end TenMesh

/-- The two outer grids and the intervening gap exclude equality below
the start of the doubling comparison. -/
theorem ten_side_mid_mesh (D : TenSideMidSwitch U S P a) (ha : a < 1099 / 20000) : False := by
  have H : TenMesh.Caps U S P a := by
    refine ⟨D, ?_, ?_, ?_⟩
    · intro y Y t u hy hY ht hu hb
      exact step_doubled_pair_of_le D.hP (by linarith [D.ha]) hy hY
        (D.hS.mono fun _ hn => hn.1) D.hm.ge ht hu hb
    · intro t u hscale ht hu htc huc hb
      exact TenSideLowest.tripled_window D.hP D.hS (by linarith [D.ha]) hscale D.hm ht hu htc huc hb
    · intro y Y t h hy hY h₀ h₁ hb
      exact ten_side_mid_power D hy hY h₀ h₁ hb
  rcases lt_or_ge a (2921 / 70400) with h | h
  · exact TenMesh.grid_false H (Or.inl ⟨D.ha.le, h⟩)
  rcases lt_or_ge a (4283 / 100000) with h' | h'
  · exact TenMesh.gap_false H h h'
  exact TenMesh.grid_false H (Or.inr ⟨h', ha⟩)

end Erdos361.Reciprocal
