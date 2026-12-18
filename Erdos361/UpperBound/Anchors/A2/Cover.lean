module

public import Erdos361.Certificates.T7Cover.Pieces
public import Erdos361.UpperBound.Anchors.A2.Elementary
public import Erdos361.UpperBound.Anchors.A2.Pieces
public import Erdos361.UpperBound.Anchors.A2.Windows
public import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The cover of anchor A2

On multiples of `420`, `P(23/60) ≤ 1/12` for every least scale `a ∈ [1/24, 1/10]`. The pieces of
the certificate `T7Cover` close the scales: the five window cells (`A2.windowCells`), the three
elementary windows (`A2.elementary`), 82 groups with density cases and 95 groups with a cell
free of density rows (`closed_groupPiece`, `closed_cellPiece`), and the two bands of Z2. On each
band a phase cell closes case A of the donor split, where the donor mass is at most
`π(a) = -217/1000 + 5a/2`; case B, where it exceeds `π(a)`, follows from `A2.z2CaseB`. -/

@[expose] public section

open Filter

namespace Erdos361.A2

open Shared Certificates Certificates.T7Phase Certificates.T7Cover

/-- **Case B of Z2.** On multiples of `420`, at a least scale in `[4/45, 4267/48000]` or
`[12803/144000, 179/2000]`, a bottom donor of mass `P(23/60 - 3a) > -217/1000 + 5a/2` gives
`P(23/60) ≤ 1/12`. -/
def Z2CaseB : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ), StandingProfile U S P a →
    (∀ᶠ n in U, 420 ∣ n) → (4 / 45 ≤ a ∧ a ≤ 4267 / 48000 ∨ 12803 / 144000 ≤ a ∧ a ≤ 179 / 2000) →
    -217 / 1000 + 5 * a / 2 < P (23 / 60 - 3 * a) → P (23 / 60) ≤ 1 / 12

/-- A closed interval from bounds on real endpoints. -/
theorem Closed.of_real {lo hi : NQ} {l h : ℝ} (hl : ((lo.val : ℚ) : ℝ) = l)
    (hh : ((hi.val : ℚ) : ℝ) = h)
    (H : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 24 ≤ a → l ≤ a → a ≤ h →
      P (23 / 60) ≤ 1 / 12) : Closed lo hi := fun U S P a hP h420 ha hlo hhi =>
  H U S P a hP h420 ha (hl ▸ hlo) (hh ▸ hhi)

/-- The cutoff `23/60 - 3a` of the Z2 donor. -/
def z2Cut : Cert8A.Aff := ⟨⟨⟨23, 59⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨3, 0⟩⟩⟩

/-- The cap `-217/1000 + 5a/2` of the Z2 donor. -/
def z2Cap : Cert8A.Aff := ⟨⟨⟨0, 0⟩, ⟨217, 999⟩⟩, ⟨⟨5, 1⟩, ⟨0, 0⟩⟩⟩

/-- **A Z2 band.** A checked group with a cell without density rows, whose donor rows have the
Z2 cutoff and cap, is closed on a Z2 band given case B. -/
theorem closed_z2 (hZ2 : Z2CaseB) {g : Group} {cells : List Cell} (hg : g.ok = true)
    (hcells : cells.all (Cell.ok g) = true) (hcase : cells.any noCase = true)
    (hdon : donorOK z2Cut z2Cap g cells = true) {l h : ℝ}
    (hl : ((g.lo.val : ℚ) : ℝ) = l) (hh : ((g.hi.val : ℚ) : ℝ) = h)
    (hband : ∀ a : ℝ, l ≤ a → a ≤ h →
      4 / 45 ≤ a ∧ a ≤ 4267 / 48000 ∨ 12803 / 144000 ≤ a ∧ a ≤ 179 / 2000) :
    Closed g.lo g.hi := by
  refine closed_cell hg hcells hcase (donorRows_of_caseB hdon ?_)
  intro U S P a hP h420 _ hlo hhi hp
  have hcut : z2Cut.real a = 23 / 60 - 3 * a := by
    simp only [z2Cut, Cert8A.Aff.real_mk, SQ.val, NQ.val, NQ.den]
    norm_num
    ring
  have hcap : z2Cap.real a = -217 / 1000 + 5 * a / 2 := by
    simp only [z2Cap, Cert8A.Aff.real_mk, SQ.val, NQ.val, NQ.den]
    norm_num
    ring
  rw [hcut, hcap] at hp
  exact hZ2 U S P a hP h420 (hband a (hl ▸ hlo) (hh ▸ hhi)) hp

/-- The fixed intervals of the cover are closed, given case B of Z2. -/
theorem fixedIntervals_closed (hZ2 : Z2CaseB) : ∀ p ∈ fixedIntervals, Closed p.1 p.2 := by
  have hval (n d : ℕ) : (((⟨n, d⟩ : NQ).val : ℚ) : ℝ) = n / (d + 1) := by
    simp only [NQ.val, NQ.den]
    push_cast
    ring
  simp only [fixedIntervals, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact windowCells hP h420 (Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩)
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact windowCells hP h420
      (Or.inr (Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩))
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact windowCells hP h420
      (Or.inr (Or.inr (Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩)))
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact windowCells hP h420 (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩))))
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact windowCells hP h420 (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩))))
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact elementary hP h420 (Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩)
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact elementary hP h420
      (Or.inr (Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩))
  · refine Closed.of_real (hval _ _) (hval _ _) fun U S P a hP h420 _ h₁ h₂ => ?_
    exact elementary hP h420
      (Or.inr (Or.inr ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩))
  · exact closed_z2 hZ2 group_z2b6_00_ok cells_z2b6_00_ok (by decide +kernel)
      (by decide +kernel) (hval 4 44) (hval 4267 47999) fun a h₁ h₂ =>
        Or.inl ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩
  · exact closed_z2 hZ2 group_z2b7_00_ok cells_z2b7_00_ok (by decide +kernel)
      (by decide +kernel) (hval 12803 143999) (hval 179 1999) fun a h₁ h₂ =>
        Or.inr ⟨by norm_num at h₁; linarith, by norm_num at h₂; linarith⟩

/-- The intervals of the cover are closed, given case B of Z2. -/
theorem intervals_closed (hZ2 : Z2CaseB) : ∀ p ∈ intervals, Closed p.1 p.2 := by
  simp only [intervals, List.mem_append, List.mem_map]
  rintro p ((hp | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩)
  · exact fixedIntervals_closed hZ2 p hp
  · exact closed_groupPiece q
  · exact closed_cellPiece q

/-- **Anchor A2, given case B of Z2.** On multiples of `420`, the prefix of the semigroup up to
`23n/60` has at most `(1/12 + o(1)) n` elements when the least element lies in
`[(1/24 - o(1)) n, (1/10 + o(1)) n]`. -/
theorem scaledPrefixBound_of_z2 (hZ2 : Z2CaseB) :
    ScaledPrefixBound 420 (23 / 60) (1 / 12) (1 / 24) (1 / 10) := by
  have h := closed_of_cover (intervals_closed hZ2) cover_ok
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ hlo hhi hH => ?_
  refine (h U S P a hP (hS.mono fun _ h => h.1) hlo ?_ ?_).not_gt hH
  · norm_num [NQ.val, NQ.den]
    linarith
  · norm_num [NQ.val, NQ.den]
    linarith

end Erdos361.A2
