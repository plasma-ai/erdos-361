module

public import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.Row15Rates.Data
public import Mathlib.Basic.Real.Basic

/-! # The certified scale alternatives for Row 15 -/

@[expose] public section

namespace Erdos361.Certificates.Row15Cells

/-- The projected pure-power rate used by the checked window. -/
noncomputable def rho (h : ℕ) : ℝ := (Row15Rates.rho h).val

/-- The sum of the certified rates of the deleted windows. -/
noncomputable def totalRate (powers : List ℕ) : ℝ := (powers.map rho).sum

/-- The affine order-seven benchmark. -/
noncomputable def ramp (s : ℝ) : ℝ := (2 * s - 1 / 6) / 7

/-- The lower cutoff of each closed slab. -/
def lowerQ (i : Fin 4) : NQ :=
  match i.val with
  | 0 => ⟨5, 23⟩
  | 1 => ⟨31, 143⟩
  | 2 => ⟨2, 8⟩
  | _ => ⟨7, 29⟩

/-- The upper cutoff of each closed slab. -/
def upperQ (i : Fin 4) : NQ :=
  match i.val with
  | 0 => ⟨31, 143⟩
  | 1 => ⟨2, 8⟩
  | 2 => ⟨7, 29⟩
  | _ => ⟨37, 149⟩

/-- The lower cutoff interpreted over the reals. -/
noncomputable def lower (i : Fin 4) : ℝ := (lowerQ i).val

/-- The upper cutoff interpreted over the reals. -/
noncomputable def upper (i : Fin 4) : ℝ := (upperQ i).val

/-- The certified upper bound on the unshifted left Lev endpoint. -/
noncomputable def leftEnd (a b m : ℝ) (d k h : ℕ) : ℝ :=
  (h - 2 * k : ℕ) * a + (2 * k : ℕ) * b - (k * (k + 1) * d : ℕ) * m

/-- The certified lower bound on the unshifted right Lev endpoint. -/
noncomputable def rightEnd (a m : ℝ) (d k h : ℕ) : ℝ :=
  h * a + (k * (h - k + 1) * d : ℕ) * m

/-- The width lower bound using the lower Lev span when the arity is at least four times k. -/
noncomputable def widthLower (m : ℝ) (d k h : ℕ) : ℝ :=
  (k * (h - 2 * k + 2) * d : ℕ) * m

/-- The width lower bound using the physical span when the arity is below four times k. -/
noncomputable def widthSpan (a b m : ℝ) (d k h : ℕ) : ℝ :=
  (2 * k * (k + 1) * d : ℕ) * m - (4 * k - h : ℕ) * (b - a)

/-- The usable Lev alternative for an allowed difference step and parameter. -/
inductive DonorGate (a b m : ℝ) (d k : ℕ) : Prop where
  | straddle (h j : ℕ) (hd : d ∣ 60) (hlen : 2 * k ≤ h) (hdiv : d ∣ h + j)
      (hl : leftEnd a b m d k h + j * a < 1) (hr : 1 < rightEnd a m d k h + j * a)
  | wideLower (h : ℕ) (hd : d ∣ 60) (hlen : 2 * k ≤ h) (hdiv : d ∣ h)
      (hwide : 4 * k ≤ h) (hl : leftEnd a b m d k h < 1)
      (hw : d * a < widthLower m d k h)
  | wideSpan (h : ℕ) (hd : d ∣ 60) (hlen : 2 * k ≤ h) (hdiv : d ∣ h)
      (hwide : h < 4 * k) (hl : leftEnd a b m d k h < 1)
      (hw : d * a < widthSpan a b m d k h)

/-- A complete single window, possibly clipped at its word budget. -/
def OneWindow (U M a : ℝ) : Prop :=
  ∃ h : ℕ, 4 ≤ h ∧ h ≤ 20 ∧ U / 2 ≤ a ∧
    a * rho h + max 0 (U - (1 + a) / h) ≤ M

/-- After removing at most two windows, the retained prefix has a passing Lev test. -/
def Donor (U M a : ℝ) : Prop :=
  ∃ powers : List ℕ, powers.length ≤ 2 ∧
    (∀ i : Fin powers.length, 4 ≤ powers.get i ∧ powers.get i ≤ 20 ∧
      0 ≤ U - i.val * a ∧ (powers.get i : ℝ) * (U - i.val * a) ≤ 1 + a) ∧
    let b := U - powers.length * a
    let m := M - a * totalRate powers
    a ≤ b ∧ 0 < m ∧ ∃ K : ℕ, b - a < (K + 1 : ℕ) * m ∧
      ∀ d k : ℕ, 0 < d → 0 < k → d * k ≤ K → DonorGate a b m d k

end Erdos361.Certificates.Row15Cells
