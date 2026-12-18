module

public import Erdos361.Certificates.T4Generator.PrefixData
public import Erdos361.UpperBound.Rows.Row19.Families

import Erdos361.UpperBound.Rows.Row19.Block
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The prefix rows

A W3 prefix row `z_i + ⋯ + z_{n-1} ≤ ρ` bounds the windows from index `i` on, so it follows
from `P(t) ≤ ρ` at `t = v - i a`. If `P(t) > 0`, the prefix through `t` has a limiting Lev block
(`T3.prefixLev`): a difference step `d`, a Lev parameter `j` and a top scale `M ≤ t` with
`d j P(t) ≤ M - a`, whose `h`-fold Lev intervals at the arities `h = d m ≥ 2 j` do not straddle
the target, since `d ∣ 420 ∣ n`. For `d j ≥ 12`, or when `ρ` covers the packing bound, packing
alone gives `P(t) ≤ ρ`. Otherwise the checked Lev rows give it (`le_of_levOK`): at the least
arity `h` with `1 ≤ L_h`, either `h` is the first arity or `U_{h - d} ≤ 1`. -/

@[expose] public section

open Filter

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator

/-- The Lev row `α M + β a + γ p ≤ δ` holds at the top scale `M`, the scale `a` and the prefix
mass `p`. -/
def levRowHolds (r : LevRow) (M a p : ℝ) : Prop :=
  (r.α.val : ℝ) * M + r.β.val * a + r.γ.val * p ≤ r.δ.val

/-- The value of `sqDiff`. -/
theorem val_sqDiff (m n : ℕ) : ((sqDiff m n).val : ℝ) = m - n := by
  simp [sqDiff, SQ.val, NQ.val_ofNat]

/-- **A closing pair.** Two Lev rows that pass `levPairOK` bound the prefix mass by the right
side. -/
theorem le_of_levPairOK {lo hi rhs : NQ} {x y : LevRow} (h : levPairOK lo hi rhs x y = true)
    {M a p : ℝ} (hx : levRowHolds x M a p) (hy : levRowHolds y M a p) (hla : (lo.val : ℝ) ≤ a)
    (hah : a ≤ hi.val) : p ≤ rhs.val := by
  simp only [levPairOK, Bool.and_eq_true, SQ.le_iff, SQ.lt_iff, SQ.val_sub, SQ.val_mul,
    SQ.val_add, SQ.val_ofNQ, SQ.val_ofNat, Nat.cast_zero] at h
  obtain ⟨⟨⟨⟨hαx, hαy⟩, hF⟩, hl⟩, hu⟩ := h
  have hαx' : (x.α.val : ℝ) ≤ 0 := by exact_mod_cast hαx
  have hαy' : (0 : ℝ) ≤ y.α.val := by exact_mod_cast hαy
  have hF' : (0 : ℝ) < y.α.val * x.γ.val - x.α.val * y.γ.val := by exact_mod_cast hF
  have hl' : ((y.α.val * x.δ.val - x.α.val * y.δ.val : ℚ) : ℝ) ≤
      ((rhs.val * (y.α.val * x.γ.val - x.α.val * y.γ.val) +
        (y.α.val * x.β.val - x.α.val * y.β.val) * lo.val : ℚ) : ℝ) := by exact_mod_cast hl
  have hu' : ((y.α.val * x.δ.val - x.α.val * y.δ.val : ℚ) : ℝ) ≤
      ((rhs.val * (y.α.val * x.γ.val - x.α.val * y.γ.val) +
        (y.α.val * x.β.val - x.α.val * y.β.val) * hi.val : ℚ) : ℝ) := by exact_mod_cast hu
  push_cast at hl' hu'
  unfold levRowHolds at hx hy
  -- Eliminate `M`.
  have hkey := add_le_add (mul_le_mul_of_nonneg_left hx hαy')
    (mul_le_mul_of_nonneg_left hy (neg_nonneg.mpr hαx'))
  set F : ℝ := y.α.val * x.γ.val - x.α.val * y.γ.val with hFdef
  set B : ℝ := y.α.val * x.β.val - x.α.val * y.β.val with hBdef
  set D : ℝ := y.α.val * x.δ.val - x.α.val * y.δ.val with hDdef
  have hFBD : F * p + B * a ≤ D := by
    rw [hFdef, hBdef, hDdef]
    linarith
  -- Bound the term in `a` at an end of the cell.
  have hBa : D ≤ rhs.val * F + B * a := by
    rcases le_total 0 B with hB | hB
    · nlinarith [mul_le_mul_of_nonneg_left hla hB]
    · nlinarith [mul_le_mul_of_nonpos_left hah hB]
  have hFp : F * p ≤ F * rhs.val := by linarith
  exact le_of_mul_le_mul_left hFp hF'

/-- The packing row holds when `d j p ≤ M - a`. -/
theorem levPackRow_holds {M a p : ℝ} {d j : ℕ} (h : (d : ℝ) * j * p ≤ M - a) :
    levRowHolds (levPackRow d j) M a p := by
  simp only [levRowHolds, levPackRow, val_sqDiff]
  push_cast
  linear_combination h

/-- The cutoff row holds when `M ≤ v - i a`. -/
theorem levCutoffRow_holds {M a p : ℝ} {v : NQ} {i : ℕ} (h : M ≤ (v.val : ℝ) - i * a) :
    levRowHolds (levCutoffRow v i) M a p := by
  simp only [levRowHolds, levCutoffRow, val_sqDiff, SQ.val_ofNQ]
  push_cast
  linear_combination h

/-- The lower row holds when the `h`-fold Lev interval starts at `1` or later. -/
theorem levLowerRow_holds {M a p : ℝ} {d j h : ℕ}
    (hL : 1 ≤ (h : ℝ) * a + 2 * j * (M - a) - j * (j + 1) * d * p) :
    levRowHolds (levLowerRow d j h) M a p := by
  simp only [levRowHolds, levLowerRow, val_sqDiff]
  push_cast
  linear_combination hL

/-- The upper row holds when the `h`-fold Lev interval ends at `1` or earlier. -/
theorem levUpperRow_holds {M a p : ℝ} {d j h : ℕ}
    (hU : (h : ℝ) * a + (h - 2 * j) * (M - a) + j * (j + 1) * d * p ≤ 1) :
    levRowHolds (levUpperRow d j h) M a p := by
  simp only [levRowHolds, levUpperRow, val_sqDiff]
  push_cast
  linear_combination hU

/-- **The arity loop.** If the Lev interval at the arity `d m ≥ 2 j` ends by `1` and the later
arities pass `levAritiesOK`, the prefix mass is at most the right side. -/
theorem le_of_levAritiesOK {cutoff lo hi rhs : NQ} {i d j : ℕ} {M a p : ℝ} (hj : 1 ≤ j)
    (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) (hpack : levRowHolds (levPackRow d j) M a p)
    (hcut : levRowHolds (levCutoffRow cutoff i) M a p)
    (hLev : ∀ m : ℕ, 2 * j ≤ d * m →
      levRowHolds (levLowerRow d j (d * m)) M a p ∨ levRowHolds (levUpperRow d j (d * m)) M a p) :
    ∀ fuel m : ℕ, 2 * j ≤ d * m → levRowHolds (levUpperRow d j (d * m)) M a p →
      levAritiesOK cutoff lo hi rhs i d j fuel m = true → p ≤ rhs.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro m _ _ h
    simp [levAritiesOK] at h
  | succ fuel ih =>
    intro m hm hU h
    rw [levAritiesOK] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hclose | ⟨hpairs, hrest⟩
    · -- The upper row with the packing row.
      have hjm : j ≤ d * m + 1 := by omega
      have hc := cast_le hclose
      rw [NQ.val_ofNat, NQ.val_add, NQ.val_nsmul, NQ.val_nsmul] at hc
      push_cast [Nat.cast_sub hjm] at hc
      have hU' := hU
      have hpack' := hpack
      simp only [levRowHolds, levUpperRow, levPackRow, val_sqDiff] at hU' hpack'
      push_cast at hU' hpack'
      have hm' : (2 * j : ℝ) ≤ d * m := by exact_mod_cast hm
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hd' : (1 : ℝ) ≤ d := by
        have : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with hd0 | hd0
          · rw [hd0, zero_mul] at hm
            omega
          · exact hd0
        exact_mod_cast this
      have hprod : 0 ≤ ((d : ℝ) * m - 2 * j) * (M - a - j * d * p) :=
        mul_nonneg (by linarith) (by linarith)
      have hlo : (d : ℝ) * m * lo.val ≤ d * m * a :=
        mul_le_mul_of_nonneg_left hla (by positivity)
      have hpos : (0 : ℝ) < j * d * (d * m + 1 - j) :=
        mul_pos (by positivity) (by linarith)
      have hle : (j : ℝ) * d * (d * m + 1 - j) * p ≤ j * d * (d * m + 1 - j) * rhs.val := by
        nlinarith
      exact le_of_mul_le_mul_left hle hpos
    · by_cases hL : levRowHolds (levLowerRow d j (d * m + d)) M a p
      · rcases hpairs with ((h₁ | h₂) | h₃) | h₄
        · exact le_of_levPairOK h₁ hL hcut hla hah
        · exact le_of_levPairOK h₂ hpack hU hla hah
        · exact le_of_levPairOK h₃ hL hU hla hah
        · exact le_of_levPairOK h₄ hU hcut hla hah
      · have hm' : 2 * j ≤ d * (m + 1) := hm.trans (Nat.mul_le_mul_left d (Nat.le_succ m))
        rcases hLev (m + 1) hm' with hL' | hU'
        · rw [Nat.mul_succ] at hL'
          exact absurd hL' hL
        · exact ih (m + 1) hm' hU' hrest

/-- **The Lev bound.** A step `d` and parameter `j` that pass `levOK` bound the mass `p` of a
prefix whose Lev block has these rows, where `hLev` states that no Lev interval at an arity
`d m ≥ 2 j` straddles the target. -/
theorem le_of_levOK {cutoff lo hi rhs : NQ} {i d j : ℕ} (h : levOK cutoff lo hi rhs i d j = true)
    (hd : 1 ≤ d) (hj : 1 ≤ j) {M a p : ℝ} (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val)
    (hpack : levRowHolds (levPackRow d j) M a p) (hcut : levRowHolds (levCutoffRow cutoff i) M a p)
    (hLev : ∀ m : ℕ, 2 * j ≤ d * m →
      levRowHolds (levLowerRow d j (d * m)) M a p ∨ levRowHolds (levUpperRow d j (d * m)) M a p) :
    p ≤ rhs.val := by
  simp only [levOK, Bool.and_eq_true] at h
  obtain ⟨hfirst, hrest⟩ := h
  have hm : 2 * j ≤ d * ((2 * j + d - 1) / d) := by
    have h₁ := Nat.div_add_mod (2 * j + d - 1) d
    have h₂ := Nat.mod_lt (2 * j + d - 1) (by omega : 0 < d)
    omega
  rcases hLev _ hm with hL | hU
  · exact le_of_levPairOK hfirst hL hcut hla hah
  · exact le_of_levAritiesOK hj hla hah hpack hcut hLev _ _ hm hU hrest

/-- **Prefix rows.** A row that passes `prefixRowOK` holds for a standing profile on multiples of
`420` whose scale lies in the cell. -/
theorem prefixRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {cutoff lo hi : NQ}
    (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {size : ℕ}
    {b : BaseRow} (h : prefixRowOK cutoff lo hi size b = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  have ha : 0 < a := hlo.trans_le hla
  unfold prefixRowOK at h
  split at h
  · rename_i i _
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hi, hcoef⟩, h12⟩, hcases⟩ := h
    unfold Row.Holds
    rw [sum_blockCoeff hcoef (by omega)]
    set t := (cutoff.val : ℝ) - i * a with htdef
    have hR : (0 : ℝ) ≤ b.row.rhs.val := by exact_mod_cast NQ.val_nonneg _
    suffices hPt : P t ≤ b.row.rhs.val by
      have := Shared.profile_nonneg hP.toIsProfile (t - ((size - i : ℕ) : ℝ) * a)
      rw [windowMass]
      linarith
    by_contra hgt
    rw [not_le] at hgt
    have hp : 0 < P t := hR.trans_lt hgt
    have hta : a < t := by
      by_contra hle
      rw [not_lt] at hle
      rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale t hle] at hp
      exact lt_irrefl _ hp
    obtain ⟨d, j, ρ, M, hd, hj, -, hMt, hpack, hLev⟩ := T3.prefixLev hP (by linarith) hp
    -- Packing bounds `d j P(t)` by the span `v - (i + 1) l`.
    have hspan : (d : ℝ) * j * P t ≤ (NQ.tsub cutoff (NQ.nsmul (i + 1) lo)).val := by
      rw [NQ.val_tsub, NQ.val_nsmul]
      push_cast
      refine le_trans ?_ (le_max_left _ _)
      have : ((i : ℝ) + 1) * lo.val ≤ (i + 1) * a := mul_le_mul_of_nonneg_left hla (by positivity)
      linarith
    by_cases hdj : 12 ≤ d * j
    · have h12' := cast_le h12
      rw [NQ.val_nsmul] at h12'
      push_cast at h12'
      have : (12 : ℝ) * P t ≤ d * j * P t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdj) hp.le
      linarith
    have hd11 : d ∈ List.range' 1 11 := List.mem_range'_1.mpr ⟨hd, by nlinarith⟩
    have hj11 : j ∈ List.range' 1 (11 / d) :=
      List.mem_range'_1.mpr ⟨hj, by
        rw [Nat.lt_one_add_iff, Nat.le_div_iff_mul_le (by omega)]
        nlinarith⟩
    have hdj0 : (0 : ℝ) < d * j := by
      have : 0 < d * j := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    rcases hcases d hd11 j hj11 with hpk | ⟨h420d, hlev⟩
    · have hpk' := cast_le hpk
      rw [NQ.val_nsmul] at hpk'
      push_cast at hpk'
      have : (d : ℝ) * j * P t ≤ d * j * b.row.rhs.val := by linarith
      exact absurd (le_of_mul_le_mul_left this hdj0) (not_le.mpr hgt)
    have hdvd : d ∣ 420 := Nat.dvd_of_mod_eq_zero h420d
    have hLev' : ∀ m : ℕ, 2 * j ≤ d * m → levRowHolds (levLowerRow d j (d * m)) M a (P t) ∨
        levRowHolds (levUpperRow d j (d * m)) M a (P t) := by
      intro m hm
      have hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((d * m : ℕ) : ZMod d) * ρ := by
        filter_upwards [h420] with n hn
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdvd.trans hn), Nat.cast_mul, ZMod.natCast_self,
          zero_mul, zero_mul]
      rcases hLev (d * m) hm hρ with hL | hU
      · exact Or.inl (levLowerRow_holds hL)
      · exact Or.inr (levUpperRow_holds hU)
    have := le_of_levOK hlev hd hj hla hah (levPackRow_holds hpack) (levCutoffRow_holds hMt) hLev'
    linarith
  · simp at h

/-- The prefix rows of every ledger run hold. -/
theorem ledgerFamilyRows_prefixCap : LedgerFamilyRows .prefixCap := by
  intro r hr U S P a hP hS hB c hc hclo hchi b hb hfam
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_prefixOK r hr) c hc
  have hrow := List.all_eq_true.mp hcell b hb
  simp only [hfam, decide_true, Bool.not_true, Bool.false_or] at hrow
  have hel := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_elementaryOK r hr) c hc
  simp only [Bool.and_eq_true] at hel
  have hpos : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp hel.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  exact prefixRow_holds hP (hS.mono fun n h => h.1) hpos hclo hchi hrow

end Erdos361.Row19
