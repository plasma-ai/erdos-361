module

public import Erdos361.Certificates.LowBandsResidual.Cells
public import Erdos361.Certificates.BandsScalar.Cover
public import Erdos361.UpperBound.Outer.LowBands.MixedRows
import Erdos361.Certificates.BandsCoupled.CellSound
import Erdos361.Certificates.BandsScalar.ProfileSound
import Erdos361.Certificates.BandsScalar.StairSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the word cells

A passing branch of word cells is a mixed scalar cover through its trim: the staircase covers
the scales up to its start, and each cell closes at the baseline with its frozen rows, where a
mixed word bounds its two rows by its pair bound (`BandsCoupled.word_enum`, `word_tail`). -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar
open Erdos361.Certificates.BandsCoupled (Word Spec gq gridUp mixedBound halfBound)

private theorem real_lt_of_lt {p q : NQ} (h : p.lt q = true) : real p < real q := by
  unfold real
  exact_mod_cast (NQ.lt_iff p q).mp h

private theorem realCap_mix (p q : Cap) (z : NQ) (hz : z.val ≤ 1) :
    realCap (mixCaps p q z) = (realCap p).mix (realCap q) (real z) := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  simp [mixCaps, realCap, ScalarCap.mix, real, NQ.val_mul, NQ.val_add, NQ.val_tsub,
    NQ.val_ofNat, max_eq_left (sub_nonneg.mpr hz)]

private theorem real_endpointScore (top coeff a : NQ) (rows : ℕ) (p : Cap)
    (ha : rows * a.val ≤ top.val) :
    real (endpointScore top coeff a rows p) =
      real a * real coeff + (realCap p).value (real a) (real top - rows * real a) := by
  simp [endpointScore, realCap, ScalarCap.value, real, NQ.val_mul, NQ.val_add, NQ.val_tsub,
    NQ.val_nsmul, max_eq_left (sub_nonneg.mpr ha)]
  ring

/-- One terminal alternative supplies two caps and a convex weight closing at `base`. -/
theorem selectionLE_sound {top base coeff : NQ} {c : Cell} {caps : List Cap} {s : Selection}
    (hl : c.rows * c.lo.val ≤ top.val) (hu : c.rows * c.hi.val ≤ top.val)
    (h : selectionLE top base coeff c caps s = true) :
    ∃ p ∈ caps.map realCap, ∃ q ∈ caps.map realCap, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      real c.lo * real coeff + (p.mix q z).value (real c.lo)
        (real top - c.rows * real c.lo) ≤ real base ∧
      real c.hi * real coeff + (p.mix q z).value (real c.hi)
        (real top - c.rows * real c.hi) ≤ real base := by
  unfold selectionLE at h
  split at h
  · rename_i p q hp hq
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hz, hleft⟩, hright⟩ := h
    have hz' : s.weight.val ≤ 1 := by
      simpa [NQ.val_ofNat] using (NQ.le_iff _ _).mp hz
    have hz₀ : (0 : ℝ) ≤ (s.weight.val : ℝ) := by exact_mod_cast s.weight.val_nonneg
    have hz₁ : (s.weight.val : ℝ) ≤ 1 := by exact_mod_cast hz'
    refine ⟨realCap p, List.mem_map_of_mem (List.mem_of_getElem? hp), realCap q,
      List.mem_map_of_mem (List.mem_of_getElem? hq), real s.weight, hz₀, hz₁, ?_, ?_⟩
    · have hle := le_real hleft
      rwa [real_endpointScore top coeff c.lo c.rows _ hl, realCap_mix p q _ hz'] at hle
    · have hle := le_real hright
      rwa [real_endpointScore top coeff c.hi c.rows _ hu, realCap_mix p q _ hz'] at hle
  · contradiction

/-- A passing closing check closes every terminal alternative at `base`. -/
theorem closesLE_sound {top base cap strip coeff : NQ} {c : Cell}
    (hl : c.rows * c.lo.val ≤ top.val) (hu : c.rows * c.hi.val ≤ top.val)
    (h : closesLE top base cap strip coeff c = true) :
    ScalarCellBounds (real top) (real base) (real c.lo) (real c.hi) (real coeff) c.rows
      ((terminalCaps cap strip c.small c.large c.tail).map (List.map realCap)) := by
  unfold closesLE at h
  intro xs hxs
  split at h
  · rename_i p q r ys zs ws hc ht
    simp only [Bool.and_eq_true] at h
    rw [ht] at hxs
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hxs
    rcases hxs with rfl | rfl | rfl
    · exact selectionLE_sound hl hu h.1.1
    · exact selectionLE_sound hl hu h.1.2
    · exact selectionLE_sound hl hu h.2
  · contradiction

private theorem map_realCap_terminalCaps (cap strip small large tail : NQ) (P L : ℕ → ℝ)
    (h : ℕ) (hp : P h = real small) (hq : L h = real large) (hr : 1 / (h : ℝ) = real tail) :
    (terminalCaps cap strip small large tail).map (List.map realCap) =
      scalarCellCaps P L (real cap) (real strip) h := by
  simp [terminalCaps, realCap, scalarCellCaps, hp, hq, hr, real, NQ.val_ofNat, NQ.val_divNat]

/-- The real value of a frozen density is the scalar density at the frozen arity. -/
theorem real_frozenDensity {p : Profile} {cap lo : NQ} {i : ℕ}
    (hi : (i : ℝ) * real lo ≤ bandJoin p.index) :
    real (frozenDensity p cap lo i) = scalarDensity (profileSmall p) (profileLarge p) (real cap)
      (scalarArity (real lo) (bandJoin p.index - i * real lo)) := by
  rw [← real_top] at hi ⊢
  unfold frozenDensity
  rw [real_clipped, frozenArity_eq hi]
  rfl

/-- A passing chain covers every scale from its edge to the trim. -/
theorem wordChainOK_cover {m J : ℕ} {p : Profile} {b : Branch} {edge : NQ}
    {cells : List WordCell} {a : ℝ} (h : wordChainOK m J p b edge cells = true)
    (ha : real edge < a) (ha' : a ≤ real b.trim) :
    ∃ c ∈ cells, real c.cell.lo < a ∧ a ≤ real c.cell.hi ∧ wordCellOK m J p b c = true := by
  induction cells generalizing edge with
  | nil => exact False.elim ((ha.trans_le ha').not_ge (le_real h))
  | cons c cs ih =>
    simp only [wordChainOK, Bool.and_eq_true] at h
    have heq : real edge = real c.cell.lo := le_antisymm (le_real h.1.1.1) (le_real h.1.1.2)
    rcases le_or_gt a (real c.cell.hi) with hle | hlt
    · exact ⟨c, List.mem_cons_self .., heq ▸ ha, hle, h.1.2⟩
    · obtain ⟨d, hd, hdl, hdu, hdok⟩ := ih h.2 hlt
      exact ⟨d, List.mem_cons_of_mem _ hd, hdl, hdu, hdok⟩

private theorem stair_sum_shift (top₀ a : ℝ) (steps : List (ℝ × ℝ)) :
    (steps.map fun p => (top₀ - p.1 + a) * p.2).sum =
      (steps.map fun p => (top₀ - p.1) * p.2).sum + a * (steps.map Prod.snd).sum := by
  induction steps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A checked word cell bounds the row model throughout its interval. -/
theorem wordCell_cover {m q : ℕ} {p : Profile} {b : Branch} {c : WordCell}
    (hp : profileOK p = true) (hk : 2 ≤ p.index)
    (hok : wordCellOK m (halfBound q) p b c = true) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel p.index a (profileSmall p) (profileLarge p) (real b.cap) (real b.strip)
      mass)
    (hmix : ScalarMixedRows p.index m (halfBound q) a mass) :
    (∑ i ∈ Finset.range ⌊bandJoin p.index / a⌋₊, mass i) ≤ bandBaseline p.index := by
  obtain ⟨hP, hL, -⟩ := profileOK_sound hp
  simp only [wordCellOK, Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hrows, hwidth⟩, hlow⟩, hhigh⟩, hfrozen⟩, hword⟩, hclose⟩ := hok
  have hl₀ : 0 ≤ real c.cell.lo := BandsCoupled.real_nonneg _
  have hhighQ : c.cell.rows * c.cell.hi.val ≤ (top p.index).val := by
    simpa [NQ.val_nsmul] using (NQ.le_iff _ _).mp hhigh
  have hhighR : (c.cell.rows : ℝ) * real c.cell.hi ≤ bandJoin p.index := by
    rw [← real_top]
    unfold real
    exact_mod_cast hhighQ
  have hlowQ : c.cell.rows * c.cell.lo.val ≤ (top p.index).val :=
    (mul_le_mul_of_nonneg_left ((NQ.lt_iff _ _).mp hwidth).le (Nat.cast_nonneg _)).trans hhighQ
  have hlowR := le_real hlow
  simp only [real, NQ.val_divNat, Rat.cast_div] at hlowR
  push_cast at hlowR
  change real (top p.index) / ((c.cell.rows : ℝ) + 1) ≤ real c.cell.lo at hlowR
  rw [real_top] at hlowR
  set t := bandJoin p.index
  -- the row count is constant on the cell
  have hfloor : ⌊t / a⌋₊ = c.cell.rows := by
    have ht : 0 ≤ t := by unfold t bandJoin bandBaseline; positivity
    rw [Nat.floor_eq_iff (div_nonneg ht ha.le)]
    refine ⟨(le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)).trans
      hhighR), (div_lt_iff₀ ha).mpr ?_⟩
    have h := (div_lt_iff₀ (by positivity)).mp (hlowR.trans_lt hlo)
    linarith only [h, mul_comm a ((c.cell.rows : ℝ) + 1)]
  obtain ⟨hcoeff, hsm, hlg, htl⟩ := frozenOK_sound hfrozen
  have hM : 0 < ⌊t / a⌋₊ := hfloor ▸ hrows
  -- each nonterminal row is below its frozen density
  have hrow (i : ℕ) (hi : i + 1 < c.cell.rows) :
      mass i ≤ a * real (frozenDensity p b.cap c.cell.lo i) := by
    have hiR : (i : ℝ) * real c.cell.lo ≤ t := by
      have : (i : ℝ) ≤ c.cell.rows := by exact_mod_cast (show i ≤ c.cell.rows by omega)
      nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.cell.rows)]
    rw [real_frozenDensity hiR]
    exact mass_le_frozenDensity hl₀ ha hlo.le hP hL hm (by rw [hfloor]; exact hi)
  have hsumv : ∑ i ∈ Finset.range (c.cell.rows - 1),
      real (frozenDensity p b.cap c.cell.lo i) = real c.cell.coeff := by
    rw [← hcoeff]
    unfold scalarCellCoeff
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hiR : (i : ℝ) * real c.cell.lo ≤ t := by
      have : (i : ℝ) ≤ c.cell.rows := by exact_mod_cast (show i ≤ c.cell.rows by omega)
      nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.cell.rows)]
    exact real_frozenDensity hiR
  -- the nonterminal rows are below the coefficient of the cell
  have hbefore : ∑ i ∈ Finset.range (⌊t / a⌋₊ - 1), mass i ≤
      a * real (wordCoeff p b.cap c.cell c.word) := by
    rw [hfloor]
    cases hw : c.word with
    | nil =>
      rw [wordCoeff, ← hsumv, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hrow i (by have := Finset.mem_range.mp hi; omega)
    | cons w ws =>
      rw [hw] at hword
      simp only [wordLE, Bool.and_eq_true, Nat.blt_eq] at hword
      obtain ⟨⟨⟨⟨⟨⟨h12, h2M⟩, hr⟩, hu⟩, hbud⟩, hord⟩, htail⟩ := hword
      -- the word is within its budget at every scale of the cell
      have hbudR : (w.r : ℝ) * (t - w.first * a) + w.u * (t - w.second * a) < 1 + a := by
        have h := real_lt_of_lt hbud
        simp only [BandsCoupled.real_add, BandsCoupled.real_nsmul, BandsCoupled.real_tsub,
          real_top] at h
        have h₁ : (w.r : ℝ) * (t - w.first * a) ≤
            w.r * max (t - w.first * real c.cell.lo) 0 :=
          mul_le_mul_of_nonneg_left ((sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le
            (Nat.cast_nonneg _)) t).trans (le_max_left _ _)) (Nat.cast_nonneg _)
        have h₂ : (w.u : ℝ) * (t - w.second * a) ≤
            w.u * max (t - w.second * real c.cell.lo) 0 :=
          mul_le_mul_of_nonneg_left ((sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le
            (Nat.cast_nonneg _)) t).trans (le_max_left _ _)) (Nat.cast_nonneg _)
        have h₃ : real (NQ.ofNat 1) = 1 := by simp [real, NQ.val_ofNat]
        rw [h₃] at h
        linarith
      obtain ⟨d, j, j', hd, hdm, hj, hjd, hj', hj'd, hrank, hX, hY, hhalf⟩ :=
        hmix w.first w.second w.r w.u h12 (by rw [hfloor]; exact h2M) hr hu hbudR
      have hgrid (i : ℕ) (hi : i + 1 < c.cell.rows) : mass i ≤
          a * (gridUp (frozenDensity p b.cap c.cell.lo i) : ℝ) / BandsCoupled.grid := by
        rw [mul_div_assoc]
        exact (hrow i hi).trans (mul_le_mul_of_nonneg_left (BandsCoupled.real_le_gridUp _)
          ha.le)
      have hcap (i : ℕ) (hi : i + 1 < c.cell.rows) (j₁ : ℕ) :
          mass i ≤ a * (Spec.scalar b.cap b.strip).dens d j₁ := by
        have hiR : (i : ℝ) * real c.cell.lo ≤ t := by
          have : (i : ℝ) ≤ c.cell.rows := by exact_mod_cast (show i ≤ c.cell.rows by omega)
          nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.cell.rows)]
        have h := hrow i hi
        rw [real_frozenDensity hiR] at h
        exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
      have hpair : mass w.first + mass w.second ≤ a * (w.bound : ℝ) / BandsCoupled.grid := by
        rcases lt_or_ge d mixedBound with hdo | hdo
        · exact BandsCoupled.word_enum (k := q) ha (hgrid _ (by omega)) (hgrid _ h2M)
            (hnn _) (hnn _) hr hu hj hj' hrank hX hY hd hdm hjd hj'd hhalf
            (fun j₁ _ _ => hcap _ (by omega) j₁) (fun j₂ _ _ => hcap _ h2M j₂) hdo hord
        · exact BandsCoupled.word_tail ha (hgrid _ (by omega)) (hgrid _ h2M) (hnn _) (hnn _)
            hr hu hj hj' hrank hX hY hdo htail
      have hsplit := sum_le_of_pair (M := c.cell.rows - 1) (f := mass)
        (g := fun i => a * real (frozenDensity p b.cap c.cell.lo i)) h12 (by omega)
        (fun i hi => hrow i (by omega)) hpair
      rw [← Finset.mul_sum, hsumv] at hsplit
      refine hsplit.trans ?_
      simp only [wordCoeff, BandsCoupled.real_add, BandsCoupled.real_tsub, BandsCoupled.real_gq]
      set v₁ := real (frozenDensity p b.cap c.cell.lo w.first)
      set v₂ := real (frozenDensity p b.cap c.cell.lo w.second)
      have h₁ := le_max_left (real c.cell.coeff - v₁) 0
      have h₂ := le_max_left (max (real c.cell.coeff - v₁) 0 - v₂) 0
      have h₃ := mul_le_mul_of_nonneg_left (show real c.cell.coeff - v₁ - v₂ ≤
        max (max (real c.cell.coeff - v₁) 0 - v₂) 0 by linarith) ha.le
      rw [mul_add, mul_div_assoc]
      linarith
  have hcl := closesLE_sound hlowQ hhighQ hclose
  rw [real_top, real_baseline, map_realCap_terminalCaps b.cap b.strip c.cell.small
    c.cell.large c.cell.tail _ _ _ hsm hlg htl] at hcl
  refine sum_scalarRows_le_of_bounds hk hl₀ ha hlo.le hhi hP hL hm hM hbefore ?_
  dsimp only
  rw [hfloor]
  exact hcl

/-- **Word branch.** A passing branch of word cells is a mixed scalar cover through its trim,
with the half condition below `halfBound q` in its words. -/
theorem wordBranch_cover {m q : ℕ} {p : Profile} {b : Branch} {cells : List WordCell}
    (hp : profileOK p = true) (hk : 2 ≤ p.index)
    (hok : wordBranchOK m (halfBound q) p b cells = true) :
    MixedScalarCover p.index m (halfBound q) (real b.trim) (profileSmall p) (profileLarge p)
      (real b.cap) (real b.strip) := by
  intro a mass ha haA hnn hm hmix
  simp only [wordBranchOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨_, _⟩, hinit⟩, htr⟩, hchain⟩ := hok
  have htrace := traceOK_sound hp htr
  rcases le_or_gt a (real b.start) with hsmall | hlarge
  · obtain ⟨bottom, steps, hb, hsteps, hI, hV, hdom⟩ := htrace.staircase
    have hstair := sum_scalarRows_le_stair ha hb htrace.largeFloor hm steps hsteps
      (hdom a ha hsmall)
    have hV₀ : 0 ≤ real b.variation := BandsCoupled.real_nonneg _
    rw [stair_sum_shift, ← add_assoc, hI, hV] at hstair
    have hinit' := real_lt_of_lt hinit
    rw [BandsCoupled.real_add, BandsCoupled.real_mul, real_baseline] at hinit'
    nlinarith [mul_le_mul_of_nonneg_right hsmall hV₀]
  obtain ⟨c, -, hlo, hhi, hok⟩ := wordChainOK_cover hchain hlarge haA
  exact wordCell_cover (q := q) hp hk hok ha hlo hhi hnn hm hmix

end Erdos361.Certificates.LowBandsResidual
