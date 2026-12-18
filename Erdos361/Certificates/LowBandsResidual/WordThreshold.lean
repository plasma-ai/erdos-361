module

public import Erdos361.Certificates.LowBandsResidual.CellSound
public import Erdos361.Certificates.BandsCoupled.CellSound
import Erdos361.Certificates.BandsCoupled.RowSound
import Erdos361.Certificates.BandsCoupled.ViewSound
import Erdos361.Certificates.BandsScalar.ProfileSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed words with a prescribed sparsity threshold -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open Erdos361

/-- A mixed word at an enumerated own index bounds its two rows by its pair bound. -/
theorem word_enum_of_threshold {m J : ℕ} {tp : Spec} {a : ℝ} (ha : 0 < a) {w : Word} {R₁ R₂ : ℕ} {X Y : ℝ}
    (hR₁ : X ≤ a * (R₁ : ℝ) / grid) (hR₂ : Y ≤ a * (R₂ : ℝ) / grid) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hr : 0 < w.r) (hu : 0 < w.u) {d j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : w.r * (j - 1) + w.u * (j' - 1) + 2 ≤ d) (hX : (d : ℝ) * X ≤ a * j)
    (hY : (d : ℝ) * Y ≤ a * j') (hd : 0 < d) (hdm : ¬ d ∣ m)
    (hjd : j ≤ d) (hj'd : j' ≤ d)
    (hhalf : d < J → 2 * (d : ℝ) * X ≤ a * j ∧ 2 * (d : ℝ) * Y ≤ a * j')
    (htp₁ : ∀ j₁, j ≤ j₁ → j₁ ≤ d → X ≤ a * tp.dens d j₁)
    (htp₂ : ∀ j₂, j' ≤ j₂ → j₂ ≤ d → Y ≤ a * tp.dens d j₂)
    (hdo : d < mixedBound)
    (hord : allFrom (mixedOrderOK m J tp w R₁ R₂) (mixedBound - 2) 2 = true) :
    X + Y ≤ a * (w.bound : ℝ) / grid := by
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have h2 := two_le_of_not_dvd hd hdm
  have hm := allFrom_sound hord d h2 (by
    show d < 2 + (mixedBound - 2)
    unfold mixedBound at hdo ⊢
    omega)
  simp only [mixedOrderOK, beq_mod_false hdm, Bool.false_or, List.all_eq_true,
    List.mem_range] at hm
  have hjr : (j - 1) * w.r ≤ d - 2 := by
    have : w.r * (j - 1) ≤ d - 2 := by omega
    rw [Nat.mul_comm]; exact this
  have hmem : j - 1 < Nat.succ ((d - 2) / w.r) :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hr).mpr hjr)
  have hbody := hm (j - 1) hmem
  have hble : Nat.ble (Nat.succ (j - 1)) d = true := by rw [Nat.ble_eq]; omega
  simp only [hble, Bool.not_true, Bool.false_or, Nat.ble_eq, Nat.add_eq] at hbody
  have hsj : Nat.succ (j - 1) = j := by omega
  rw [hsj] at hbody
  set j₂ := Nat.min (Nat.succ (Nat.div (Nat.sub (Nat.sub d 2) (Nat.mul w.r (j - 1))) w.u)) d
  have hj₂ : j' ≤ j₂ := by
    have h₁ : (j' - 1) * w.u ≤ d - 2 - w.r * (j - 1) := by
      have : w.u * (j' - 1) ≤ d - 2 - w.r * (j - 1) := by omega
      rw [Nat.mul_comm]; exact this
    have h₂ := (Nat.le_div_iff_mul_le hu).mpr h₁
    show j' ≤ min (Nat.succ ((d - 2 - w.r * (j - 1)) / w.u)) d
    exact le_min (by omega) hj'd
  -- each row is below its enumerated mixed density
  have mixed_le {X : ℝ} {i : ℕ} (hX0 : 0 ≤ X) (hown : (d : ℝ) * X ≤ a * i)
      (hhalf : d < J → 2 * (d : ℝ) * X ≤ a * i) (htp : X ≤ a * tp.dens d i) :
      X ≤ a * (mixedDens J tp d i : ℝ) / grid := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    unfold mixedDens
    rw [natMin_eq, Nat.cast_min, mul_min_of_nonneg _ _ ha.le, ← min_div_div_right hg.le]
    refine le_min ?_ ?_
    · rw [mul_div_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_ceilDiv_grid _ _) ha.le)
      cases hb : Nat.blt d J
      · simp only [Bool.cond_false]
        rw [mul_div_assoc', le_div_iff₀ hd']
        linarith
      · have hlt : d < J := by rw [← Nat.blt_eq]; exact hb
        simp only [Bool.cond_true, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith [hhalf hlt]
    · rw [mul_div_assoc]
      refine htp.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
      cases tp with
      | scalar c s => exact real_le_gridUp c
      | fixed d₀ j₀ => exact div_le_ceilDiv_grid _ _
  have h₁ : X ≤ a * (Nat.min (mixedDens J tp d j) R₁ : ℝ) / grid := by
    rw [natMin_eq, Nat.cast_min, mul_min_of_nonneg _ _ ha.le, ← min_div_div_right hg.le]
    exact le_min (mixed_le hX0 hX (fun h => (hhalf h).1) (htp₁ j le_rfl hjd)) hR₁
  have h₂ : Y ≤ a * (Nat.min (mixedDens J tp d j₂) R₂ : ℝ) / grid := by
    rw [natMin_eq, Nat.cast_min, mul_min_of_nonneg _ _ ha.le, ← min_div_div_right hg.le]
    have hj₂' : (j' : ℝ) ≤ j₂ := by exact_mod_cast hj₂
    refine le_min (mixed_le hY0 (hY.trans (mul_le_mul_of_nonneg_left hj₂' ha.le))
      (fun h => (hhalf h).2.trans (mul_le_mul_of_nonneg_left hj₂' ha.le))
      (htp₂ j₂ hj₂ (Nat.min_le_right _ _))) hR₂
  have hsum : ((Nat.min (mixedDens J tp d j) R₁ : ℕ) : ℝ) +
      ((Nat.min (mixedDens J tp d j₂) R₂ : ℕ) : ℝ) ≤ w.bound := by
    exact_mod_cast hbody
  have h₃ : a * ((Nat.min (mixedDens J tp d j) R₁ : ℕ) : ℝ) / grid +
      a * ((Nat.min (mixedDens J tp d j₂) R₂ : ℕ) : ℝ) / grid ≤
      a * (w.bound : ℝ) / grid := by
    rw [← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ha.le) hg.le
  linarith

end Erdos361.Certificates.BandsCoupled

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar
open Erdos361.Certificates.BandsCoupled (Word Spec gq gridUp mixedBound)

private theorem real_lt_of_lt {p q : NQ} (h : p.lt q = true) : real p < real q := by
  unfold real
  exact_mod_cast (NQ.lt_iff p q).mp h

private theorem map_realCap_terminalCaps (cap strip small large tail : NQ) (P L : ℕ → ℝ)
    (h : ℕ) (hp : P h = real small) (hq : L h = real large) (hr : 1 / (h : ℝ) = real tail) :
    (terminalCaps cap strip small large tail).map (List.map realCap) =
      scalarCellCaps P L (real cap) (real strip) h := by
  simp [terminalCaps, realCap, scalarCellCaps, hp, hq, hr, real, NQ.val_ofNat, NQ.val_divNat]

/-- A checked word cell bounds the row model throughout its interval. -/
theorem wordCell_cover_of_threshold {m J : ℕ} {p : Profile} {b : Branch} {c : WordCell}
    (hp : profileOK p = true) (hk : 2 ≤ p.index)
    (hok : wordCellOK m J p b c = true) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel p.index a (profileSmall p) (profileLarge p) (real b.cap) (real b.strip)
      mass)
    (hmix : ScalarMixedRows p.index m J a mass) :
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
        · exact BandsCoupled.word_enum_of_threshold (J := J) ha (hgrid _ (by omega)) (hgrid _ h2M)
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

end Erdos361.Certificates.LowBandsResidual
