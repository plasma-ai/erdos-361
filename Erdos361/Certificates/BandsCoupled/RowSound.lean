module

public import Erdos361.Certificates.BandsCoupled.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row facts of the coupled checker and the rank tables

A row of the coupled model has a mass `X`, an arity `h` and a spacing `a`. Its facts are the
density one, the caps of the projections that apply to it, and an admissible own index
with its Kneser bound. Below the own bound the facts give the own and joint densities for
every larger class count. A checked rank table turns these facts into the grid value of
the plateau containing any arity at most `h`.
-/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open BandsScalar (real le_real)

/-- The real density bound of a projection on a row of own index `d` with `j` classes. -/
noncomputable def Spec.dens : Spec → ℕ → ℕ → ℝ
  | .scalar c _, _, _ => real c
  | .fixed d₀ j₀, d, j => (jointNum d₀ j₀ d j : ℝ) / (Nat.mul d₀ d : ℕ)

/-- The real strip bound of a projection on the terminal row. -/
noncomputable def Spec.stripDens : Spec → ℕ → ℕ → ℝ
  | .scalar _ s, _, _ => real s
  | .fixed d₀ j₀, d, j => (jointNum d₀ j₀ d j : ℝ) / (Nat.mul d₀ d : ℕ)

/-- The own density of `j` classes modulo `d`, halved under a half condition. -/
noncomputable def ownDens (J : ℕ) (half : List ℕ) (d j : ℕ) : ℝ :=
  (j : ℝ) / (cond (halfAt J half d) (Nat.mul 2 d) d : ℕ)

/-- The facts of one row of mass `X` and arity `h` at spacing `a`: the density one, the caps
of the projections `specs`, and an admissible own index `d` with a Kneser bound on its
class count `j`. Below `ownBound` they give the own and joint densities for every larger
class count; above it they give the reciprocal tail. -/
def RowFacts (m J : ℕ) (half : List ℕ) (specs : List Spec) (h : ℕ) (a X : ℝ) : Prop :=
  X ≤ a ∧ (∀ sp ∈ specs, X ≤ a * real sp.cap) ∧
    ∃ d j : ℕ, 0 < d ∧ ¬ d ∣ m ∧ j ≤ d ∧ h * (j - 1) + 2 ≤ d ∧
      (d < ownBound → ∀ j', j ≤ j' → j' ≤ d →
        X ≤ a * ownDens J half d j' ∧ ∀ sp ∈ specs, X ≤ a * sp.dens d j') ∧
      (ownBound ≤ d → X ≤ a * (1 / (h : ℝ) + 1 / (ownBound : ℝ)))

/-- The facts of the terminal row of mass `X` with strip width `w`: the site bound, the strip
caps, and an own index with both its density and strip bounds. -/
def LastFacts (m J : ℕ) (half : List ℕ) (specs : List Spec) (h : ℕ) (a w X : ℝ) : Prop :=
  X ≤ w ∧ (∀ sp ∈ specs, X ≤ w * real sp.strip) ∧
    ∃ d j : ℕ, 0 < d ∧ ¬ d ∣ m ∧ j ≤ d ∧ h * (j - 1) + 2 ≤ d ∧
      (d < ownBound → ∀ j', j ≤ j' → j' ≤ d →
        (X ≤ a * ownDens J half d j' ∧ ∀ sp ∈ specs, X ≤ a * sp.dens d j') ∧
        X ≤ w * ((j' : ℝ) / d) ∧ ∀ sp ∈ specs, X ≤ w * sp.stripDens d j') ∧
      (ownBound ≤ d →
        X ≤ w * (1 / (h : ℝ) + 1 / (ownBound : ℝ)) ∨ X ≤ a * (1 / (h : ℝ)))

/-- `cond` is an `if` on the Boolean. -/
theorem cond_ite {α : Sort*} (b : Bool) (x y : α) : cond b x y = if b = true then x else y := by
  cases b <;> rfl

/-- A failed strict comparison is a reverse comparison. -/
theorem le_of_blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hc
  have h₁ : Nat.blt a b = true := by rw [Nat.blt_eq]; omega
  rw [h₁] at h
  cases h

/-- The grid is positive. -/
theorem grid_pos : 0 < grid := by unfold grid; norm_num

/-- The real value of a literal is its numerator over its denominator. -/
theorem real_eq (q : NQ) : real q = (q.num : ℝ) / q.den := by
  simp only [BandsScalar.real, NQ.val, Rat.cast_div, Rat.cast_natCast]

/-- Literals are nonnegative. -/
theorem real_nonneg (q : NQ) : 0 ≤ real q := by
  rw [real_eq]
  positivity

/-- A strict literal comparison is a strict real comparison. -/
theorem lt_real {x y : NQ} (h : x.lt y = true) : real x < real y := by
  unfold BandsScalar.real
  exact_mod_cast (NQ.lt_iff _ _).mp h

/-- A grid numerator as a literal has value `v / grid`. -/
theorem real_gq (v : ℕ) : real (gq v) = (v : ℝ) / grid := by
  have hden : (gq v).den = grid := rfl
  rw [real_eq, hden]
  rfl

/-- Rounding up a quotient bounds it. -/
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  show a ≤ (a + (b - 1)) / b * b
  have h₁ := Nat.div_add_mod (a + (b - 1)) b
  have h₂ := Nat.mod_lt (a + (b - 1)) hb
  rw [Nat.mul_comm]
  generalize b * ((a + (b - 1)) / b) = P at h₁ ⊢
  omega

/-- Rounding up a quotient bounds it in the reals, also for the zero divisor. -/
theorem div_le_ceilDiv (a b : ℕ) : (a : ℝ) / b ≤ ceilDiv a b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · rw [hb, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast le_ceilDiv_mul (a := a) hb

/-- A grid comparison by cross multiplication bounds the quotient. -/
theorem gridLE_real {num den v : ℕ} (h : gridLE num den v = true) :
    (num : ℝ) / den ≤ (v : ℝ) / grid := by
  simp only [gridLE, Nat.ble_eq, Nat.mul_eq] at h
  rcases Nat.eq_zero_or_pos den with hd | hd
  · rw [hd, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast grid_pos)]
    exact_mod_cast h

/-- Rounding a quotient up to the grid bounds it. -/
theorem div_le_ceilDiv_grid (a b : ℕ) :
    (a : ℝ) / b ≤ (ceilDiv (Nat.mul a grid) b : ℝ) / grid := by
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have h := div_le_ceilDiv (Nat.mul a grid) b
  rw [le_div_iff₀ hg]
  calc (a : ℝ) / b * grid = ((Nat.mul a grid : ℕ) : ℝ) / b := by
        rw [Nat.mul_eq, Nat.cast_mul]
        ring
    _ ≤ _ := h

/-- Rounding a literal up to the grid bounds it. -/
theorem real_le_gridUp (q : NQ) : real q ≤ (gridUp q : ℝ) / grid := by
  rw [real_eq]
  exact div_le_ceilDiv_grid q.num q.den

/-- The grid tail bounds the reciprocal tail. -/
theorem tail_le_tailNum {h : ℕ} (hh : 0 < h) :
    1 / (h : ℝ) + 1 / (ownBound : ℝ) ≤ (tailNum h : ℝ) / grid := by
  have h₁ := div_le_ceilDiv_grid (Nat.add ownBound h) (Nat.mul ownBound h)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < ownBound := by unfold ownBound; norm_num
  have heq : 1 / (h : ℝ) + 1 / (ownBound : ℝ) =
      ((Nat.add ownBound h : ℕ) : ℝ) / (Nat.mul ownBound h : ℕ) := by
    rw [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hc : Nat.mul (Nat.add ownBound h) grid = Nat.mul grid (Nat.add ownBound h) :=
    Nat.mul_comm _ _
  rw [heq]
  refine h₁.trans_eq ?_
  unfold tailNum
  rw [hc]

/-- The grid reciprocal bounds the reciprocal. -/
theorem recip_le_grid (h : ℕ) : 1 / (h : ℝ) ≤ (ceilDiv grid h : ℝ) / grid := by
  have h₁ := div_le_ceilDiv_grid 1 h
  have hc : Nat.mul 1 grid = grid := Nat.one_mul grid
  rw [hc, Nat.cast_one] at h₁
  exact h₁

/-- A passing density comparison bounds the real density of a projection. -/
theorem densLE_real {sp : Spec} {d j v : ℕ} (h : Spec.densLE d j v sp = true) :
    sp.dens d j ≤ (v : ℝ) / grid := by
  cases sp with
  | scalar c s => rw [Spec.dens, real_eq]; exact gridLE_real h
  | fixed d₀ j₀ => exact gridLE_real h

/-- A passing strip comparison bounds the real strip of a projection. -/
theorem stripLE_real {sp : Spec} {d j v : ℕ} (h : Spec.stripLE d j v sp = true) :
    sp.stripDens d j ≤ (v : ℝ) / grid := by
  cases sp with
  | scalar c s => rw [Spec.stripDens, real_eq]; exact gridLE_real h
  | fixed d₀ j₀ => exact gridLE_real h

/-- The test of `allFrom` holds at every integer of its range. -/
theorem allFrom_sound {f : ℕ → Bool} :
    ∀ {n d₀ : ℕ}, allFrom f n d₀ = true →
      ∀ d, d₀ ≤ d → d < d₀ + n → f d = true
  | 0, _, _, _, h₁, h₂ => by omega
  | n + 1, d₀, h, d, h₁, h₂ => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h₁ with rfl | h₁
    · exact h.1
    · exact allFrom_sound h.2 d h₁ (by omega)

/-- The Kneser bound at a larger arity keeps the class count below the class bound. -/
theorem le_classBound {s h d j : ℕ} (hs : 0 < s) (hsh : s ≤ h) (hjd : j ≤ d)
    (hr : h * (j - 1) + 2 ≤ d) : j ≤ classBound s d := by
  have h₀ : s * (j - 1) ≤ h * (j - 1) := Nat.mul_le_mul_right _ hsh
  have h₁ : (j - 1) * s ≤ d - 2 := by rw [Nat.mul_comm]; omega
  have h₂ := (Nat.le_div_iff_mul_le hs).mpr h₁
  show j ≤ min (Nat.succ ((d - 2) / s)) d
  exact le_min (by omega) hjd

/-- An admissible own index has a modulus residue other than zero. -/
theorem beq_mod_false {m d : ℕ} (hdm : ¬ d ∣ m) : Nat.beq (Nat.mod m d) 0 = false := by
  cases h : Nat.beq (Nat.mod m d) 0
  · rfl
  · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) hdm

/-- An admissible own index is at least two. -/
theorem two_le_of_not_dvd {m d : ℕ} (hd : 0 < d) (hdm : ¬ d ∣ m) : 2 ≤ d := by
  by_contra h
  have h₁ : d = 1 := by omega
  exact hdm (h₁ ▸ one_dvd m)

/-- One passing plateau bounds the own and joint densities and strips at its class bound. -/
theorem plateau_bounds {m J : ℕ} {half : List ℕ} {specs : List Spec} {p : Plateau}
    (hp : plateauOK m J half specs p = true) (hs : 0 < p.start) {h d j : ℕ}
    (hsh : p.start ≤ h) (hd : 0 < d) (hdm : ¬ d ∣ m) (hdo : d < ownBound) (hjd : j ≤ d)
    (hr : h * (j - 1) + 2 ≤ d) :
    j ≤ classBound p.start d ∧
      (ownDens J half d (classBound p.start d) ≤ (p.dens : ℝ) / grid ∨
        ∃ sp ∈ specs, sp.dens d (classBound p.start d) ≤ (p.dens : ℝ) / grid) ∧
      (((classBound p.start d : ℕ) : ℝ) / d ≤ (p.strip : ℝ) / grid ∨
        ∃ sp ∈ specs, sp.stripDens d (classBound p.start d) ≤ (p.strip : ℝ) / grid) := by
  have h2 := two_le_of_not_dvd hd hdm
  have hord := allFrom_sound hp d h2 (by
    show d < 2 + (ownBound - 2)
    unfold ownBound at hdo ⊢
    omega)
  simp only [orderOK, beq_mod_false hdm, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true] at hord
  obtain ⟨hden, hstr⟩ := hord
  refine ⟨le_classBound hs hsh hjd hr, ?_, ?_⟩
  · rcases hden with h₁ | ⟨sp, hsp, h₁⟩
    · exact Or.inl (gridLE_real h₁)
    · exact Or.inr ⟨sp, hsp, densLE_real h₁⟩
  · rcases hstr with h₁ | ⟨sp, hsp, h₁⟩
    · exact Or.inl (gridLE_real h₁)
    · exact Or.inr ⟨sp, hsp, stripLE_real h₁⟩

/-- The plateaus after a checked start pass and begin above it. -/
theorem lookup_sound {m J : ℕ} {half : List ℕ} {specs : List Spec} {h : ℕ} :
    ∀ (ps : List Plateau) (v : Plateau), laterOK m J half specs v.start ps = true →
      plateauOK m J half specs v = true → 0 < v.start → v.start ≤ h →
      plateauOK m J half specs (lookup v ps h) = true ∧ 0 < (lookup v ps h).start ∧
        (lookup v ps h).start ≤ h
  | [], v, _, hv, hs, hh => ⟨hv, hs, hh⟩
  | q :: qs, v, hl, hv, hs, hh => by
    simp only [laterOK, Bool.and_eq_true, Nat.blt_eq] at hl
    cases hb : Nat.blt h q.start
    · have hq := le_of_blt_false hb
      have e : lookup v (q :: qs) h = lookup q qs h := by simp only [lookup, hb, Bool.cond_false]
      rw [e]
      have h₁ := hl.1.1
      exact lookup_sound qs q hl.2 hl.1.2 (by omega) hq
    · have e : lookup v (q :: qs) h = v := by simp only [lookup, hb, Bool.cond_true]
      rw [e]
      exact ⟨hv, hs, hh⟩

/-- In a checked table, the plateau at an arity is either the default of value one or a
passing plateau starting at a positive arity no greater than it. -/
theorem tableAt_sound {m J : ℕ} {half : List ℕ} {specs : List Spec} {hmin : ℕ}
    {L : List Plateau} (hL : tableOK m J half specs hmin L = true) (hmin0 : 0 < hmin) (h : ℕ) :
    tableAt L h = ⟨0, grid, grid⟩ ∨
      (plateauOK m J half specs (tableAt L h) = true ∧ 0 < (tableAt L h).start ∧
        (tableAt L h).start ≤ h) := by
  rcases L with _ | ⟨p, ps⟩
  · simp [tableOK] at hL
  simp only [tableOK, Bool.and_eq_true, Nat.beq_eq] at hL
  cases hb : Nat.blt h p.start
  · have hp := le_of_blt_false hb
    have e : tableAt (p :: ps) h = lookup p ps h := by simp only [tableAt, hb, Bool.cond_false]
    rw [e]
    have h₁ := hL.1.1
    exact Or.inr (lookup_sound ps p hL.2 hL.1.2 (by omega) hp)
  · have e : tableAt (p :: ps) h = ⟨0, grid, grid⟩ := by
      simp only [tableAt, hb, Bool.cond_true]
    exact Or.inl e

/-- Each folded grid cap bounds a mass that is below every cap. -/
theorem le_foldl_caps {a X : ℝ} (ha : 0 ≤ a) (f : Spec → NQ) :
    ∀ (specs : List Spec) (c : ℕ), X ≤ a * (c : ℝ) / grid →
      (∀ sp ∈ specs, X ≤ a * real (f sp)) →
      X ≤ a * ((specs.foldl (fun c sp => Nat.min c (gridUp (f sp))) c : ℕ) : ℝ) / grid
  | [], _, hc, _ => hc
  | sp :: sps, c, hc, hs => by
    apply le_foldl_caps ha f sps _ _ (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hsp := (hs sp List.mem_cons_self).trans
      (mul_le_mul_of_nonneg_left (real_le_gridUp (f sp)) ha)
    show X ≤ a * ((min c (gridUp (f sp)) : ℕ) : ℝ) / grid
    rw [Nat.cast_min, mul_min_of_nonneg _ _ ha,
      ← min_div_div_right (by exact_mod_cast grid_pos.le)]
    exact le_min hc (by rw [mul_div_assoc]; exact hsp)

/-- The density cap of a list of projections bounds a row below each of them. -/
theorem le_capsUp_dens {specs : List Spec} {a X : ℝ} (ha : 0 ≤ a) (h₁ : X ≤ a)
    (h₂ : ∀ sp ∈ specs, X ≤ a * real sp.cap) : X ≤ a * ((capsUp specs).1 : ℝ) / grid :=
  le_foldl_caps ha Spec.cap specs grid
    (by rw [mul_div_assoc, div_self (by exact_mod_cast grid_pos.ne'), mul_one]; exact h₁) h₂

/-- The strip cap of a list of projections bounds a terminal row below each of them. -/
theorem le_capsUp_strip {specs : List Spec} {w X : ℝ} (hw : 0 ≤ w) (h₁ : X ≤ w)
    (h₂ : ∀ sp ∈ specs, X ≤ w * real sp.strip) :
    X ≤ w * ((capsUp specs).2 : ℝ) / grid :=
  le_foldl_caps hw Spec.strip specs grid
    (by rw [mul_div_assoc, div_self (by exact_mod_cast grid_pos.ne'), mul_one]; exact h₁) h₂

/-- A checked table bounds the row mass by its grid value at any arity below the row's. -/
theorem row_le_rowNum {m J hmin : ℕ} {half : List ℕ} {specs : List Spec} {L : List Plateau}
    (hL : tableOK m J half specs hmin L = true) (hmin0 : 0 < hmin) {h h' : ℕ} (hh' : h' ≤ h)
    (h'0 : 0 < h') {a X : ℝ} (ha : 0 ≤ a) (hf : RowFacts m J half specs h a X) :
    X ≤ a * (rowNum (tableAt L h') h' (capsUp specs).1 : ℝ) / grid := by
  obtain ⟨hX, hcaps, d, j, hd, hdm, hjd, hr, hsmall, hlarge⟩ := hf
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  have hmax (v : ℕ) (hv : X ≤ a * (v : ℝ) / grid) (hle : v ≤ rowNum (tableAt L h') h'
      (capsUp specs).1) : X ≤ a * (rowNum (tableAt L h') h' (capsUp specs).1 : ℝ) / grid := by
    refine hv.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hg.le) ha
  rcases Nat.lt_or_ge d ownBound with hdo | hdo
  · rcases tableAt_sound hL hmin0 h' with hdef | ⟨hp, hs, hsh⟩
    · apply hmax grid
      · rw [mul_div_assoc, div_self hg.ne', mul_one]; exact hX
      · rw [hdef]; exact Nat.le_max_left _ _
    · obtain ⟨hj, hden, _⟩ := plateau_bounds hp hs (hsh.trans hh') hd hdm hdo hjd hr
      obtain ⟨hown, hjoint⟩ := hsmall hdo _ hj (Nat.min_le_right _ _)
      apply hmax _ _ (Nat.le_max_left _ _)
      rw [mul_div_assoc]
      rcases hden with h₁ | ⟨sp, hsp, h₁⟩
      · exact hown.trans (mul_le_mul_of_nonneg_left h₁ ha)
      · exact (hjoint sp hsp).trans (mul_le_mul_of_nonneg_left h₁ ha)
  · have htail : X ≤ a * (tailNum h' : ℝ) / grid := by
      have h₁ : 1 / (h : ℝ) ≤ 1 / (h' : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast h'0) (by exact_mod_cast hh')
      rw [mul_div_assoc]
      exact (hlarge hdo).trans (mul_le_mul_of_nonneg_left
        ((add_le_add h₁ le_rfl).trans (tail_le_tailNum h'0)) ha)
    have hcap := le_capsUp_dens ha hX hcaps
    apply hmax (min (tailNum h') (capsUp specs).1) _ (Nat.le_max_right _ _)
    rw [Nat.cast_min, mul_min_of_nonneg _ _ ha, ← min_div_div_right hg.le]
    exact le_min htail hcap

end Erdos361.Certificates.BandsCoupled
