module

public import Erdos361.Certificates.BandsCoupled.RowSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coupled row model and the views of a branch

The model of a branch at spacing `a` lists the facts of every sampled row in every layer
containing it. A layer adds the half index `2k-1` below the low height and the chosen anchor
alternative below an anchor height. A view is realized when its tables were checked for
the top and for the chosen anchor alternative at its height. A realized view then bounds
every row by its grid value at any arity below the row's and any height above it.
-/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open BandsScalar (top frozenArity real le_real real_top frozenArity_eq)

/-- The half indices of a layer: the top's, and `2k-1` in the low layer. -/
def layerHalf (k : ℕ) (tp : Spec) (low : Bool) : List ℕ :=
  cond low (topHalf k tp ++ [Nat.sub (Nat.mul 2 k) 1]) (topHalf k tp)

/-- The projection bounds of a layer: the top, and the anchor alternative below its height. -/
def layerSpecs (tp : Spec) (alt : NQ → Spec) : Option NQ → List Spec
  | none => [tp]
  | some t₀ => [tp, alt t₀]

/-- The facts of a coupled branch at spacing `a` with top `tp` and anchor alternatives `alt`.
Every row satisfies the facts of each layer containing it, the terminal row also its strip
facts, and each pair of nonterminal rows in a strict mixed budget shares one own index. -/
structure CoupledModel (m k : ℕ) (tp : Spec) (alt : NQ → Spec) (a : ℝ) (mass : ℕ → ℝ) :
    Prop where
  /-- Row masses are nonnegative. -/
  nonneg : ∀ i, 0 ≤ mass i
  /-- The anchor alternative at each height is one of the checked alternatives. -/
  alt_mem : ∀ t₀ : NQ, 0 < t₀.num → t₀.le (top k) = true →
    alt t₀ ∈ anchorSpecs m (anchorArity t₀)
  /-- The facts of every row in every layer containing it. -/
  row : ∀ i, i < ⌊bandJoin k / a⌋₊ → ∀ (low : Bool) (anchor : Option NQ),
    (low = true → bandJoin k - i * a ≤ real (lowHeight k)) →
    (∀ t₀, anchor = some t₀ → t₀.le (top k) = true ∧ bandJoin k - i * a ≤ real t₀) →
    RowFacts m (halfBound k) (layerHalf k tp low) (layerSpecs tp alt anchor)
      (scalarArity a (bandJoin k - i * a)) a (mass i)
  /-- The strip facts of the terminal row in every layer containing it. -/
  last : 0 < ⌊bandJoin k / a⌋₊ → ∀ (low : Bool) (anchor : Option NQ),
    (low = true → bandJoin k - (⌊bandJoin k / a⌋₊ - 1 : ℕ) * a ≤ real (lowHeight k)) →
    (∀ t₀, anchor = some t₀ → t₀.le (top k) = true ∧
      bandJoin k - (⌊bandJoin k / a⌋₊ - 1 : ℕ) * a ≤ real t₀) →
    LastFacts m (halfBound k) (layerHalf k tp low) (layerSpecs tp alt anchor)
      (scalarArity a (bandJoin k - (⌊bandJoin k / a⌋₊ - 1 : ℕ) * a)) a
      (bandJoin k - ⌊bandJoin k / a⌋₊ * a) (mass (⌊bandJoin k / a⌋₊ - 1))
  /-- Two nonterminal rows in a strict mixed budget share an own index. -/
  mixed : ∀ i₁ i₂ r u : ℕ, i₁ < i₂ → i₂ + 1 < ⌊bandJoin k / a⌋₊ → 0 < r → 0 < u →
    (r : ℝ) * (bandJoin k - i₁ * a) + u * (bandJoin k - i₂ * a) < 1 + a →
    ∃ d j j' : ℕ, 0 < d ∧ ¬ d ∣ m ∧ 1 ≤ j ∧ j ≤ d ∧ 1 ≤ j' ∧ j' ≤ d ∧
      r * (j - 1) + u * (j' - 1) + 2 ≤ d ∧
      (d : ℝ) * mass i₁ ≤ a * j ∧ (d : ℝ) * mass i₂ ≤ a * j' ∧
      (d < halfBound k → 2 * (d : ℝ) * mass i₁ ≤ a * j ∧ 2 * (d : ℝ) * mass i₂ ≤ a * j') ∧
      (∀ j₁, j ≤ j₁ → j₁ ≤ d → mass i₁ ≤ a * tp.dens d j₁) ∧
      (∀ j₂, j' ≤ j₂ → j₂ ≤ d → mass i₂ ≤ a * tp.dens d j₂)

/-- A view whose plain tables were checked for the top and, unless its height is zero,
whose height is at most the top and whose anchored tables were checked for the chosen
anchor alternative at its height. -/
def Realized (m k : ℕ) (tp : Spec) (alt : NQ → Spec) (v : View) : Prop :=
  layeredOK m (halfBound k) k (topHalf k tp) [tp] k v.plain = true ∧
    v.plainCaps = capsUp [tp] ∧
    (v.height.num = 0 ∨ ∃ hmin, 0 < hmin ∧ v.height.le (top k) = true ∧
      layeredOK m (halfBound k) k (topHalf k tp) [tp, alt v.height] hmin v.anch = true ∧
      v.anchCaps = capsUp [tp, alt v.height])

/-- `Nat.max` is `max`. -/
theorem natMax_eq (a b : ℕ) : Nat.max a b = max a b := rfl

/-- `Nat.min` is `min`. -/
theorem natMin_eq (a b : ℕ) : Nat.min a b = min a b := rfl

/-- Truncated subtraction of literals. -/
theorem real_tsub (x y : NQ) : real (x.tsub y) = max (real x - real y) 0 := by
  simp only [BandsScalar.real, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]

/-- Multiples of literals. -/
theorem real_nsmul (n : ℕ) (x : NQ) : real (NQ.nsmul n x) = n * real x := by
  simp only [BandsScalar.real, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast]

/-- Minima of literals. -/
theorem real_min (x y : NQ) : real (x.min y) = min (real x) (real y) := by
  simp only [BandsScalar.real, NQ.val_min, Rat.cast_min]

/-- Maxima of literals. -/
theorem real_max (x y : NQ) : real (x.max y) = max (real x) (real y) := by
  simp only [BandsScalar.real, NQ.val_max, Rat.cast_max]

/-- Products of literals. -/
theorem real_mul (x y : NQ) : real (x.mul y) = real x * real y := by
  simp only [BandsScalar.real, NQ.val_mul, Rat.cast_mul]

/-- Sums of literals. -/
theorem real_add (x y : NQ) : real (x.add y) = real x + real y := by
  simp only [BandsScalar.real, NQ.val_add, Rat.cast_add]

/-- The low height is zero outside bands 10 and 12. -/
theorem real_lowHeight_of_false {k : ℕ} (hb : (Nat.beq k 10 || Nat.beq k 12) = false) :
    real (lowHeight k) = 0 := by
  have e : lowHeight k = NQ.ofNat 0 := by simp only [lowHeight, hb, Bool.cond_false]
  rw [e, real_eq]
  simp [NQ.ofNat]

/-- A sampled row has positive height. -/
theorem rowHeight_pos {k : ℕ} {a : ℝ} (ha : 0 < a) {i : ℕ} (hi : i < ⌊bandJoin k / a⌋₊) :
    0 < bandJoin k - i * a := by
  have hs : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have h₁ : ((i + 1 : ℕ) : ℝ) ≤ bandJoin k / a :=
    (Nat.le_floor_iff (div_nonneg hs ha.le)).mp (Nat.succ_le_of_lt hi)
  have h₂ : ((i : ℝ) + 1) * a ≤ bandJoin k := by
    rw [le_div_iff₀ ha] at h₁
    push_cast at h₁
    exact h₁
  nlinarith

/-- The sampled rows lie below the join. -/
theorem rowCount_mul_le {k : ℕ} {a : ℝ} (ha : 0 < a) :
    (⌊bandJoin k / a⌋₊ : ℝ) * a ≤ bandJoin k := by
  have hs : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  exact (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs ha.le))

/-- At heights below the join the arity is at least one less than the band index. -/
theorem pred_le_scalarArity {k : ℕ} (hk : 1 ≤ k) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t)
    (htk : t ≤ bandJoin k) : k - 1 ≤ scalarArity l t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : t * k ≤ 1 := (le_div_iff₀ hk').mp (htk.trans (bandJoin_mem hk).2)
  have h₂ : (k : ℝ) ≤ (1 + l) / t := by
    rw [le_div_iff₀ ht]
    linarith
  have h₃ : k ≤ ⌈(1 + l) / t⌉₊ := by exact_mod_cast h₂.trans (Nat.le_ceil _)
  unfold scalarArity
  omega

/-- The tables chosen by a realized view at height `τ` are checked for a layer containing
every row below `τ`, and its caps are the caps of that layer. -/
theorem pick_sound {m k : ℕ} (hk : 1 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {t : ℝ} (ht : 0 < t) {τ : NQ} (hτ : t ≤ real τ) :
    ∃ (low : Bool) (anchor : Option NQ) (hmin : ℕ), 0 < hmin ∧
      (low = true → t ≤ real (lowHeight k)) ∧
      (∀ t₀, anchor = some t₀ → t₀.le (top k) = true ∧ t ≤ real t₀) ∧
      tableOK m (halfBound k) (layerHalf k tp low) (layerSpecs tp alt anchor) hmin
        (v.pick (lowHeight k) τ).1 = true ∧
      (v.pick (lowHeight k) τ).2 = capsUp (layerSpecs tp alt anchor) := by
  obtain ⟨hplain, hpc, hanch⟩ := hv
  have hlow : τ.le (lowHeight k) = true → t ≤ real (lowHeight k) :=
    fun h => hτ.trans (le_real h)
  have hlowk : τ.le (lowHeight k) = true → (Nat.beq k 10 || Nat.beq k 12) = true := by
    intro h
    cases hb : (Nat.beq k 10 || Nat.beq k 12)
    · have h₁ := hlow h
      rw [real_lowHeight_of_false hb] at h₁
      linarith
    · rfl
  have layered {specs : List Spec} {hmin : ℕ} {L : Layered}
      (hL : layeredOK m (halfBound k) k (topHalf k tp) specs hmin L = true) (hmin0 : 0 < hmin) :
      ∃ hmin', 0 < hmin' ∧ tableOK m (halfBound k) (layerHalf k tp (τ.le (lowHeight k))) specs
        hmin' (cond (τ.le (lowHeight k)) L.below L.above) = true := by
    simp only [layeredOK, Bool.and_eq_true] at hL
    cases hl : τ.le (lowHeight k)
    · exact ⟨hmin, hmin0, hL.1⟩
    · have hb := hlowk hl
      rw [hb] at hL
      simp only [Bool.not_true, Bool.false_or] at hL
      exact ⟨_, lt_of_lt_of_le hmin0 (le_max_left _ _), hL.2⟩
  cases hA : τ.le v.height
  · have e : v.pick (lowHeight k) τ =
        (cond (τ.le (lowHeight k)) v.plain.below v.plain.above, v.plainCaps) := by
      simp only [View.pick, hA, Bool.cond_false]
    obtain ⟨hmin', h0, htab⟩ := layered hplain (by omega)
    refine ⟨τ.le (lowHeight k), none, hmin', h0, hlow, fun t₀ h => (by cases h), ?_, ?_⟩
    · rw [e]; exact htab
    · rw [e]; exact hpc
  · have hh : t ≤ real v.height := hτ.trans (le_real hA)
    rcases hanch with h0 | ⟨hmin, hmin0, htop, hL, hac⟩
    · have hz : real v.height = 0 := by rw [real_eq, h0]; simp
      linarith
    have e : v.pick (lowHeight k) τ =
        (cond (τ.le (lowHeight k)) v.anch.below v.anch.above, v.anchCaps) := by
      simp only [View.pick, hA, Bool.cond_true]
    obtain ⟨hmin', h0, htab⟩ := layered hL hmin0
    refine ⟨τ.le (lowHeight k), some v.height, hmin', h0, hlow,
      fun t₀ h => (by cases h; exact ⟨htop, hh⟩), ?_, ?_⟩
    · rw [e]; exact htab
    · rw [e]; exact hac

/-- A realized view bounds a sampled row by its grid value at any arity below the row's and
any height above it. -/
theorem view_row {m k : ℕ} (hk : 1 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {i : ℕ}
    (hi : i < ⌊bandJoin k / a⌋₊) {τ : NQ} (hτ : bandJoin k - i * a ≤ real τ) {h' : ℕ}
    (hh' : h' ≤ scalarArity a (bandJoin k - i * a)) (h'0 : 0 < h') :
    mass i ≤ a * (rowNum (tableAt (v.pick (lowHeight k) τ).1 h') h'
      (v.pick (lowHeight k) τ).2.1 : ℝ) / grid := by
  obtain ⟨low, anchor, hmin, hmin0, hlow, han, htab, hcaps⟩ :=
    pick_sound hk hv (rowHeight_pos ha hi) hτ
  rw [hcaps]
  exact row_le_rowNum htab hmin0 hh' h'0 ha.le (hmodel.row i hi low anchor hlow han)

/-- The frozen arity at the left end of a cell is positive and below the row's arity. -/
theorem frozenArity_le {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) {l : NQ} (hl : real l ≤ a)
    {i : ℕ} (hi : i < ⌊bandJoin k / a⌋₊) :
    0 < frozenArity (top k) l i ∧
      frozenArity (top k) l i ≤ scalarArity a (bandJoin k - i * a) := by
  have hpos := rowHeight_pos ha hi
  have hl0 := real_nonneg l
  have hil : (i : ℝ) * real l ≤ (i : ℝ) * a := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg i)
  have hil' : (i : ℝ) * real l ≤ real (top k) := by rw [real_top]; linarith
  rw [frozenArity_eq hil', real_top]
  refine ⟨?_, scalarArity_mono hl0 hl hpos (by linarith)⟩
  have := pred_le_scalarArity (by omega : 1 ≤ k) hl0 (by linarith : 0 < bandJoin k - i * real l)
    (by nlinarith)
  omega

/-- The grid value of a nonterminal row at the left end of a cell bounds its mass. -/
theorem rowValue_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {l : NQ} (hl : real l ≤ a)
    {i : ℕ} (hi : i < ⌊bandJoin k / a⌋₊) :
    mass i ≤ a * (rowValue v (lowHeight k) (top k) l i : ℝ) / grid := by
  obtain ⟨h0, hle⟩ := frozenArity_le hk ha hl hi
  have hτ : bandJoin k - i * a ≤ real ((top k).tsub (NQ.nsmul i l)) := by
    rw [real_tsub, real_nsmul, real_top]
    have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) i)
    exact le_max_of_le_left (by linarith)
  exact view_row (by omega) hv hmodel ha hi hτ hle h0

end Erdos361.Certificates.BandsCoupled
