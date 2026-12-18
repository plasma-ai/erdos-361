module

public import Erdos361.Certificates.BandsCoupled.CellSound
public import Erdos361.UpperBound.Outer.Bands.ScalarTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The initial staircase of the coupled checker

On the initial interval of spacings the checker bounds every row by the grid value of the
staircase piece containing its height. The pieces end at decreasing breakpoints below the
join, and the value of a piece is the table value at its upper end. The sum of the samples
of a staircase is at most its integral plus one spacing times its total jump.
-/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open BandsScalar (top baseline real le_real real_top real_baseline)

/-- The arity of a staircase piece is positive and below the arity of every row under it. -/
theorem pieceArity_le {τ : NQ} (hτ0 : 0 < real τ) (hτ1 : real τ ≤ 1) {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) (htτ : t ≤ real τ) :
    0 < NQ.floorNat ((NQ.ofNat 1).div τ) ∧
      NQ.floorNat ((NQ.ofNat 1).div τ) ≤ scalarArity a t := by
  have hτ' : (0 : ℚ) < τ.val := by
    have h : (0 : ℝ) < (τ.val : ℝ) := hτ0
    exact_mod_cast h
  have hτ1' : τ.val ≤ 1 := by
    have h : (τ.val : ℝ) ≤ 1 := hτ1
    exact_mod_cast h
  have hv : ((NQ.ofNat 1).div τ).val = 1 / τ.val := by
    rw [NQ.val_div, NQ.val_ofNat, Nat.cast_one]
  rw [NQ.floorNat_eq, hv]
  constructor
  · apply Nat.floor_pos.mpr
    rw [le_div_iff₀ hτ', one_mul]
    exact hτ1'
  · have h₁ : (⌊1 / τ.val⌋₊ : ℚ) ≤ 1 / τ.val := Nat.floor_le (by positivity)
    have h₂ : (⌊1 / τ.val⌋₊ : ℝ) ≤ 1 / real τ := by
      unfold real
      exact_mod_cast h₁
    have h₃ : 1 / real τ ≤ 1 / t := one_div_le_one_div_of_le ht htτ
    have h₄ : 1 / t < (1 + a) / t := div_lt_div_of_pos_right (by linarith) ht
    have h₅ : (1 + a) / t ≤ ⌈(1 + a) / t⌉₊ := Nat.le_ceil _
    have h₆ : ⌊1 / τ.val⌋₊ < ⌈(1 + a) / t⌉₊ := by
      exact_mod_cast (h₂.trans h₃).trans_lt (h₄.trans_le h₅)
    unfold scalarArity
    omega

/-- The value of a staircase piece bounds every row under its upper end. -/
theorem pieceValue_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {i : ℕ}
    (hi : i < ⌊bandJoin k / a⌋₊) {τ : NQ} (hτ : bandJoin k - i * a ≤ real τ)
    (hτ1 : real τ ≤ 1) :
    mass i ≤ a * (pieceValue v (lowHeight k) τ : ℝ) / grid := by
  have ht := rowHeight_pos ha hi
  obtain ⟨h0, hle⟩ := pieceArity_le (ht.trans_le hτ) hτ1 ha ht hτ
  exact view_row (by omega) hv hmodel ha hi hτ hle h0

/-- The real steps of a staircase walk from a piece of value `prev`. -/
noncomputable def stairSteps (v : View) (low : NQ) : ℕ → List NQ → List (ℝ × ℝ)
  | _, [] => []
  | prev, τ :: τs =>
    (real τ, ((Nat.sub prev (pieceValue v low τ) : ℕ) : ℝ) / grid) ::
      stairSteps v low (pieceValue v low τ) τs

/-- A staircase gains the jump of its first step to the right of its threshold. -/
theorem scalarStair_cons (base x y : ℝ) (ps : List (ℝ × ℝ)) (t : ℝ) :
    scalarStair base ((x, y) :: ps) t = scalarStair base ps t + if x < t then y else 0 := by
  simp only [scalarStair, List.map_cons, List.sum_cons]
  ring

/-- A passing staircase walk below `prevτ` gives a staircase that bounds every row under
`prevτ`, whose steps lie below `prevτ`, and whose weighted jumps are within the walk's
integral. -/
theorem stairWalk_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) :
    ∀ (τs : List NQ) (prevτ : NQ) (prev : ℕ),
      (stairWalk v (lowHeight k) (top k) prevτ prev τs).2.2 = true →
      real prevτ ≤ bandJoin k →
      (∀ i < ⌊bandJoin k / a⌋₊, bandJoin k - i * a ≤ real prevτ →
        mass i ≤ a * (prev : ℝ) / grid) →
      (stairWalk v (lowHeight k) (top k) prevτ prev τs).1 ≤ prev ∧
      (∀ p ∈ stairSteps v (lowHeight k) prev τs, p.1 < real prevτ ∧ 0 ≤ p.2) ∧
      (∀ t, real prevτ ≤ t →
        scalarStair (((stairWalk v (lowHeight k) (top k) prevτ prev τs).1 : ℝ) / grid)
          (stairSteps v (lowHeight k) prev τs) t = (prev : ℝ) / grid) ∧
      (∀ i < ⌊bandJoin k / a⌋₊, bandJoin k - i * a ≤ real prevτ →
        mass i ≤ a * scalarStair
          (((stairWalk v (lowHeight k) (top k) prevτ prev τs).1 : ℝ) / grid)
          (stairSteps v (lowHeight k) prev τs) (bandJoin k - i * a)) ∧
      ((stairSteps v (lowHeight k) prev τs).map fun p => (bandJoin k - p.1 + a) * p.2).sum ≤
        ((stairWalk v (lowHeight k) (top k) prevτ prev τs).2.1 : ℝ) / grid +
          a * ((prev : ℝ) - (stairWalk v (lowHeight k) (top k) prevτ prev τs).1) / grid
  | [], prevτ, prev, _, _, hP => by
    refine ⟨le_rfl, fun p hp => by simp [stairSteps] at hp, fun t _ => ?_, fun i hi ht => ?_, ?_⟩
    · simp [stairWalk, stairSteps, scalarStair]
    · simp only [stairWalk, stairSteps, scalarStair, List.map_nil, List.sum_nil, add_zero]
      rw [← mul_div_assoc]
      exact hP i hi ht
    · simp [stairWalk, stairSteps]
  | τ :: τs, prevτ, prev, hok, hτs, hP => by
    have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
    simp only [stairWalk, stairSteps]
    simp only [stairWalk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
    obtain ⟨⟨⟨hlt, hnum⟩, hw⟩, hok⟩ := hok
    set w := pieceValue v (lowHeight k) τ with hwdef
    have hτ := lt_real hlt
    have hτ0 : 0 < real τ := by
      rw [real_eq]
      have := NQ.den_pos τ
      positivity
    have hτ1 : real τ ≤ 1 := by
      have := (bandJoin_mem (by omega : 1 ≤ k)).2
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk'
      linarith
    have hP' : ∀ i < ⌊bandJoin k / a⌋₊, bandJoin k - i * a ≤ real τ →
        mass i ≤ a * (w : ℝ) / grid := fun i hi ht =>
      pieceValue_sound hk hv hmodel ha hi ht hτ1
    obtain ⟨hbot, hsteps, hflat, hrows, hsum⟩ :=
      stairWalk_sound hk hv hmodel ha τs τ w hok (by linarith) hP'
    set bot := (stairWalk v (lowHeight k) (top k) τ w τs).1
    have hjump : (((Nat.sub prev w : ℕ) : ℝ)) = (prev : ℝ) - w := by
      rw [Nat.sub_eq, Nat.cast_sub hw]
    refine ⟨hbot.trans hw, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hτ, by positivity⟩
      · exact ⟨(hsteps p hp).1.trans hτ, (hsteps p hp).2⟩
    · intro t ht
      rw [scalarStair_cons, hflat t (by linarith), ite_eq_left (by linarith), hjump]
      ring
    · intro i hi ht
      rw [scalarStair_cons]
      by_cases hiτ : real τ < bandJoin k - i * a
      · rw [hflat _ hiτ.le, ite_eq_left hiτ, hjump]
        have e : (w : ℝ) / grid + ((prev : ℝ) - w) / grid = (prev : ℝ) / grid := by ring
        rw [e, ← mul_div_assoc]
        exact hP i hi ht
      · rw [ite_eq_right hiτ, add_zero]
        exact hrows i hi (not_lt.mp hiτ)
    · simp only [List.map_cons, List.sum_cons, Nat.add_eq, Nat.cast_add, add_div]
      have hval : real (((top k).tsub τ).mul (gq (Nat.sub prev w))) =
          max (bandJoin k - real τ) 0 * (((prev : ℝ) - w) / grid) := by
        rw [real_mul, real_tsub, real_gq, real_top, Nat.sub_eq, Nat.cast_sub hw]
      have hup := real_le_gridUp (((top k).tsub τ).mul (gq (Nat.sub prev w)))
      rw [hval] at hup
      have hmax : bandJoin k - real τ ≤ max (bandJoin k - real τ) 0 := le_max_left _ _
      have hd : (0 : ℝ) ≤ ((prev : ℝ) - w) / grid := by
        have : (w : ℝ) ≤ prev := by exact_mod_cast hw
        exact div_nonneg (by linarith) hg.le
      have h₁ := mul_le_mul_of_nonneg_right hmax hd
      rw [hjump]
      have h₂ : (bandJoin k - real τ + a) * (((prev : ℝ) - w) / grid) =
          (bandJoin k - real τ) * (((prev : ℝ) - w) / grid) + a * ((prev : ℝ) - w) / grid := by
        ring
      have h₃ : a * ((prev : ℝ) - bot) / grid =
          a * ((prev : ℝ) - w) / grid + a * ((w : ℝ) - bot) / grid := by
        ring
      linarith

/-- A passing staircase bounds the rows of every spacing up to its start by `B`. -/
theorem stairOK_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {v : View}
    (hv : Realized m k tp alt v) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) {B start : NQ}
    (hstart : a ≤ real start) {taus : List NQ}
    (h : stairOK v (lowHeight k) (top k) B start taus = true) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ real B := by
  have hg : (0 : ℝ) < grid := by exact_mod_cast grid_pos
  simp only [stairOK, Bool.and_eq_true] at h
  obtain ⟨hok, hB⟩ := h
  set v₀ := pieceValue v (lowHeight k) (top k)
  have hs1 : bandJoin k ≤ 1 := by
    have := (bandJoin_mem (by omega : 1 ≤ k)).2
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk'
    linarith
  have hP : ∀ i < ⌊bandJoin k / a⌋₊, bandJoin k - i * a ≤ real (top k) →
      mass i ≤ a * (v₀ : ℝ) / grid := fun i hi ht =>
    pieceValue_sound hk hv hmodel ha hi ht (by rw [real_top]; exact hs1)
  obtain ⟨hbot, hsteps, -, hrows, hsum⟩ :=
    stairWalk_sound hk hv hmodel ha taus (top k) v₀ hok (by rw [real_top]) hP
  set r := stairWalk v (lowHeight k) (top k) (top k) v₀ taus
  have hs : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hstair := sum_scalarStair_le (base := (r.1 : ℝ) / grid) ha (by positivity)
    (rowCount_mul_le ha) (stairSteps v (lowHeight k) v₀ taus) (fun p hp => by
      have := hsteps p hp
      rw [real_top] at this
      exact ⟨this.1.le, this.2⟩)
  have hrow : ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤
      ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊,
        a * scalarStair ((r.1 : ℝ) / grid) (stairSteps v (lowHeight k) v₀ taus)
          (bandJoin k - (i : ℝ) * a) := by
    refine Finset.sum_le_sum fun i hi => hrows i (Finset.mem_range.mp hi) ?_
    rw [real_top]
    have : (0 : ℝ) ≤ i * a := by positivity
    linarith
  have hB' := le_real hB
  rw [real_add, real_mul, real_gq, real_gq, Nat.add_eq, Nat.cast_add, Nat.sub_eq,
    Nat.cast_sub hbot] at hB'
  have hup := real_le_gridUp ((top k).mul (gq r.1))
  rw [real_mul, real_gq, real_top] at hup
  have hjump : a * ((v₀ : ℝ) - r.1) / grid ≤ real start * (((v₀ : ℝ) - r.1) / grid) := by
    have : (r.1 : ℝ) ≤ v₀ := by exact_mod_cast hbot
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hstart (div_nonneg (by linarith) hg.le)
  rw [add_div] at hB'
  linarith

/-- A passing initial staircase bounds the rows of every spacing up to the start of a branch
whose tables pass. -/
theorem integralOK_sound {m k : ℕ} (hk : 2 ≤ k) {tp : Spec} {alt : NQ → Spec} {b : Branch}
    (ht : tablesOK m k tp b = true) (has : anchorsOK m k tp b.anchors = true)
    (hint : integralOK m k tp b = true) {a : ℝ} {mass : ℕ → ℝ}
    (hmodel : CoupledModel m k tp alt a mass) (ha : 0 < a) (hstart : a ≤ real b.start) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤ bandBaseline k := by
  have hplain : layeredOK m (halfBound k) k (topHalf k tp) [tp] k b.tabs = true := ht
  rw [← real_baseline]
  unfold integralOK at hint
  rcases hi : b.integral with _ | i
  · simp only [hi] at hint
    exact stairOK_sound hk ⟨hplain, rfl, Or.inl rfl⟩ hmodel ha hstart hint
  · simp only [hi] at hint
    rcases han : b.anchors[i]? with _ | an
    · simp [han] at hint
    simp only [han, List.all_eq_true] at hint
    have hok := List.all_eq_true.mp has an (List.mem_of_getElem? han)
    obtain ⟨q, hq, hreal⟩ := anchor_realized (by omega) hplain hmodel.alt_mem hok
    exact stairOK_sound hk hreal hmodel ha hstart (hint q hq)

end Erdos361.Certificates.BandsCoupled
