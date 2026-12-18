module

public import Erdos361.Certificates.BandsScalar.ProfileSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact staircase for an integer-arity breakpoint profile -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- Interpret the threshold and the jump of each staircase layer. -/
noncomputable def realSteps (xs : List (NQ × NQ)) : List (ℝ × ℝ) :=
  xs.map fun z => (real z.1, real z.2)

private theorem clipped_le {u v : Cap} (cap : NQ)
    (hs : u.1.le v.1 = true) (hl : u.2.le v.2 = true) :
    real (clipped cap u) ≤ real (clipped cap v) := by
  rw [real_clipped, real_clipped]
  exact min_le_min_right _ (max_le_max (by linarith [le_real hs]) (le_real hl))

private theorem jump_val {u v : Cap} (cap : NQ) (hs : u.1.le v.1 = true)
    (hl : u.2.le v.2 = true) :
    real ((clipped cap v).tsub (clipped cap u)) = real (clipped cap v) - real (clipped cap u) := by
  have h := clipped_le cap hs hl
  simp only [real, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
  exact max_eq_left (sub_nonneg.mpr h)

private theorem lookup_before {i : ℕ} {v : Cap} {xs : List Change}
    (hok : changesOK i v xs = true) {h : ℕ} (hh : h ≤ i) : lookup v xs h = v := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rcases x with ⟨j,u⟩
    simp only [changesOK, Bool.and_eq_true, Nat.blt_eq] at hok
    simp only [lookup, Nat.blt_eq, ite_eq_left (show h < j by omega)]

private theorem stair_cons (bottom : ℝ) (xs : List (NQ × NQ)) (q r : NQ) (t : ℝ) :
    scalarStair bottom (realSteps ((q,r) :: xs)) t =
      scalarStair bottom (realSteps xs) t + (if real q < t then real r else 0) := by
  simp only [scalarStair, realSteps, List.map_cons, List.sum_cons]
  ring

private theorem real_zero_num {q : NQ} (hq : q.num = 0) : real q = 0 := by
  simp [real, NQ.val, hq]

private theorem stair_lookup {i h : ℕ} {v : Cap} {xs : List Change} (cap : NQ)
    (hok : changesOK i v xs = true) {t : ℝ}
    (ht : ∀ j, h < j → 1 / (j : ℝ) < t) :
    real (clipped cap (lookup v xs h)) ≤
      scalarStair (real (bottomValue cap v xs)) (realSteps (jumps cap v xs)) t := by
  induction xs generalizing i v with
  | nil => simp [lookup, bottomValue, jumps, realSteps, scalarStair]
  | cons x xs ih =>
    rcases x with ⟨j,u⟩
    simp only [changesOK, Bool.and_eq_true, Nat.blt_eq] at hok
    have hnext := ih hok.2
    have hd := jump_val cap hok.1.1.1.2 hok.1.1.2
    let delta := (clipped cap v).tsub (clipped cap u)
    have hδ : 0 ≤ real delta := by
      unfold real
      exact_mod_cast delta.val_nonneg
    simp only [lookup, bottomValue, jumps, Nat.blt_eq, Nat.beq_eq]
    change _ ≤ scalarStair _ (realSteps (if delta.num = 0 then jumps cap u xs else
      (reciprocal j, delta) :: jumps cap u xs)) t
    by_cases hz : delta.num = 0
    · simp only [hz, ite_true]
      have heq : real (clipped cap v) = real (clipped cap u) := by
        linarith [real_zero_num hz]
      split <;> rename_i hc
      · rw [heq]
        rw [lookup_before hok.2 hc.le] at hnext
        exact hnext
      · exact hnext
    · simp only [hz, ite_false, stair_cons, real_reciprocal]
      split <;> rename_i hc
      · rw [ite_eq_left (ht j hc)]
        rw [lookup_before hok.2 hc.le] at hnext
        linarith
      · split <;> linarith

/-- A passing staircase identifies its integral, variation, and a bound at every positive sample. -/
theorem stairOK_sound {p : Profile} {b : Branch} (hp : profileOK p = true)
    (hb : stairOK p b = true) :
    ∃ bottom : ℝ, ∃ steps : List (ℝ × ℝ),
    0 ≤ bottom ∧ (∀ z ∈ steps, z.1 ≤ bandJoin p.index ∧ 0 ≤ z.2) ∧
      bandJoin p.index * bottom + (steps.map fun z => (bandJoin p.index - z.1) * z.2).sum =
        real b.integral ∧ (steps.map Prod.snd).sum = real b.variation ∧
      ∀ a, 0 < a → a ≤ real b.start → ∀ t ∈ Set.Ioc (0 : ℝ) (bandJoin p.index),
        scalarDensity (profileSmall p) (profileLarge p) (real b.cap) (scalarArity a t) ≤
          scalarStair bottom steps t := by
  let bot := bottomValue b.cap p.initial p.changes
  let js := jumps b.cap p.initial p.changes
  have hb' : (js.all fun z => z.1.le (top p.index)) = true ∧
      same (((top p.index).mul bot).add (sumQ (js.map fun z =>
        ((top p.index).tsub z.1).mul z.2))) b.integral = true ∧
      same (sumQ (js.map Prod.snd)) b.variation = true := by
    simpa only [stairOK, Bool.and_eq_true, and_assoc, js, bot] using hb
  have htop (z : NQ × NQ) (hz : z ∈ js) : real z.1 ≤ real (top p.index) :=
    le_real (List.all_eq_true.mp hb'.1 z hz)
  refine ⟨real bot, realSteps js, ?_, ?_, ?_, ?_, ?_⟩
  · unfold real
    exact_mod_cast bot.val_nonneg
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    refine ⟨(htop w hw).trans_eq (real_top _), ?_⟩
    dsimp only
    unfold real
    exact_mod_cast w.2.val_nonneg
  · rw [← real_top, ← same_real hb'.2.1]
    have sum_cast (x y : NQ) : real (x.add y) = real x + real y := by
      simp [real, NQ.val_add]
    have mul_cast (x y : NQ) : real (x.mul y) = real x * real y := by
      simp [real, NQ.val_mul]
    rw [sum_cast, mul_cast, real_sumQ]
    congr 1
    simp only [realSteps, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    dsimp only [Function.comp_apply]
    rw [mul_cast]
    congr 1
    simp only [real, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
    exact (max_eq_left (sub_nonneg.mpr (htop z hz))).symm
  · rw [← same_real hb'.2.2, real_sumQ]
    simp [realSteps, List.map_map, Function.comp_def]
  · intro a ha _ t ht
    simp only [profileOK, Bool.and_eq_true, Nat.blt_eq] at hp
    let h := scalarArity a t
    have hf : ⌊1 / t⌋₊ ≤ h := floor_recip_le_scalarArity ha ht.1
    have hpk : p.index ≤ h := by
      apply le_trans _ hf
      apply Nat.le_floor
      rw [le_div_iff₀ ht.1]
      have h := ht.2.trans (bandJoin_mem hp.1.1.1.1).2
      have := (le_div_iff₀ (Nat.cast_pos.mpr hp.1.1.1.1)).mp h
      linarith only [this, mul_comm t (p.index : ℝ)]
    have hs := stair_lookup b.cap hp.2 (h := h) (t := t) (by
      intro j hj
      have hj' : (1 / t : ℝ) < j := (Nat.floor_lt' (by omega : j ≠ 0)).mp (by omega)
      have hjp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      rw [div_lt_iff₀ hjp]
      exact (div_lt_iff₀ ht.1).mp hj' |>.trans_eq (mul_comm _ _))
    simpa only [real_clipped, scalarDensity, profileSmall, profileLarge, Profile.atArity,
      Nat.blt_eq, ite_eq_right (Nat.not_lt.mpr hpk), h, bot, js] using hs

/-- Every arithmetic obligation in the branch trace follows from the two literal checks. -/
theorem traceOK_sound {p : Profile} {b : Branch} (hp : profileOK p = true)
    (hb : traceOK p b = true) :
    BranchTrace p.index b (profileSmall p) (profileLarge p) := by
  obtain ⟨hs, hl, hf⟩ := profileOK_sound hp
  simp only [traceOK, Bool.and_eq_true] at hb
  exact ⟨hs, hl, hf, fun c hc => frozenOK_sound (List.all_eq_true.mp hb.2 c hc),
    stairOK_sound hp hb.1⟩

end Erdos361.Certificates.BandsScalar
