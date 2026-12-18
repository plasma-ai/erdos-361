module

public import Erdos361.Certificates.BandsScalar.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Semantics of the scalar breakpoint profiles and frozen samples -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- A literal rational compares by its real value. -/
theorem le_real {x y : NQ} (h : x.le y = true) : real x ≤ real y := by
  unfold real
  exact_mod_cast (NQ.le_iff _ _).mp h

/-- A literal equality gives equality of real values. -/
theorem same_real {x y : NQ} (h : same x y = true) : real x = real y := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  exact le_antisymm (le_real h₁) (le_real h₂)

/-- Literal reciprocals agree with division in the real numbers. -/
theorem real_reciprocal (i : ℕ) : real (reciprocal i) = 1 / (i : ℝ) := by
  simp [real, reciprocal, NQ.val_divNat, NQ.val_ofNat]

/-- Every profile lookup is bounded by its starting pair. -/
theorem lookup_le {i : ℕ} {v : Cap} {xs : List Change} (hok : changesOK i v xs = true)
    (h : ℕ) : real (lookup v xs h).1 ≤ real v.1 ∧ real (lookup v xs h).2 ≤ real v.2 := by
  induction xs generalizing i v with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c cs ih =>
    rcases c with ⟨j, u⟩
    simp only [changesOK, Bool.and_eq_true] at hok
    rw [lookup]
    split
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨hp,hq⟩ := ih hok.2
      exact ⟨hp.trans (le_real hok.1.1.1.2), hq.trans (le_real hok.1.1.2)⟩

private theorem lookup_anti {i : ℕ} {v : Cap} {xs : List Change} (hok : changesOK i v xs = true)
    {h g : ℕ} (hg : h ≤ g) :
    real (lookup v xs g).1 ≤ real (lookup v xs h).1 ∧
    real (lookup v xs g).2 ≤ real (lookup v xs h).2 := by
  induction xs generalizing i v with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c cs ih =>
    rcases c with ⟨j, u⟩
    simp only [changesOK, Bool.and_eq_true] at hok
    simp only [lookup, Nat.blt_eq]
    split <;> rename_i hj
    · simp [show h < j by omega]
    · split
      · obtain ⟨hp,hq⟩ := lookup_le hok.2 g
        exact ⟨hp.trans (le_real hok.1.1.1.2), hq.trans (le_real hok.1.1.2)⟩
      · exact ih hok.2

private theorem lookup_floor {i : ℕ} {v : Cap} {xs : List Change}
    (hi : 0 < i) (hc : 1 / (i : ℝ) ≤ real v.2) (hok : changesOK i v xs = true)
    {h : ℕ} (hh : i ≤ h) : 1 / (h : ℝ) ≤ real (lookup v xs h).2 := by
  induction xs generalizing i v with
  | nil => exact (one_div_le_one_div_of_le (by exact_mod_cast hi) (by exact_mod_cast hh)).trans hc
  | cons c cs ih =>
    rcases c with ⟨j, u⟩
    simp only [changesOK, Bool.and_eq_true, Nat.blt_eq] at hok
    simp only [lookup, Nat.blt_eq]
    split
    · exact (one_div_le_one_div_of_le (by exact_mod_cast hi) (by exact_mod_cast hh)).trans hc
    · apply ih (by omega) _ hok.2 (by omega)
      simpa [real_reciprocal] using le_real hok.1.2

/-- Both profiles decrease, and the large profile bounds the reciprocal on its full domain. -/
theorem profileOK_sound {p : Profile} (hp : profileOK p = true) :
    Antitone (profileSmall p) ∧ Antitone (profileLarge p) ∧
      ∀ h, 0 ≤ profileLarge p h ∧ 1 / (h : ℝ) ≤ profileLarge p h := by
  simp only [profileOK, Bool.and_eq_true, Nat.blt_eq] at hp
  have anti {h g : ℕ} (hle : h ≤ g) :
      profileSmall p g ≤ profileSmall p h ∧ profileLarge p g ≤ profileLarge p h := by
    unfold profileSmall profileLarge Profile.atArity
    simp only [Nat.blt_eq]
    split <;> rename_i hg
    · simp [show h < p.index by omega]
    · split
      · obtain ⟨hs, hl⟩ := lookup_le hp.2 g
        exact ⟨hs.trans (le_real hp.1.1.1.2), hl.trans (le_real hp.1.1.2)⟩
      · exact lookup_anti hp.2 hle
  refine ⟨fun _ _ h => (anti h).1, fun _ _ h => (anti h).2, fun h => ⟨?_, ?_⟩⟩
  · unfold profileLarge real
    exact_mod_cast (p.atArity h).2.val_nonneg
  · unfold profileLarge Profile.atArity
    simp only [Nat.blt_eq]
    split
    · simp only [real, NQ.val_ofNat, Nat.cast_one, Rat.cast_one]
      cases h with
      | zero => simp
      | succ n => exact (one_div_le_one_div_of_le zero_lt_one (by simp)).trans (by simp)
    · exact lookup_floor hp.1.1.1.1 (by simpa [real_reciprocal] using le_real hp.1.2) hp.2
        (by omega)

/-- Casting a clipped literal gives the real clipped maximum. -/
theorem real_clipped (cap : NQ) (v : Cap) :
    real (clipped cap v) = min (max (real v.1 / 2) (real v.2)) (real cap) := by
  simp [real, clipped, NQ.val_min, NQ.val_max, NQ.val_divNat]

/-- Summation of rational literals commutes with their real interpretation. -/
theorem real_sumQ (xs : List NQ) : real (sumQ xs) = (xs.map real).sum := by
  induction xs with
  | nil => simp [sumQ, real, NQ.val_ofNat]
  | cons x xs ih => simp [sumQ, real, NQ.val_add, ← ih]

private theorem beforeCeil_real (x : NQ) : beforeCeil x = ⌈real x⌉₊ - 1 := by
  rcases x with ⟨n, d⟩
  cases n with
  | zero =>
    simp [beforeCeil, real, NQ.val]
    exact Nat.zero_div _
  | succ n =>
    have castval : real ⟨n + 1, d⟩ = ((n : ℝ) + 1) / ((d : ℝ) + 1) := by
      simp [real, NQ.val, NQ.den]
    rw [castval]
    have hc : 0 < ⌈((n : ℝ) + 1) / ((d : ℝ) + 1)⌉₊ :=
      Nat.ceil_pos.mpr (by positivity)
    apply Nat.le_antisymm
    · have h : n / (d + 1) < ⌈((n : ℝ) + 1) / ((d : ℝ) + 1)⌉₊ := by
        rw [Nat.lt_ceil, lt_div_iff₀ (by positivity)]
        exact_mod_cast Nat.lt_succ_of_le (Nat.div_mul_le_self n (d + 1))
      change n / (d + 1) ≤ _
      omega
    · have h : ⌈((n : ℝ) + 1) / ((d : ℝ) + 1)⌉₊ ≤ n / (d + 1) + 1 := by
        rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ n (by omega : 0 < d + 1) |>.trans_eq
          (Nat.mul_comm _ _))
      change _ ≤ n / (d + 1)
      omega

/-- Literal sampling agrees with the strict real arity, including reciprocal boundaries. -/
theorem frozenArity_eq {t a : NQ} {i : ℕ} (hi : (i : ℝ) * real a ≤ real t) :
    frozenArity t a i = scalarArity (real a) (real t - i * real a) := by
  unfold frozenArity scalarArity
  rw [beforeCeil_real]
  unfold real at *
  simp only [NQ.val_div, NQ.val_add, NQ.val_ofNat, NQ.val_tsub, NQ.val_nsmul,
    Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_max, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_zero, Nat.cast_one, Rat.cast_one, max_eq_left (sub_nonneg.mpr hi)]

private theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- A passing finite cell identifies its coefficient and all three terminal caps. -/
theorem frozenOK_sound {p : Profile} {b : Branch} {c : Cell} (hc : frozenOK p b c = true) :
    let t := bandJoin p.index
    let h := scalarArity (real c.lo) (t - ((c.rows - 1 : ℕ) : ℝ) * real c.lo)
    scalarCellCoeff t (real c.lo) (real b.cap) c.rows (profileSmall p) (profileLarge p) =
      real c.coeff ∧ profileSmall p h = real c.small ∧ profileLarge p h = real c.large ∧
      1 / (h : ℝ) = real c.tail := by
  simp only [frozenOK, Bool.and_eq_true] at hc
  have hlast := le_real hc.1.1.1.1
  simp only [real, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] at hlast
  have hlast' : ((c.rows - 1 : ℕ) : ℝ) * real c.lo ≤ real (top p.index) := hlast
  have heq := frozenArity_eq hlast'
  dsimp only
  rw [← real_top, ← heq]
  refine ⟨?_, same_real hc.1.1.2, same_real hc.1.2, (real_reciprocal _).symm.trans
    (same_real hc.2)⟩
  rw [← same_real hc.1.1.1.2, real_sumQ, List.map_map, sum_map_range]
  apply Finset.sum_congr rfl
  intro i hi
  have har := frozenArity_eq ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.mem_range.mp hi).le) (show 0 ≤ real c.lo by
      unfold real; exact_mod_cast c.lo.val_nonneg)).trans hlast')
  simp only [Function.comp_apply, real_clipped, har, scalarDensity, profileSmall, profileLarge]

end Erdos361.Certificates.BandsScalar
