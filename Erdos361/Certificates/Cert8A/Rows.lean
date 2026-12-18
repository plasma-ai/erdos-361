module

public import Erdos361.Certificates.Cert8A.Affine
public import Erdos361.UpperBound.General.HalfWord
public import Erdos361.UpperBound.General.TypedRows
public import Erdos361.UpperBound.General.Windows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the rows of Certificates 8.A and 8.B

Each checked row bounds its weighted bin masses at every least scale `a` of the mesh cell by
its real cost at `a`. The pair row uses the trimmed pair cap at the period `p x`.
The rank row uses the plain rate. The repeated row uses the half-word cap of a single
repeated window. The growth and reflection rows use the period `x`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.Cert8A

open Erdos361 Erdos361.Shared

/-- The pair caps at every actual period, in the budget and trimmed forms. -/
def PeriodCaps (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod l S y Y →
    WindowPairCap P Y ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2)

/-- A positive multiple of the least positive member is an actual period. -/
theorem actualPeriod_mul {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile l S P a) (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) :
    IsActualPeriod l S (fun n => p * leastPositive (S n)) (p * a) := by
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨hx.mem.mono fun n hn => ?_, (hx.tendsto.const_mul (p : ℝ)).congr fun n => ?_, ?_⟩
  · simpa only [smul_eq_mul] using (S n).nsmul_mem hn p
  · push_cast
    ring
  · have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    positivity

/-- The indicator as a proposition. -/
theorem ind_eq (lo hi r : ℕ) : ind lo hi r = if lo ≤ r ∧ r < hi then 1 else 0 := by
  unfold ind
  by_cases h₁ : lo ≤ r <;> by_cases h₂ : r < hi <;> simp [h₁, h₂, Nat.ble_eq, Nat.blt_eq]

/-- The bins `[lo, hi)` telescope to the difference of their edges, clipped at `k`. -/
theorem sum_ind_mul (f : ℕ → ℝ) {lo hi : ℕ} (h : lo ≤ hi) (k : ℕ) :
    ∑ r ∈ Finset.range k, (ind lo hi r : ℝ) * (f r - f (r + 1)) =
      f (min lo k) - f (min hi k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ind_eq]
    by_cases h₁ : lo ≤ k <;> by_cases h₂ : k < hi
    · rw [ite_eq_left ⟨h₁, h₂⟩, min_eq_left h₁, min_eq_left (by omega : lo ≤ k + 1),
        min_eq_right h₂.le, min_eq_right (by omega : k + 1 ≤ hi)]
      push_cast
      ring
    · rw [ite_eq_right (by omega), min_eq_left h₁, min_eq_left (by omega : lo ≤ k + 1),
        min_eq_left (by omega : hi ≤ k), min_eq_left (by omega : hi ≤ k + 1)]
      simp
    · rw [ite_eq_right (by omega), min_eq_right (by omega : k ≤ lo),
        min_eq_right (by omega : k + 1 ≤ lo), min_eq_right (by omega : k ≤ hi),
        min_eq_right (by omega : k + 1 ≤ hi)]
      simp
    · omega

section Edges

variable {s : NQ} {M k : ℕ} {a : ℝ}

/-- Below the last physical edge every edge is at least the scale. -/
theorem le_edgeAff (hM : 0 < M) (ha : 0 < a)
    (hhigh : a ≤ (s.val : ℝ) - ((k - 1 : ℕ) : ℝ) * a / M) (i : ℕ) :
    a ≤ (edgeAff s M k i).real a := by
  rw [edgeAff_real s hM]
  split_ifs with hi
  · have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ k - 1)
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (i : ℝ) * a / M ≤ ((k - 1 : ℕ) : ℝ) * a / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this ha.le) hM'.le
    linarith
  · exact le_rfl

/-- The physical edges decrease. -/
theorem edgeAff_anti (hM : 0 < M) (ha : 0 < a)
    (hhigh : a ≤ (s.val : ℝ) - ((k - 1 : ℕ) : ℝ) * a / M) {i j : ℕ} (hij : i ≤ j) :
    (edgeAff s M k j).real a ≤ (edgeAff s M k i).real a := by
  by_cases hj : j < k
  · rw [edgeAff_real s hM, edgeAff_real s hM, ite_eq_left hj, ite_eq_left (by omega)]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have : (i : ℝ) * a / M ≤ (j : ℝ) * a / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) ha.le)
        hM'.le
    linarith
  · rw [edgeAff_real s hM k j, ite_eq_right hj]
    exact le_edgeAff hM ha hhigh i

/-- A window of `p M` bins down from the edge `i` has the window mass at the period `p a`. -/
theorem sum_window {P : ℝ → ℝ} (hzero : ∀ z ≤ a, P z = 0) (hM : 0 < M)
    (hlow : (s.val : ℝ) - k * a / M ≤ a) (ha : 0 < a) {i p : ℕ} (hi : i < k) :
    ∑ r ∈ Finset.range k, (ind i (i + p * M) r : ℝ) *
      (P ((edgeAff s M k r).real a) - P ((edgeAff s M k (r + 1)).real a)) =
      windowMass P (p * a) ((edgeAff s M k i).real a) := by
  rw [sum_ind_mul (fun r => P ((edgeAff s M k r).real a)) (by omega), min_eq_left hi.le,
    windowMass]
  congr 1
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hEi : (edgeAff s M k i).real a = s.val - i * a / M := by
    rw [edgeAff_real s hM, ite_eq_left hi]
  rw [hEi]
  by_cases hk : i + p * M < k
  · rw [min_eq_left hk.le, edgeAff_real s hM, ite_eq_left hk]
    congr 1
    push_cast
    field_simp
    ring
  · rw [min_eq_right (by omega), edgeAff_real s hM, ite_eq_right (lt_irrefl k), hzero a le_rfl]
    refine (hzero _ ?_).symm
    have hk' : (k : ℝ) ≤ i + p * M := by exact_mod_cast (by omega : k ≤ i + p * M)
    have : (k : ℝ) * a / M ≤ (i : ℝ) * a / M + p * a := by
      rw [div_add' _ _ _ hM'.ne', div_le_div_iff_of_pos_right hM']
      nlinarith
    linarith

end Edges

/-- The coefficient sum of a word of windows. -/
private theorem sum_foldr_ind (f : ℕ → ℝ) (k p M : ℕ) (slots : List ℕ) :
    ∑ r ∈ Finset.range k, ((slots.foldr (fun i t => ind i (i + p * M) r + t) 0 : ℕ) : ℝ) *
      (f r - f (r + 1)) = (slots.map fun i =>
        ∑ r ∈ Finset.range k, (ind i (i + p * M) r : ℝ) * (f r - f (r + 1))).sum := by
  induction slots with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, ih]

/-- The sum of the edges of a word. -/
private theorem real_foldr_edge (s : NQ) (M k : ℕ) (slots : List ℕ) (a : ℝ) :
    (slots.foldr (fun i t => Aff.add (edgeAff s M k i) t) (Aff.const (SQ.ofNat 0))).real a =
      (slots.map fun i => (edgeAff s M k i).real a).sum := by
  induction slots with
  | nil => simp [SQ.val_ofNat]
  | cons i is ih => simp [ih]

/-- The plain rank rate covers every order missing `D`. -/
theorem rankRateOK_sound {D h : ℕ} {rate : NQ} (hok : rankRateOK D h rate = true) {e : ℕ}
    (he : 0 < e) (heD : ¬ e ∣ D) : (((e + h - 2 : ℕ)) : ℝ) ≤ rate.val * e := by
  simp only [rankRateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Nat.beq_eq, NQ.le_iff, NQ.val_add, NQ.val_ofNat, NQ.val_ofFrac _ (Nat.succ_pos _),
    NQ.val_nsmul] at hok
  obtain ⟨htail, hsmall⟩ := hok
  by_cases he' : e ≤ rankOrders
  · rcases hsmall (e - 1) (by omega) with h0 | h1
    · exact absurd (Nat.dvd_of_mod_eq_zero (by rwa [Nat.sub_add_cancel he] at h0)) heD
    · rw [Nat.sub_add_cancel he] at h1
      rw [mul_comm]
      exact_mod_cast h1
  · have hbound : (((e + h - 2 : ℕ)) : ℝ) ≤ e + ((h - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : e + h - 2 ≤ e + (h - 2))
    have he₁ : ((rankOrders + 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast (by omega)
    have hpos : (0 : ℝ) < ((rankOrders + 1 : ℕ) : ℝ) := by positivity
    have htail₀ : (1 : ℚ) + ((h - 2 : ℕ) : ℚ) / ((rankOrders + 1 : ℕ) : ℚ) ≤ rate.val := by
      simpa only [Nat.succ_eq_add_one, Nat.cast_one] using htail
    have htail' : (1 : ℝ) + ((h - 2 : ℕ) : ℝ) / ((rankOrders + 1 : ℕ) : ℝ) ≤ rate.val := by
      have := (Rat.cast_le (K := ℝ)).mpr htail₀
      push_cast at this
      exact_mod_cast this
    have hfrac : ((h - 2 : ℕ) : ℝ) ≤ e * (((h - 2 : ℕ) : ℝ) / ((rankOrders + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hpos, mul_comm (e : ℝ)]
      exact mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _)
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    nlinarith

/-- The half-word rate covers every order missing the even divisor `D`. -/
theorem repeatRateOK_sound {D m : ℕ} {rate : NQ} (hok : repeatRateOK D m rate = true)
    (hm : 1 ≤ m) {n e : ℕ} (hn : Even n) (he : 0 < e) (heD : ¬ e ∣ D) :
    ((halfWordRankCap e (2 * m) (halfWordFixedPointCorrection e n) / 2 : ℕ) : ℝ) / e ≤
      rate.val / (4 * m) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hm' : (0 : ℝ) < 4 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [div_le_div_iff₀ he' hm']
  simp only [repeatRateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.beq_eq, NQ.le_iff, NQ.val_add, NQ.val_ofNat,
    NQ.val_ofFrac _ (Nat.succ_pos _), NQ.val_nsmul] at hok
  obtain ⟨htail, hsmall⟩ := hok
  have hcorr : halfWordFixedPointCorrection e n = cond (Nat.beq (e % 2) 1) 1 2 := by
    unfold halfWordFixedPointCorrection
    rcases Nat.even_or_odd e with ho | ho
    · have h2 : e % 2 = 0 := Nat.even_iff.mp ho
      simp [Nat.not_odd_iff_even.mpr ho, hn, h2]
    · have h2 : e % 2 = 1 := Nat.odd_iff.mp ho
      simp [ho, h2]
  by_cases he₂ : e ≤ rankOrders
  · rcases hsmall (e - 1) (by omega) with h0 | h1
    · exact absurd (Nat.dvd_of_mod_eq_zero (by rwa [Nat.sub_add_cancel he] at h0)) heD
    · rw [Nat.sub_add_cancel he, ← hcorr] at h1
      have h1' : (((4 * m * (halfCap e (2 * m) (halfWordFixedPointCorrection e n) / 2) : ℕ)) :
          ℝ) ≤ e * rate.val := by exact_mod_cast h1
      push_cast at h1'
      rw [show halfWordRankCap = halfCap from rfl]
      linarith
  · -- the tail: `4 m ⌊cap / 2⌋ ≤ 2 m cap ≤ 4 m + e - 2`
    have he₃ : rankOrders + 1 ≤ e := by omega
    have he₄ : 2 ≤ e := by unfold rankOrders at he₃; omega
    set f := halfWordFixedPointCorrection e n
    set X := (e - 2 - f) / (2 * m)
    have hcap : 4 * m * (halfWordRankCap e (2 * m) f / 2) ≤ 4 * m + (e - 2) := by
      have h₁ : (2 + X) / 2 * 2 ≤ 2 + X := Nat.div_mul_le_self _ _
      have h₂ : X * (2 * m) ≤ e - 2 - f := Nat.div_mul_le_self _ _
      calc 4 * m * (halfWordRankCap e (2 * m) f / 2) = 2 * m * ((2 + X) / 2 * 2) := by
            unfold halfWordRankCap
            ring
        _ ≤ 2 * m * (2 + X) := Nat.mul_le_mul_left _ h₁
        _ = 4 * m + X * (2 * m) := by ring
        _ ≤ 4 * m + (e - 2) := Nat.add_le_add_left (h₂.trans (Nat.sub_le _ _)) _
    have hcap' : (((4 * m * (halfWordRankCap e (2 * m) f / 2) : ℕ)) : ℝ) ≤
        4 * m + (e - 2 : ℕ) := by exact_mod_cast hcap
    push_cast at hcap'
    have he₁ : ((rankOrders + 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast he₃
    have hpos : (0 : ℝ) < ((rankOrders + 1 : ℕ) : ℝ) := by positivity
    have htail₀ : (1 : ℚ) + ((4 * m - 2 : ℕ) : ℚ) / ((rankOrders + 1 : ℕ) : ℚ) ≤ rate.val := by
      simpa only [Nat.succ_eq_add_one, Nat.cast_one] using htail
    have htail' : (1 : ℝ) + ((4 * m - 2 : ℕ) : ℝ) / ((rankOrders + 1 : ℕ) : ℝ) ≤ rate.val := by
      have := (Rat.cast_le (K := ℝ)).mpr htail₀
      push_cast at this
      exact_mod_cast this
    have hfrac : ((4 * m - 2 : ℕ) : ℝ) ≤
        e * (((4 * m - 2 : ℕ) : ℝ) / ((rankOrders + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hpos, mul_comm (e : ℝ)]
      exact mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _)
    have hsum : (4 * m : ℝ) + ((e - 2 : ℕ) : ℝ) ≤ e + ((4 * m - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 4 * m + (e - 2) ≤ e + (4 * m - 2))
    nlinarith

/-- **Row soundness.** At a least scale `a` of the mesh cell, a checked row bounds its
weighted physical bin masses by its real cost. -/
theorem Row.sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P) {D : ℕ}
    (hD : ∀ᶠ n in U, D ∣ n) {s : NQ} {M k : ℕ} (hM : 0 < M)
    (hlow : (s.val : ℝ) - k * a / M ≤ a)
    (hhigh : a ≤ (s.val : ℝ) - ((k - 1 : ℕ) : ℝ) * a / M)
    {row : Row} (hok : row.ok D k = true) (hgates : ∀ g ∈ row.gates s M k, 0 ≤ g.real a) :
    ∑ r ∈ Finset.range k, ((row.coef M r).val : ℝ) *
      (P ((edgeAff s M k r).real a) - P ((edgeAff s M k (r + 1)).real a)) ≤
      costReal (row.cost s M k) a := by
  have hzero : ∀ z ≤ a, P z = 0 := fun z hz =>
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  set E := fun i => (edgeAff s M k i).real a with hE
  have hEdef (i : ℕ) : (edgeAff s M k i).real a = E i := rfl
  have hEa (i : ℕ) : a ≤ E i := le_edgeAff hM ha hhigh i
  have hanti {i j : ℕ} (hij : i ≤ j) : E j ≤ E i := edgeAff_anti hM ha hhigh hij
  have hx := leastPositive_actualPeriod hP ha
  cases row with
  | pair p i j =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    obtain ⟨⟨hp, hi⟩, hj⟩ := hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_window hzero hM hlow ha hi, sum_window hzero hM hlow ha hj]
    have hcap := (hcaps _ _ (actualPeriod_mul hP ha hp)).2 (E i) (E j) (ha.le.trans (hEa i))
      (ha.le.trans (hEa j))
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Aff.real_scale, Aff.real_sub, Aff.real_add, Aff.real_mk, val_frac _ two_pos, hEdef]
    push_cast
    convert hcap using 2 <;> ring_nf
  | rank p rate slots =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨hp, hlen⟩, hslots⟩, hrate⟩ := hok
    simp only [Row.coef, SQ.val_ofNat, Rat.cast_natCast]
    rw [sum_foldr_ind]
    rw [List.map_congr_left fun i hi => sum_window hzero hM hlow ha (hslots i hi)]
    have hrow := rankRow hP.toIsProfile hP.omits (actualPeriod_mul hP ha hp) hD hlen
      (fun l : Fin slots.length => E (slots.get l)) (fun l => ha.le.trans (hEa _))
      (fun e he heD => rankRateOK_sound hrate he heD)
    have hsum (g : ℕ → ℝ) : ∑ l : Fin slots.length, g (slots.get l) = (slots.map g).sum := by
      rw [← List.sum_ofFn]
      simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]
    rw [hsum (fun i => windowMass P (p * a) (E i)), hsum E] at hrow
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Aff.real_scale, Aff.real_sub, Aff.real_mk, real_foldr_edge, SQ.val_ofNQ, NQ.val_nsmul,
      SQ.val_ofNat, hEdef]
    push_cast
    convert hrow using 2 <;> ring_nf
  | repeated p i m rate =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨⟨hp, hi⟩, hm⟩, hD2⟩, hrate⟩ := hok
    simp only [Row.gates, List.mem_singleton, forall_eq, Aff.real_sub, Aff.real_mk,
      Aff.real_smul, SQ.val_ofNat, hEdef] at hgates
    push_cast at hgates
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_window hzero hM hlow ha hi]
    have hEven : ∀ᶠ n : ℕ in (U : Filter ℕ), Even n := hD.mono fun n hn =>
      even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero hD2).trans hn)
    have hw := windowMass_le_of_halfWordCap (C := rate.val / (4 * m)) hP
      (actualPeriod_mul hP ha hp) hm (ha.le.trans (hEa i)) (by linarith)
      (by
        filter_upwards [hD, hEven] with n hDn hn e he _ hen
        exact repeatRateOK_sound hrate hm hn he fun heD => hen (heD.trans hDn))
    have hm' : (0 : ℝ) < 4 * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    simp only [Row.cost, costReal, List.map_nil, List.sum_nil, add_zero, Aff.real_scale,
      SQ.val_ofNQ, NQ.val_nsmul]
    push_cast
    rw [mul_div_assoc', le_div_iff₀ hm'] at hw
    nlinarith
  | growth i j h p g l =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjk⟩, hgl⟩, hlk⟩, hh⟩ := hok
    simp only [Row.coef, SQ.val_sub, SQ.val_ofNat]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, sum_ind_mul (fun r => P ((edgeAff s M k r).real a)) hij.le,
      sum_ind_mul (fun r => P ((edgeAff s M k r).real a)) hgl.le, min_eq_left (by omega),
      min_eq_left hjk, min_eq_left (by omega), min_eq_left hlk]
    have hrow := growthRow hP.toIsProfile hx hh p (ha.le.trans (hEa j)) (hanti hij.le) (E l)
      (E g)
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Aff.real_const, Aff.real_sub, Aff.real_add, Aff.real_smul, Aff.real_scale, SQ.val_ofNat,
      hEdef]
    push_cast
    linarith
  | reflect i j h p g l =>
    simp only [Row.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨hij, hjk⟩, hgl⟩, hlk⟩, hh⟩ := hok
    simp only [Row.coef, SQ.val_ofNat]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, sum_ind_mul (fun r => P ((edgeAff s M k r).real a)) hij.le,
      sum_ind_mul (fun r => P ((edgeAff s M k r).real a)) hgl.le, min_eq_left (by omega),
      min_eq_left hjk, min_eq_left (by omega), min_eq_left hlk]
    have hrow := reflectRow hP.toIsProfile hP.omits hx hh p (ha.le.trans (hEa j))
      (hanti hij.le) (ha.le.trans (hEa l)) (hanti hgl.le)
    simp only [Row.cost, costReal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Aff.real_const, Aff.real_sub, Aff.real_add, Aff.real_smul, Aff.real_scale, SQ.val_ofNat,
      hEdef]
    push_cast
    linarith

end Erdos361.Certificates.Cert8A
