module

public import Erdos361.Certificates.Row3Caps.Checker
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The layer bounds of the power caps of row 3: soundness

`chainOK` gives `ChainHolds`, the same conditions over `ℚ`. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Caps

/-- The rational form of `segOK`, with `δ` the value of `delta h e j`. -/
def SegHolds (h e j : ℕ) (prev : ℚ) (s : Seg) : Prop :=
  prev ≤ s.top.val ∧
    match s.kind with
    | 0 => s.top.val ≤ (1 + 1 / 25) / h
    | 1 => 1 ≤ s.m ∧ 2 * s.m ≤ s.r ∧ 1 + 4 * s.m * (delta h e j).val ≤ 2 * s.m ∧
        (delta h e j).val + 1 / h ≤ 1 ∧
        s.top.val + max (s.r * ((1 + 1 / 25) / h + 1 / 25 * (delta h e j).val) - s.r * (1 / 25))
          0 ≤ 1
    | 2 => 2 ≤ s.r ∧ 2 * (delta h e j).val ≤ 1 ∧
        (s.r : ℚ) / h + (s.r - 1 : ℕ) * (delta h e j).val ≤ s.r ∧
        s.top.val + max (s.r * ((1 + 1 / 25) / h) + (s.r - 1 : ℕ) * ((delta h e j).val * (1 / 25)) -
          s.r * (1 / 25)) 0 ≤ 1
    | _ => False

/-- The rational form of `chainOK`. -/
def ChainHolds (h e j : ℕ) : ℚ → ℚ → List Seg → Prop
  | prev, total, [] => prev = 67 / 220 ∧ total ≤ e * (3 / 55)
  | prev, total, s :: rest => SegHolds h e j prev s ∧
      ChainHolds h e j s.top.val (total + (s.top.val - prev) * segCount h e j s) rest

theorem val_frac (n d : ℕ) : (⟨n, d⟩ : NQ).val = n / (d + 1) := by
  simp [NQ.val, NQ.den]

theorem val_least : least.val = 1 / 25 := by norm_num [least, NQ.val, NQ.den]

theorem val_cut : cut.val = 67 / 220 := by norm_num [cut, NQ.val, NQ.den]

theorem val_mu : mu.val = 3 / 55 := by norm_num [mu, NQ.val, NQ.den]

theorem val_one : one.val = 1 := by norm_num [one, NQ.val, NQ.den]

theorem val_delta (h e j : ℕ) : (delta h e j).val = max ((j : ℚ) - e * (beta h).val) 0 := by
  rw [delta, NQ.val_tsub, NQ.val_ofNat, NQ.val_nsmul]

theorem val_window (h : ℕ) : (window h).val = (1 + 1 / 25) / h := by
  rw [window, NQ.val_divNat, NQ.val_add, val_one, val_least]

theorem segOK_sound {h e j : ℕ} {prev : NQ} {s : Seg} (hs : segOK h e j prev s = true) :
    SegHolds h e j prev.val s := by
  rcases s with ⟨top, kind, r, m⟩
  simp only [segOK, Bool.and_eq_true, NQ.le_iff] at hs
  obtain ⟨hprev, hk⟩ := hs
  refine ⟨hprev, ?_⟩
  match kind, hk with
  | 0, hk => simpa only [val_window] using (NQ.le_iff _ _).mp hk
  | 1, hk =>
    simp only [Bool.and_eq_true, pairOK, pairHeight, Nat.ble_eq, Nat.mul_eq, NQ.le_iff, NQ.val_add,
      NQ.val_nsmul, NQ.val_ofNat, NQ.val_divNat, NQ.val_tsub, NQ.val_mul, val_one, val_least,
      val_window] at hk
    obtain ⟨⟨⟨⟨hm, hr⟩, hδ⟩, hslope⟩, htop⟩ := hk
    push_cast at hδ
    exact ⟨by exact_mod_cast hm, by exact_mod_cast hr, by linarith, hslope, htop⟩
  | 2, hk =>
    simp only [Bool.and_eq_true, worstOK, worstHeight, Nat.ble_eq, Nat.sub_eq, NQ.le_iff,
      NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, NQ.val_divNat, NQ.val_tsub, NQ.val_mul, val_one,
      val_least, val_window] at hk
    obtain ⟨⟨⟨hr, hδ⟩, hslope⟩, htop⟩ := hk
    exact ⟨hr, hδ, hslope, htop⟩
  | k + 3, hk => simp at hk

theorem chainOK_sound {h e j : ℕ} :
    ∀ (segs : List Seg) (prev total : NQ), chainOK h e j prev total segs = true →
      ChainHolds h e j prev.val total.val segs := by
  intro segs
  induction segs with
  | nil =>
    intro prev total hc
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff, NQ.val_nsmul, val_cut, val_mu] at hc
    exact ⟨le_antisymm hc.1.1 hc.1.2, by linarith [hc.2]⟩
  | cons s rest ih =>
    intro prev total hc
    simp only [chainOK, Bool.and_eq_true] at hc
    refine ⟨segOK_sound hc.1, ?_⟩
    have hrest := ih _ _ hc.2
    have hle : prev.val ≤ s.top.val := (segOK_sound hc.1).1
    rwa [NQ.val_add, NQ.val_mul, NQ.val_tsub, NQ.val_ofNat,
      max_eq_left (sub_nonneg.mpr hle)] at hrest

/-- The membership of `expected h`. -/
theorem mem_expected {h e j : ℕ} (hh : 1 ≤ h) (he : e ≤ last h)
    (hadm : admissible h e j = true) : (e, j) ∈ expected h := by
  have hj : j ≤ e := by
    simp only [admissible, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq,
      Nat.sub_eq] at hadm
    have := Nat.le_mul_of_pos_left (j - 1) hh
    have hg : 2 ≤ gap h e := by
      unfold gap
      cases Nat.beq (Nat.mod h 2) 1 <;> cases Nat.beq (Nat.mod e 2) 1 <;> decide
    omega
  simp only [expected, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  exact ⟨e, by omega, j, ⟨by omega, hadm⟩, rfl, rfl⟩

/-- A checked arity gives a chain at each of its cases. -/
theorem arityOK_sound {h : ℕ} {cases : List Case} (hok : arityOK h cases = true) {e j : ℕ}
    (hh : 1 ≤ h) (he : e ≤ last h) (hadm : admissible h e j = true) :
    ∃ segs, ChainHolds h e j (1 / 25) 0 segs := by
  simp only [arityOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hmap, hall⟩ := hok
  have hmem := mem_expected hh he hadm
  rw [← hmap, List.mem_map] at hmem
  obtain ⟨c, hc, hce⟩ := hmem
  simp only [Prod.mk.injEq] at hce
  have := chainOK_sound c.segs least (NQ.ofNat 0) (hall c hc)
  rw [val_least, NQ.val_ofNat, hce.1, hce.2] at this
  exact ⟨c.segs, by exact_mod_cast this⟩

end Erdos361.Certificates.Row3Caps
