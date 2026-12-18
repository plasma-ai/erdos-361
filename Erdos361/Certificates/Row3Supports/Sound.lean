module

public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.Certificates.Row3Supports.Checker
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! # The support cases of the power caps of row 3: soundness

A mask is sound for a set `X` of residues when each of its bits lies in `X` (`MaskIn`); the masks
of `powerFrom` are sound for the sumsets. A checked case bounds the label masses of every support
`B` and label `w` of the case by `μ e`, given the facts of the row (`Facts`): the base floors,
the floors from the tails of every valid level (`LevelHolds`, `fill`), packing, the symmetric
bound and the zero label (`caseOK_sound`). -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row3Supports

open Row3Caps (least cut mu one delta window val_least val_cut val_mu val_one val_window)

/-- Every residue of the mask `m` lies in `X`. -/
def MaskIn (e m : ℕ) (X : Finset (ZMod e)) : Prop := ∀ i, m.testBit i = true → (i : ZMod e) ∈ X

theorem maskIn_one {e : ℕ} : MaskIn e 1 0 := by
  intro i h
  change (2 ^ 0).testBit i = true at h
  rw [Nat.testBit_two_pow] at h
  rw [← of_decide_eq_true h]
  simp

private theorem testBit_rot {e r m i : ℕ} (hr : r ≤ e) (h : (rot e r m).testBit i = true) :
    ∃ y, m.testBit y = true ∧ ((y + r : ℕ) : ZMod e) = i := by
  change ((m <<< r ||| m >>> (e - r)) % 2 ^ e).testBit i = true at h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with ⟨hir, hy⟩ | hy
  · exact ⟨i - r, hy, by rw [Nat.sub_add_cancel hir]⟩
  · refine ⟨e - r + i, hy, ?_⟩
    rw [show e - r + i + r = e + i by omega, Nat.cast_add, ZMod.natCast_self, zero_add]

theorem maskIn_shiftUnion {e m : ℕ} {xs : List ℕ} {X Y : Finset (ZMod e)} (hm : MaskIn e m X)
    (hxs : ∀ r ∈ xs, r ≤ e ∧ (r : ZMod e) ∈ Y) : MaskIn e (shiftUnion e m xs) (Y + X) := by
  induction xs with
  | nil =>
    intro i h
    simp [shiftUnion] at h
  | cons r xs ih =>
    intro i h
    change (Nat.lor (rot e r m) (shiftUnion e m xs)).testBit i = true at h
    rw [show Nat.lor (rot e r m) (shiftUnion e m xs) = rot e r m ||| shiftUnion e m xs from rfl,
      Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨y, hy, hyi⟩ := testBit_rot (hxs r (by simp)).1 h
      rw [← hyi, Nat.cast_add, add_comm (y : ZMod e)]
      exact Finset.add_mem_add (hxs r (by simp)).2 (hm y hy)
    · exact ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) i h

theorem maskIn_powerFrom {e m : ℕ} {xs : List ℕ} {X Y : Finset (ZMod e)} (hm : MaskIn e m X)
    (hxs : ∀ r ∈ xs, r ≤ e ∧ (r : ZMod e) ∈ Y) (k : ℕ) : MaskIn e (powerFrom e m xs k) (k • Y + X) := by
  induction k with
  | zero =>
    rw [zero_nsmul, zero_add]
    exact hm
  | succ k ih =>
    rw [succ_nsmul', add_assoc]
    exact maskIn_shiftUnion ih hxs

theorem maskIn_power {e : ℕ} {xs : List ℕ} {B : Finset (ZMod e)}
    (hxs : ∀ r ∈ xs, r ≤ e ∧ (r : ZMod e) ∈ B) (k : ℕ) : MaskIn e (powerFrom e 1 xs k) (k • B) := by
  simpa using maskIn_powerFrom maskIn_one hxs k

/-- The set of a level, for the support `B` and the label `w`. -/
def fill {e : ℕ} (B : Finset (ZMod e)) (w : ZMod e) (lv : Level) : Finset (ZMod e) :=
  match lv.kind with
  | 0 => lv.r • B
  | 1 => (lv.r • B).erase (lv.r • w)
  | 2 => lv.k • B.erase w + (lv.r - lv.k) • B
  | _ => B.erase w + (lv.r - 1) • B

theorem natCast_inj {e a b : ℕ} (ha : a < e) (hb : b < e) (h : (a : ZMod e) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem levelHas_sound {e w x : ℕ} {L : List ℕ} {B : Finset (ZMod e)} {lv : Level}
    (hL : ∀ y ∈ L, y < e ∧ (y : ZMod e) ∈ B) (hnd : L.Nodup) (hw : w < e) (hx : x < e)
    (h : levelHas e w x L lv = true) : (x : ZMod e) ∈ fill B (w : ZMod e) lv := by
  have hL' : ∀ y ∈ L, y ≤ e ∧ (y : ZMod e) ∈ B := fun y hy => ⟨(hL y hy).1.le, (hL y hy).2⟩
  have hLw : ∀ y ∈ L.erase w, y ≤ e ∧ (y : ZMod e) ∈ B.erase (w : ZMod e) := by
    intro y hy
    obtain ⟨hyw, hyL⟩ := (hnd.mem_erase_iff).mp hy
    exact ⟨(hL y hyL).1.le, Finset.mem_erase.mpr
      ⟨fun hc => hyw (natCast_inj (hL y hyL).1 hw hc), (hL y hyL).2⟩⟩
  rcases lv with ⟨kind, r, k⟩
  match kind, h with
  | 0, h => exact maskIn_power hL' r x h
  | 1, h =>
    simp only [levelHas, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hbit, hne⟩ := h
    have hne' : x ≠ r * w % e := Nat.ne_of_beq_eq_false hne
    refine Finset.mem_erase.mpr ⟨fun hc => hne' (natCast_inj hx (Nat.mod_lt _ (by omega)) ?_),
      maskIn_power hL' r x hbit⟩
    rw [hc, ZMod.natCast_mod, nsmul_eq_mul, Nat.cast_mul]
  | 2, h => exact maskIn_powerFrom (maskIn_power hL' (r - k)) hLw k x h
  | n + 3, h =>
    have := maskIn_powerFrom (maskIn_power hL' (r - 1)) hLw 1 x h
    rwa [one_nsmul] at this

/-- The rational form of `valid`, with the height of the level, `δ` the value of `delta h e j`. -/
def LevelHolds (h e j : ℕ) (lv : Level) : Prop :=
  match lv.kind with
  | 0 => 1 ≤ lv.k ∧ 2 * lv.k ≤ lv.r ∧ 1 + 4 * lv.k * (delta h e j).val ≤ 2 * lv.k ∧
      (delta h e j).val + 1 / h ≤ 1 ∧
      (height h e j lv).val =
        max (lv.r * ((1 + 1 / 25) / h + 1 / 25 * (delta h e j).val) - lv.r * (1 / 25)) 0
  | 1 => 2 ≤ lv.r ∧ 2 * (delta h e j).val ≤ 1 ∧
      (lv.r : ℚ) / h + (lv.r - 1 : ℕ) * (delta h e j).val ≤ lv.r ∧
      (height h e j lv).val = max (lv.r * ((1 + 1 / 25) / h) +
        (lv.r - 1 : ℕ) * ((delta h e j).val * (1 / 25)) - lv.r * (1 / 25)) 0
  | 2 => 1 ≤ lv.k ∧ 2 * lv.k ≤ lv.r ∧ 1 + 2 * lv.k * (delta h e j).val ≤ 2 * lv.k ∧
      (lv.r : ℚ) / h + (lv.r - lv.k : ℕ) * (delta h e j).val ≤ lv.r ∧
      (height h e j lv).val = max (lv.r * ((1 + 1 / 25) / h) +
        (lv.r - lv.k : ℕ) * ((delta h e j).val * (1 / 25)) - lv.r * (1 / 25)) 0
  | 3 => 2 ≤ lv.r ∧ (delta h e j).val ≤ 1 ∧
      (lv.r : ℚ) / h + (lv.r - 1 : ℕ) * (delta h e j).val + 1 ≤ lv.r ∧
      (height h e j lv).val = max (lv.r * ((1 + 1 / 25) / h) +
        (lv.r - 1 : ℕ) * ((delta h e j).val * (1 / 25)) - (lv.r - 1 : ℕ) * (1 / 25)) 0
  | _ => False

theorem valid_sound {h e j : ℕ} {lv : Level} (hv : valid h e j lv = true) : LevelHolds h e j lv := by
  rcases lv with ⟨kind, r, k⟩
  match kind, hv with
  | 0, hv =>
    simp only [valid, Row3Caps.pairOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, NQ.le_iff,
      NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, NQ.val_divNat, val_one] at hv
    obtain ⟨⟨⟨hk, hr⟩, hδ⟩, hslope⟩ := hv
    push_cast at hδ
    refine ⟨hk, hr, by linarith, hslope, ?_⟩
    simp only [height, Row3Caps.pairHeight, NQ.val_tsub, NQ.val_nsmul, NQ.val_add, NQ.val_mul,
      val_window, val_least]
  | 1, hv =>
    simp only [valid, Row3Caps.worstOK, Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, NQ.le_iff,
      NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, NQ.val_divNat, val_one] at hv
    obtain ⟨⟨hr, hδ⟩, hslope⟩ := hv
    refine ⟨hr, hδ, hslope, ?_⟩
    simp only [height, Row3Caps.worstHeight, NQ.val_tsub, NQ.val_nsmul, NQ.val_add, NQ.val_mul,
      val_window, val_least, Nat.sub_eq]
  | 2, hv =>
    simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq, NQ.le_iff,
      NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, NQ.val_divNat, val_one] at hv
    obtain ⟨⟨⟨hk, hr⟩, hδ⟩, hslope⟩ := hv
    push_cast at hδ
    refine ⟨hk, hr, by linarith, hslope, ?_⟩
    simp only [height, NQ.val_tsub, NQ.val_nsmul, NQ.val_add, NQ.val_mul, val_window, val_least,
      Nat.sub_eq]
  | 3, hv =>
    simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, NQ.le_iff, NQ.val_add,
      NQ.val_nsmul, NQ.val_ofNat, NQ.val_divNat, val_one] at hv
    obtain ⟨⟨hr, hδ⟩, hslope⟩ := hv
    refine ⟨hr, hδ, hslope, ?_⟩
    simp only [height, NQ.val_tsub, NQ.val_nsmul, NQ.val_add, NQ.val_mul, val_window, val_least,
      Nat.sub_eq]
  | n + 4, hv => simp [valid] at hv

/-- The facts of one support `B ∋ 0` at the target `b`, with `w` the label with the most holes:
first heights `ht` and masses `m` of the occupied nonzero labels `E`. Every first height is at
least `a₀ = 1/25`, and at least the window `(1 + a₀)/h` outside `B`; a valid level's set filled
from its height floors `q` copies of a label that complement it to `b`; each mass packs above
its first height, obeys the symmetric bound when `k` copies hit `b`, and the zero label's mass
is at most `c - a₀`. -/
structure Facts (h e j : ℕ) (B : Finset (ZMod e)) (b w : ZMod e) (E : Finset ℕ)
    (ht m : ℕ → ℝ) : Prop where
  least : ∀ r ∈ E, 1 / 25 ≤ ht r
  window : ∀ r ∈ E, (r : ZMod e) ∉ B → (1 + 1 / 25) / h ≤ ht r
  tail : ∀ lv, LevelHolds h e j lv → ∀ r ∈ E, ∀ q : ℕ, 1 ≤ q → b - q • (r : ZMod e) ∈ fill B w lv →
    1 ≤ q * ht r + (height h e j lv).val
  pack : ∀ r ∈ E, m r ≤ 67 / 220 - ht r
  sym : ∀ r ∈ E, ∀ k : ℕ, 2 ≤ k → k • (r : ZMod e) = b → m r ≤ max ((67 : ℝ) / 220 - 1 / k) (1 / k - ht r)
  zero : m 0 ≤ 67 / 220 - 1 / 25

private theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [Nat.beq_eq]
  exact h

private theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

section Rows

variable {h e j b w : ℕ} {L : List ℕ} {B : Finset (ZMod e)} {E : Finset ℕ} {ht m : ℕ → ℝ}

theorem floorValue_le (hF : Facts h e j B (b : ZMod e) (w : ZMod e) E ht m)
    (hL : ∀ y ∈ L, y < e ∧ (y : ZMod e) ∈ B) (hnd : L.Nodup)
    (hBL : ∀ y ∈ B, ∃ x ∈ L, (x : ZMod e) = y) (hw : w < e) {ℓ : ℕ} (hℓ : ℓ ∈ E) (hℓe : ℓ < e)
    {c : Witness} (hc : witnessOK h e j b w L ℓ c = true) :
    ((floorValue h e j L ℓ c).val : ℝ) ≤ ht ℓ := by
  have hbase : ((base h L ℓ).val : ℝ) ≤ ht ℓ := by
    unfold base
    cases hcon : L.contains ℓ
    · rw [Bool.cond_false, val_window]
      push_cast
      refine hF.window ℓ hℓ fun hB => ?_
      obtain ⟨x, hx, hxℓ⟩ := hBL _ hB
      rw [natCast_inj (hL x hx).1 hℓe hxℓ] at hx
      rw [List.contains_iff_mem.mpr hx] at hcon
      exact Bool.noConfusion hcon
    · rw [Bool.cond_true, val_least]
      push_cast
      exact hF.least ℓ hℓ
  simp only [witnessOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  unfold floorValue
  rcases hc.1 with hq | ⟨⟨hq, hv⟩, hhas⟩
  · rw [beq_true hq, Bool.cond_true]
    exact hbase
  · rw [beq_false (by omega), Bool.cond_false, NQ.val_max, NQ.val_divNat, NQ.val_tsub, val_one]
    push_cast
    refine max_le hbase ?_
    have hxlt : Nat.mod (Nat.add b (Nat.mul c.q (Nat.sub e ℓ))) e < e := Nat.mod_lt _ (by omega)
    have hx := levelHas_sound hL hnd hw hxlt hhas
    have hxb : ((Nat.mod (Nat.add b (Nat.mul c.q (Nat.sub e ℓ))) e : ℕ) : ZMod e) =
        (b : ZMod e) - c.q • (ℓ : ZMod e) := by
      rw [show Nat.mod (Nat.add b (Nat.mul c.q (Nat.sub e ℓ))) e = (b + c.q * (e - ℓ)) % e
        from rfl, ZMod.natCast_mod, nsmul_eq_mul]
      push_cast [Nat.cast_sub hℓe.le, ZMod.natCast_self]
      ring
    rw [hxb] at hx
    have ht := hF.tail _ (valid_sound hv) ℓ hℓ c.q hq hx
    have hq' : (0 : ℝ) < c.q := by exact_mod_cast hq
    rw [div_le_iff₀ hq']
    rcases le_total ((height h e j c.lv).val : ℝ) 1 with hH | hH
    · rw [max_eq_left (by linarith)]
      linarith
    · rw [max_eq_right (by linarith)]
      nlinarith [hF.least ℓ hℓ]

theorem width_ge (hF : Facts h e j B (b : ZMod e) (w : ZMod e) E ht m)
    (hL : ∀ y ∈ L, y < e ∧ (y : ZMod e) ∈ B) (hnd : L.Nodup)
    (hBL : ∀ y ∈ B, ∃ x ∈ L, (x : ZMod e) = y) (hw : w < e) {ℓ : ℕ} (hℓ : ℓ ∈ E) (hℓe : ℓ < e)
    {c : Witness} (hc : witnessOK h e j b w L ℓ c = true) :
    m ℓ ≤ ((width h e j L ℓ c).val : ℝ) := by
  have hf := floorValue_le hF hL hnd hBL hw hℓ hℓe hc
  simp only [witnessOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  unfold width
  rcases hc.2 with hs | ⟨hs, hsb⟩
  · rw [beq_true hs, Bool.cond_true, NQ.val_tsub, val_cut]
    push_cast
    exact (hF.pack ℓ hℓ).trans ((sub_le_sub_left hf _).trans (le_max_left _ _))
  · rw [beq_false (by omega), Bool.cond_false, NQ.val_max, NQ.val_tsub, NQ.val_tsub,
      NQ.val_ofFrac _ (by omega), val_cut]
    push_cast
    have hhit : c.sym • (ℓ : ZMod e) = (b : ZMod e) := by
      have hb : ((Nat.mod (Nat.mul c.sym ℓ) e : ℕ) : ZMod e) = (b : ZMod e) := congrArg _ hsb
      rw [← hb, nsmul_eq_mul, ← Nat.cast_mul]
      exact (ZMod.natCast_mod _ _).symm
    exact (hF.sym ℓ hℓ c.sym hs hhit).trans (max_le_max (le_max_left _ _)
      ((sub_le_sub_left hf _).trans (le_max_left _ _)))

theorem widthSum_ge (hF : Facts h e j B (b : ZMod e) (w : ZMod e) E ht m)
    (hL : ∀ y ∈ L, y < e ∧ (y : ZMod e) ∈ B) (hnd : L.Nodup)
    (hBL : ∀ y ∈ B, ∃ x ∈ L, (x : ZMod e) = y) (hw : w < e) :
    ∀ (cs : List Witness) (ℓ : ℕ), witnessesOK h e j b w L ℓ cs = true → ℓ + cs.length ≤ e →
      ∑ r ∈ Finset.Ico ℓ (ℓ + cs.length), (if r ∈ E then m r else 0) ≤
        ((widthSum h e j L ℓ cs).val : ℝ) := by
  intro cs
  induction cs with
  | nil =>
    intro ℓ _ _
    simp [widthSum, NQ.val_ofNat]
  | cons c cs ih =>
    intro ℓ hok hlen
    simp only [witnessesOK, Bool.and_eq_true] at hok
    simp only [List.length_cons] at hlen ⊢
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), widthSum, NQ.val_add, Rat.cast_add,
      show ℓ + (cs.length + 1) = ℓ + 1 + cs.length by omega]
    refine add_le_add ?_ (ih (ℓ + 1) hok.2 (by omega))
    split_ifs with hℓ
    · exact width_ge hF hL hnd hBL hw hℓ (by omega) hok.1
    · exact_mod_cast NQ.val_nonneg _

theorem rowOK_sound (hF : Facts h e j B (b : ZMod e) (w : ZMod e) E ht m)
    (hL : ∀ y ∈ L, y < e ∧ (y : ZMod e) ∈ B) (hnd : L.Nodup)
    (hBL : ∀ y ∈ B, ∃ x ∈ L, (x : ZMod e) = y) (hw : w < e) (he : 0 < e)
    (hE : E ⊆ Finset.Ioo 0 e) {cs : List Witness} (hrow : rowOK h e j b w L cs = true) :
    ∑ r ∈ insert 0 E, m r ≤ 3 / 55 * e := by
  simp only [rowOK, Bool.and_eq_true, Nat.beq_eq, Nat.sub_eq, NQ.le_iff, NQ.val_add,
    NQ.val_tsub, NQ.val_nsmul, val_cut, val_least, val_mu] at hrow
  obtain ⟨⟨hlen, hok⟩, htot⟩ := hrow
  have h0 : (0 : ℕ) ∉ E := fun h0 => by simpa using hE h0
  have hsum := widthSum_ge hF hL hnd hBL hw cs 1 hok (by omega)
  rw [hlen, show 1 + (e - 1) = e by omega, Finset.sum_ite_mem,
    show Finset.Ico 1 e ∩ E = E from Finset.inter_eq_right.mpr fun r hr => by
      have := Finset.mem_Ioo.mp (hE hr)
      exact Finset.mem_Ico.mpr ⟨this.1, this.2⟩] at hsum
  rw [Finset.sum_insert h0]
  have htot' := (Rat.cast_le (K := ℝ)).mpr htot
  push_cast at htot'
  have hz := hF.zero
  rw [max_eq_left (by norm_num)] at htot'
  linarith

theorem rowsOK_mem {h e j b : ℕ} {L : List ℕ} : ∀ (ws : List ℕ) (rows : List (List Witness)),
    rowsOK h e j b L ws rows = true → ∀ w ∈ ws, ∃ cs, rowOK h e j b w L cs = true
  | [], [], _ => by simp
  | w :: ws, cs :: rows, hok => by
    simp only [rowsOK, Bool.and_eq_true] at hok
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨cs, hok.1⟩
    · exact rowsOK_mem ws rows hok.2 v hv
  | [], _ :: _, hok => by simp [rowsOK] at hok
  | _ :: _, [], hok => by simp [rowsOK] at hok

end Rows

/-- A closed support adds no residues: `|2 B| ≤ |B|`. -/
theorem card_two_nsmul_le {e : ℕ} {L : List ℕ} {B : Finset (ZMod e)} (hc : closed e L = true)
    (hL : ∀ y ∈ L, (y : ZMod e) ∈ B) (hBL : ∀ y ∈ B, ∃ x ∈ L, (x : ZMod e) = y) :
    (2 • B).card ≤ B.card := by
  apply Finset.card_le_card
  intro z hz
  rw [two_nsmul] at hz
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨x₁, hx₁, rfl⟩ := hBL _ hy₁
  obtain ⟨x₂, hx₂, rfl⟩ := hBL _ hy₂
  have hmem := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hc x₁ hx₁) x₂ hx₂)
  have := hL _ hmem
  rwa [show Nat.mod (Nat.add x₁ x₂) e = (x₁ + x₂) % e from rfl, ZMod.natCast_mod,
    Nat.cast_add] at this

theorem misses_true {h e b : ℕ} {xs : List ℕ} {B : Finset (ZMod e)}
    (hb : (b : ZMod e) ∉ h • B) (h0 : (0 : ZMod e) ∈ B)
    (hxs : ∀ x ∈ xs, x < e ∧ (x : ZMod e) ∈ B) : misses h e b xs = true := by
  unfold misses
  cases hbit : Nat.testBit (powerFrom e 1 (0 :: xs) h) b
  · rfl
  · refine absurd (maskIn_power (fun y hy => ?_) h b hbit) hb
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨Nat.zero_le _, by simpa using h0⟩
    · exact ⟨(hxs y hy).1.le, (hxs y hy).2⟩

/-- Every decreasing list `rs.reverse ++ ys` of residues of `B` is found by `extend` from `ys`. -/
theorem mem_extend {h e b : ℕ} {B : Finset (ZMod e)} (hb : (b : ZMod e) ∉ h • B)
    (h0 : (0 : ZMod e) ∈ B) : ∀ (rs ys : List ℕ), ys ≠ [] → (rs.reverse ++ ys).Pairwise (· > ·) →
      (∀ x ∈ rs.reverse ++ ys, x < e ∧ (x : ZMod e) ∈ B) →
      rs.reverse ++ ys ∈ extend h e b rs.length ys := by
  intro rs
  induction rs with
  | nil =>
    intro ys _ _ _
    simp [extend]
  | cons r rs ih =>
    intro ys hys hpw hmem
    have heq : (r :: rs).reverse ++ ys = rs.reverse ++ (r :: ys) := by simp
    rw [heq] at hpw hmem ⊢
    have hrest := ih (r :: ys) (List.cons_ne_nil _ _) hpw hmem
    obtain ⟨hr, -⟩ := List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1
    obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil hys
    have hry : y < r := hr y (by simp)
    have hre : r < e := (hmem r (by simp)).1
    simp only [List.length_cons, extend, List.headD_cons, List.mem_flatMap]
    refine ⟨r, List.mem_range'_1.mpr ⟨by omega, by simp only [Nat.sub_eq]; omega⟩, ?_⟩
    rw [misses_true hb h0 fun x hx => hmem x (List.mem_append_right _ hx), Bool.cond_true]
    exact hrest

/-- A checked chunk lists every support at its target with its least label in range, and each
listed support is valid. -/
theorem chunkOK_sound {h e j : ℕ} {c : Chunk} (hc : chunkOK h e j c = true)
    {B : Finset (ZMod e)} (hb : (c.target : ZMod e) ∉ h • B) (h0 : (0 : ZMod e) ∈ B)
    {rs : List ℕ} {x : ℕ} (hx : c.lo ≤ x ∧ x < c.lo + c.n) (hlen : rs.length = j - 2)
    (hpw : (rs.reverse ++ [x]).Pairwise (· > ·))
    (hmem : ∀ y ∈ rs.reverse ++ [x], y < e ∧ (y : ZMod e) ∈ B) :
    ∃ s ∈ c.supports, s.labels = rs.reverse ++ [x] ∧ supportOK h e j c.target s = true := by
  simp only [chunkOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hcov, hsup⟩ := hc
  have hroot := misses_true hb h0 (xs := [x]) fun y hy => hmem y (List.mem_append_right _ hy)
  have hcx := hcov x (List.mem_range'_1.mpr hx)
  rw [hroot, Bool.not_true, Bool.false_or, List.all_eq_true] at hcx
  have hext := mem_extend hb h0 rs [x] (List.cons_ne_nil _ _) hpw hmem
  rw [hlen] at hext
  obtain ⟨s, hs, hlab⟩ := List.any_eq_true.mp (hcx _ hext)
  exact ⟨s, hs, beq_iff_eq.mp hlab, hsup s hs⟩

/-- The decreasing list of the nonzero residues of `B`. -/
noncomputable def labelsOf {e : ℕ} (B : Finset (ZMod e)) : List ℕ :=
  ((B.erase 0).image ZMod.val).sort (· ≥ ·)

theorem mem_labelsOf {e : ℕ} [NeZero e] {B : Finset (ZMod e)} {x : ℕ} :
    x ∈ labelsOf B ↔ ∃ y ∈ B, y ≠ 0 ∧ y.val = x := by
  simp only [labelsOf, Finset.mem_sort, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    exact ⟨y, hy, hy0, rfl⟩
  · rintro ⟨y, hy, hy0, rfl⟩
    exact ⟨y, ⟨hy0, hy⟩, rfl⟩

/-- **A checked case.** Let `B ∋ 0` have `j ≥ 2` residues with `2 j ≤ |2 B| + 1`, let the
normalized target `t` miss `h B`, and let `w ∈ B`. Given the facts of the row, the masses of the
occupied labels total at most `μ e`. -/
theorem caseOK_sound {cs : Case} (hc : caseOK cs = true)
    (hk : ∀ k ∈ cs.chunks, chunkOK cs.h cs.e cs.j k = true) [NeZero cs.e] {t : ℕ}
    (ht : t ∈ cs.targets) {B : Finset (ZMod cs.e)} {w : ZMod cs.e} {E : Finset ℕ}
    {hts m : ℕ → ℝ} (h0 : (0 : ZMod cs.e) ∈ B) (hcard : B.card = cs.j) (hw : w ∈ B)
    (hb : (t : ZMod cs.e) ∉ cs.h • B) (hgrow : 2 * cs.j ≤ (2 • B).card + 1)
    (hE : E ⊆ Finset.Ioo 0 cs.e) (hF : Facts cs.h cs.e cs.j B t w E hts m) :
    ∑ r ∈ insert 0 E, m r ≤ 3 / 55 * cs.e := by
  simp only [caseOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hc
  obtain ⟨⟨hj, -⟩, hcov⟩ := hc
  set xs := labelsOf B with hxs
  have hxsB : ∀ x ∈ xs, 0 < x ∧ x < cs.e ∧ (x : ZMod cs.e) ∈ B := by
    intro x hx
    obtain ⟨y, hy, hy0, rfl⟩ := mem_labelsOf.mp hx
    exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero y).mpr hy0), ZMod.val_lt y,
      by rwa [ZMod.natCast_zmod_val]⟩
  have hpw : xs.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
  have hlen : xs.length = cs.j - 1 := by
    rw [hxs, labelsOf, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective _),
      Finset.card_erase_of_mem h0, hcard]
  set L := 0 :: xs with hLdef
  have hL : ∀ y ∈ L, y < cs.e ∧ (y : ZMod cs.e) ∈ B := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨Nat.pos_of_ne_zero (NeZero.ne _), by simpa using h0⟩
    · exact ⟨(hxsB y hy).2.1, (hxsB y hy).2.2⟩
  have hnd : L.Nodup := List.nodup_cons.mpr ⟨fun h0 => (hxsB 0 h0).1.ne rfl,
    (hpw.imp fun h => ne_of_gt h)⟩
  have hBL : ∀ y ∈ B, ∃ x ∈ L, (x : ZMod cs.e) = y := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨0, List.mem_cons_self, by rw [hy0, Nat.cast_zero]⟩
    · exact ⟨y.val, List.mem_cons_of_mem _ (mem_labelsOf.mpr ⟨y, hy, hy0, rfl⟩),
        ZMod.natCast_zmod_val y⟩
  -- The least label of `B` lies in a chunk at the target `t`.
  have hne : xs ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  set x := xs.getLast hne
  have hsplit : xs.dropLast.reverse.reverse ++ [x] = xs := by
    rw [List.reverse_reverse]
    exact List.dropLast_concat_getLast hne
  have hxmem := hxsB x (List.getLast_mem hne)
  obtain ⟨k, hk', hkx⟩ := List.any_eq_true.mp
    (hcov t ht x (List.mem_range'_1.mpr ⟨hxmem.1, by simp only [Nat.sub_eq]; omega⟩))
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, Nat.add_eq] at hkx
  obtain ⟨⟨hkt, hlo⟩, hhi⟩ := hkx
  rw [← hkt] at hb
  obtain ⟨s, -, hlab, hs⟩ := chunkOK_sound (hk k hk') hb h0 ⟨hlo, hhi⟩
    (rs := xs.dropLast.reverse) (by simp [hlen]; omega) (by rw [hsplit]; exact hpw)
    (by rw [hsplit]; exact fun y hy => ⟨(hxsB y hy).2.1, (hxsB y hy).2.2⟩)
  rw [hsplit] at hlab
  rw [hkt] at hs
  simp only [supportOK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, hlab] at hs
  rcases hs with ⟨-, hcl⟩ | hrows
  · have := card_two_nsmul_le hcl (fun y hy => (hL y hy).2) hBL
    omega
  · obtain ⟨cs', hrow⟩ := rowsOK_mem (L := L) L s.rows hrows w.val (by
      by_cases hw0 : w = 0
      · rw [hw0, ZMod.val_zero]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_labelsOf.mpr ⟨w, hw, hw0, rfl⟩))
    rw [← ZMod.natCast_zmod_val w] at hF
    exact rowOK_sound hF hL hnd hBL (ZMod.val_lt w) (Nat.pos_of_ne_zero (NeZero.ne _)) hE hrow

/-- Every nonzero residue `b` with `gcd(e, 60060) ∣ b` is a unit times a target. -/
theorem normalOK_sound {e : ℕ} [NeZero e] {targets : List ℕ} (hn : normalOK e targets = true)
    {b : ZMod e} (hb : b ≠ 0) (hdiv : Nat.gcd 60060 e ∣ b.val) :
    ∃ u : ℕ, IsUnit (u : ZMod e) ∧ ((u : ZMod e) * b).val ∈ targets := by
  have hv : 1 ≤ b.val ∧ b.val < 1 + Nat.sub e 1 := by
    have := ZMod.val_lt b
    exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero b).mpr hb),
      by rw [show Nat.sub e 1 = e - 1 from rfl]; omega⟩
  have h := List.all_eq_true.mp hn b.val (List.mem_range'_1.mpr hv)
  rw [Bool.or_eq_true] at h
  rcases h with hm | hu
  · rw [Bool.not_eq_true'] at hm
    exact absurd (Nat.mod_eq_zero_of_dvd hdiv) (Nat.ne_of_beq_eq_false hm)
  · obtain ⟨u, -, hu⟩ := List.any_eq_true.mp hu
    rw [Bool.and_eq_true, Nat.beq_eq] at hu
    refine ⟨u, (ZMod.isUnit_iff_coprime u e).mpr hu.1, ?_⟩
    have hub : (u : ZMod e) * b = ((u * b.val : ℕ) : ZMod e) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hub, ZMod.val_natCast]
    exact List.contains_iff_mem.mp hu.2

end Erdos361.Certificates.Row3Supports
