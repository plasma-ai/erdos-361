module

public import Erdos361.Certificates.A15Powers.Supports
import Erdos361.Certificates.A15Powers.Data
import Erdos361.Certificates.A15Powers.Sound
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exceptional supports and low-scale widths for the ordinary sixfold gate -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- The order-16 gate at the geometric anchor with the smaller floor `1/135`. -/
def sixAnchor : Gate :=
  { six with
    scaleLo := NQ.ofFrac 1 135
    cutoff := NQ.ofFrac 921 3080
    total := NQ.ofFrac 61349 83160 }

private theorem sixAnchorRows_ok : certificateOK sixAnchor sixRows = true := by
  decide +kernel

/-- The existing order-16 width witnesses also give the anchor cap at floor `1/135`. -/
theorem sixAnchor_score {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < 16)
    (hcore : coreOK sixAnchor x y = true) {w : ℕ → ℝ}
    (hw : WidthRows sixAnchor [0, x, y] w) :
    ((List.range 16).map w).sum / 16 ≤ 61349 / 1330560 := by
  have h := certificateOK_sound sixAnchorRows_ok hx hxy hy hcore hw
  change ((List.range 16).map w).sum ≤ ((NQ.ofFrac 61349 83160).val : ℝ) at h
  rw [NQ.val_ofFrac _ (by norm_num)] at h
  norm_num at h
  linarith

private theorem power_mono {e : ℕ} {A B : List ℕ} (hAB : A ⊆ B) (h : ℕ) :
    power e A h ⊆ power e B h := by
  induction h with
  | zero =>
    intro r hr
    exact hr
  | succ h ih =>
    intro r hr
    simp only [power, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at hr ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := hr
    exact ⟨x, ih hx, y, hAB hy, rfl⟩

/-- A cyclic shift of the first `e` bits. -/
def rotateBits (e r bits : ℕ) : ℕ :=
  ((bits <<< r) ||| (bits >>> (e - r))) % 2 ^ e

private theorem rotateBits_sound {e r bits b : ℕ} (hr : r < e)
    (hb : (rotateBits e r bits).testBit b = true) :
    ∃ x, bits.testBit x = true ∧ (x + r) % e = b := by
  simp only [rotateBits, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb.2 with ⟨hbr, h⟩ | h
  · exact ⟨b - r, h, by rw [Nat.sub_add_cancel hbr, Nat.mod_eq_of_lt hb.1]⟩
  · exact ⟨e - r + b, h, by
      rw [show e - r + b + r = e + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb.1]⟩

/-- The union of the cyclic shifts by the input labels. -/
def shiftUnion (e bits : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun r m => rotateBits e r bits ||| m) 0

private theorem shiftUnion_sound {e bits b : ℕ} {xs : List ℕ} (hxs : ∀ r ∈ xs, r < e)
    (hb : (shiftUnion e bits xs).testBit b = true) :
    ∃ r ∈ xs, ∃ x, bits.testBit x = true ∧ (x + r) % e = b := by
  induction xs with
  | nil => simp [shiftUnion] at hb
  | cons r xs ih =>
    change (rotateBits e r bits ||| shiftUnion e bits xs).testBit b = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h | h
    · exact ⟨r, by simp, rotateBits_sound (hxs r (by simp)) h⟩
    · obtain ⟨q, hq, x, hx, hsum⟩ := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, x, hx, hsum⟩

/-- The bit mask of the specified quotient power. -/
def powerMask (e : ℕ) (xs : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => shiftUnion e (powerMask e xs k) xs

private theorem powerMask_sound {e b : ℕ} {xs : List ℕ} (hxs : ∀ r ∈ xs, r < e) (k : ℕ)
    (h : (powerMask e xs k).testBit b = true) : b ∈ power e xs k := by
  induction k generalizing b with
  | zero =>
    change (2 ^ 0).testBit b = true at h
    rw [Nat.testBit_two_pow] at h
    exact List.mem_singleton.mpr (of_decide_eq_true h).symm
  | succ k ih =>
    obtain ⟨r, hr, x, hx, hsum⟩ := shiftUnion_sound hxs h
    simp only [power, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact ⟨x, ih hx, r, hr, hsum⟩

/-- Descending lists of the nonzero labels of a target-omitting pure input. -/
def powerLevels (arity e b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (powerLevels arity e b k).flatMap fun xs =>
    let first := xs.headD 0 + 1
    ((List.range' first (e - first)).filter fun x => !((powerMask e (0 :: x :: xs) arity).testBit b)).map
      fun x => x :: xs

/-- Every descending support whose chosen power omits the target is in its level. -/
theorem mem_powerLevels {arity e b : ℕ} {xs : List ℕ} (hxs : xs.Pairwise (· > ·))
    (hbound : ∀ x ∈ xs, 0 < x ∧ x < e) (hmiss : b ∉ power e (0 :: xs) arity) :
    xs ∈ powerLevels arity e b xs.length := by
  induction xs with
  | nil => simp [powerLevels]
  | cons x xs ih =>
    obtain ⟨hxall, hxs⟩ := List.pairwise_cons.mp hxs
    have hx := hbound x (by simp)
    have h₀ : xs.headD 0 < x := by
      cases xs with
      | nil => exact hx.1
      | cons y ys => exact hxall y (by simp)
    have hsub : 0 :: xs ⊆ 0 :: x :: xs := by
      intro y hy
      rcases List.mem_cons.mp hy with he | he
      · subst y
        simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
    have hrest := ih hxs (fun y hy => hbound y (List.mem_cons_of_mem _ hy))
      (fun h => hmiss (power_mono hsub arity h))
    have hcore (z : ℕ) (hz : z ∈ 0 :: x :: xs) : z < e := by
      rcases List.mem_cons.mp hz with h | h
      · omega
      · exact (hbound z h).2
    have hbit : (powerMask e (0 :: x :: xs) arity).testBit b = false :=
      Bool.eq_false_iff.mpr fun h => hmiss (powerMask_sound hcore arity h)
    simp only [List.length_cons, powerLevels, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨xs, hrest, x, ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩,
      by simp [hbit]⟩, rfl⟩

/-- The support levels of the sixth word. -/
abbrev sixLevels := powerLevels 6

/-- Every descending support whose sixth power omits the target is in its level. -/
theorem mem_sixLevels {e b : ℕ} {xs : List ℕ} (hxs : xs.Pairwise (· > ·))
    (hbound : ∀ x ∈ xs, 0 < x ∧ x < e) (hmiss : b ∉ power e (0 :: xs) 6) :
    xs ∈ sixLevels e b xs.length := mem_powerLevels hxs hbound hmiss

private theorem nine_empty : sixLevels 9 3 1 = [] := by decide +kernel

private theorem sixteen_empty : sixLevels 16 4 2 = [] := by decide +kernel

private theorem twentySevenThree_empty : sixLevels 27 3 4 = [] := by decide +kernel

private theorem twentySevenNine_empty : sixLevels 27 9 4 = [] := by decide +kernel

/-- The normalized rank-two support at order nine always reaches the target. -/
theorem six_nine_hits {xs : List ℕ} (hsize : xs.length = 1) (hxs : xs.Pairwise (· > ·))
    (hbound : ∀ x ∈ xs, 0 < x ∧ x < 9) : 3 ∈ power 9 (0 :: xs) 6 := by
  by_contra h
  have hc := mem_sixLevels hxs hbound h
  rw [hsize, nine_empty] at hc
  exact List.not_mem_nil hc

/-- At order sixteen a rank-three input can't omit normalized target four. -/
theorem six_sixteen_hits_four {xs : List ℕ} (hsize : xs.length = 2) (hxs : xs.Pairwise (· > ·))
    (hbound : ∀ x ∈ xs, 0 < x ∧ x < 16) : 4 ∈ power 16 (0 :: xs) 6 := by
  by_contra h
  have hc := mem_sixLevels hxs hbound h
  rw [hsize, sixteen_empty] at hc
  exact List.not_mem_nil hc

/-- The normalized rank-five support at order twenty-seven reaches either allowed target. -/
theorem six_twentySeven_hits {xs : List ℕ} (hsize : xs.length = 4) (hxs : xs.Pairwise (· > ·))
    (hbound : ∀ x ∈ xs, 0 < x ∧ x < 27) {b : ℕ} (hb : b = 3 ∨ b = 9) :
    b ∈ power 27 (0 :: xs) 6 := by
  by_contra h
  have hc := mem_sixLevels hxs hbound h
  rw [hsize] at hc
  rcases hb with rfl | rfl
  · rw [twentySevenThree_empty] at hc
    exact List.not_mem_nil hc
  · rw [twentySevenNine_empty] at hc
    exact List.not_mem_nil hc

/-- Rank-three target-omitting inputs at order sixteen are precisely eligible for the width check. -/
theorem sixAnchor_core (x y : Fin 16) (hx : 0 < x.val) (hxy : x.val < y.val)
    (hmiss : 8 ∉ power 16 [0, x.val, y.val] 6) : coreOK sixAnchor x.val y.val = true := by
  revert x y
  decide +kernel

/-- Unit normalizations for the nonzero targets divisible by three at order nine. -/
theorem six_nine_normalize (b : Fin 9) (hb : 0 < b.val) (hdiv : b.val % 3 = 0) :
    ∃ u : Fin 9, u.val.Coprime 9 ∧ (u.val * b.val) % 9 = 3 := by
  revert b
  decide +kernel

/-- Unit normalizations for the nonzero targets divisible by four at order sixteen. -/
theorem six_sixteen_normalize (b : Fin 16) (hb : 0 < b.val) (hdiv : b.val % 4 = 0) :
    ∃ u : Fin 16, u.val.Coprime 16 ∧ ((u.val * b.val) % 16 = 4 ∨ (u.val * b.val) % 16 = 8) := by
  revert b
  decide +kernel

/-- Unit normalizations for the nonzero targets divisible by three at order twenty-seven. -/
theorem six_twentySeven_normalize (b : Fin 27) (hb : 0 < b.val) (hdiv : b.val % 3 = 0) :
    ∃ u : Fin 27, u.val.Coprime 27 ∧ ((u.val * b.val) % 27 = 3 ∨ (u.val * b.val) % 27 = 9) := by
  revert b
  decide +kernel

end Erdos361.Certificates.A15Powers
