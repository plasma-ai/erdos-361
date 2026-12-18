module

public import Erdos361.Certificates.Cert11A.Checker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of the labeled phase-path checker

A host walk covers the host of its label by its components. On a segment the scale of a
seat lies strictly between `seatLo` and `seatHi`, so a seat in the host is permitted and a
top seat straddles `σ`; the window's ends keep the run inside the window. So every possible
count of a vertex is at most its cap, and `pathMax` bounds the total under the pair rule.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

open Wedge

private theorem min_le_mul {x lo hi : ℝ} (c : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x := by
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi hc)

private theorem mul_le_max {x lo hi : ℝ} (c : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hhi hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hlo hc).trans (le_max_left _ _)

private theorem sign_eq (v : ℕ) : (sign v : ℝ) = 1 ∨ (sign v : ℝ) = -1 := by
  unfold sign
  split_ifs <;> simp

/-- On a segment, over the box, the scale of a seat lies strictly between `seatLo` and
`seatHi`. -/
theorem seat_mem {B : Box} {a β θ : ℝ} {u w : ℚ} (hu : (u : ℝ) < θ) (hw : θ < w)
    (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1) (hpos : (0 : ℝ) < B.a0) (hb0 : (B.b0 : ℝ) ≤ β)
    (hb1 : β ≤ B.b1) (v : ℕ) (i : ℤ) :
    (seatLo B v i u w : ℝ) < seat a β θ v i ∧ seat a β θ v i < seatHi B v i u w := by
  have ha : 0 < a := hpos.trans_le ha0
  set s : ℝ := ((sign v : ℤ) : ℝ)
  set k : ℝ := ((v / 2 : ℕ) : ℝ)
  have hβlo := min_le_mul (-(s * k)) hb0 hb1
  have hβhi := mul_le_max (-(s * k)) hb0 hb1
  have hq : min (s * u + i) (s * w + i) < s * θ + i ∧ s * θ + i < max (s * u + i) (s * w + i) := by
    obtain hs | hs : s = 1 ∨ s = -1 := sign_eq v <;> rw [hs] <;> constructor
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlo := min_le_mul (min (s * u + i) (s * w + i)) ha0 ha1
  have hhi := mul_le_max (max (s * u + i) (s * w + i)) ha0 ha1
  have h₁ := mul_lt_mul_of_pos_right hq.1 ha
  have h₂ := mul_lt_mul_of_pos_right hq.2 ha
  simp only [seatLo, seatHi, seat]
  push_cast [Rat.cast_min, Rat.cast_max]
  constructor <;> nlinarith [mul_comm a (min (s * u + i) (s * w + i)),
    mul_comm a (max (s * u + i) (s * w + i))]

/-- Scales increase with the seat. -/
theorem seat_le_seat {a β θ : ℝ} (ha : 0 ≤ a) (v : ℕ) {i i' : ℤ} (h : i ≤ i') :
    seat a β θ v i ≤ seat a β θ v i' := by
  unfold seat
  have : (i : ℝ) ≤ i' := by exact_mod_cast h
  nlinarith

namespace Path

variable {Φ : Path} {B : Box}

/-- A walk covers by its components the points after its start that no hole of the label
contains. -/
theorem walk_cover {χ : ℕ} {items : List Item} :
    ∀ {pos : ℚ} {incl : Bool}, Φ.walk B χ pos incl items = true → ∀ {x : ℝ},
      ((pos : ℝ) < x ∨ ((pos : ℝ) = x ∧ incl = false)) → x ≤ Φ.cutoff →
      (∀ (c : ℕ) (l r : ℚ), Φ.hole B χ c = some (l, r) → ¬((l : ℝ) < x ∧ x < r)) →
      ∃ x' y' : ℚ, Item.comp x' y' ∈ items ∧ (x' : ℝ) ≤ x ∧ x ≤ y' := by
  induction items with
  | nil =>
    intro pos incl h x hx hσ _
    simp only [walk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exfalso
    rcases h with h | ⟨hi, h⟩
    · have : (Φ.cutoff : ℝ) < pos := by exact_mod_cast h
      rcases hx with hx | ⟨hx, -⟩ <;> linarith
    · have : (Φ.cutoff : ℝ) ≤ pos := by exact_mod_cast h
      rcases hx with hx | ⟨-, hf⟩
      · linarith
      · simp [hi] at hf
  | cons it rest ih =>
    intro pos incl h x hx hσ hh
    cases it with
    | comp x' y' =>
      simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hx', -⟩, h⟩ := h
      by_cases hxy : x ≤ y'
      · refine ⟨x', y', List.mem_cons_self, ?_, hxy⟩
        have : (x' : ℝ) ≤ pos := by exact_mod_cast hx'
        rcases hx with hx | ⟨hx, -⟩ <;> linarith
      · obtain ⟨x'', y'', hm, h₁, h₂⟩ := ih h (Or.inl (lt_of_not_ge hxy)) hσ hh
        exact ⟨x'', y'', List.mem_cons_of_mem _ hm, h₁, h₂⟩
    | hole c =>
      simp only [walk] at h
      split at h
      · rename_i l r hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨hl, h⟩ := h
        by_cases hxr : x < r
        · refine absurd ⟨?_, hxr⟩ (hh c l r hc)
          rcases hl with hl | ⟨hi, hl⟩
          · have : (l : ℝ) < pos := by exact_mod_cast hl
            rcases hx with hx | ⟨hx, -⟩ <;> linarith
          · have : (l : ℝ) ≤ pos := by exact_mod_cast hl
            rcases hx with hx | ⟨-, hf⟩
            · linarith
            · simp [hi] at hf
        · have hrx : (r : ℝ) < x ∨ ((r : ℝ) = x ∧ false = false) := by
            rcases (not_lt.mp hxr).lt_or_eq with h' | h'
            · exact Or.inl h'
            · exact Or.inr ⟨h', rfl⟩
          obtain ⟨x'', y'', hm, h₁, h₂⟩ := ih h hrx hσ hh
          exact ⟨x'', y'', List.mem_cons_of_mem _ hm, h₁, h₂⟩
      · simp at h

/-- A point of the host lies in a component of the walk of its label. -/
theorem host_cover {χ : ℕ} {items : List Item} (h : Φ.walk B χ B.a0 false items = true)
    {x : ℝ} (hx : Φ.InHost B χ x) : ∃ x' y' : ℚ, Item.comp x' y' ∈ items ∧ (x' : ℝ) ≤ x ∧ x ≤ y' :=
  walk_cover h (hx.1.lt_or_eq.imp id fun h => ⟨h, rfl⟩) hx.2.1 hx.2.2

variable {c : Cert}

theorem runDown_ge {η v : ℕ} {u w : ℚ} :
    ∀ {k n : ℕ} {i : ℤ}, k ≤ n → (∀ j < k, permits (c.hosts.getD (Φ.label η v (i - j)) [])
      (seatLo c.box v (i - j) u w) (seatHi c.box v (i - j) u w) = true) →
      k ≤ Φ.runDown c η v u w n i
  | 0, _, _, _, _ => Nat.zero_le _
  | k + 1, n + 1, i, hk, hp => by
    have h0 := hp 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, sub_zero] at h0
    simp only [runDown, h0, ↓reduceIte]
    have := runDown_ge (k := k) (n := n) (i := i - 1) (by omega) fun j hj => by
      have := hp (j + 1) (by omega)
      rwa [show i - ((j + 1 : ℕ) : ℤ) = i - 1 - j by push_cast; ring] at this
    omega

theorem le_capFrom {η v : ℕ} {u w : ℚ} {lo i : ℤ} {k : ℕ}
    (hs : (decide (seatLo c.box v i u w < Φ.cutoff) &&
      decide (Φ.cutoff < seatHi c.box v (i + 1) u w)) = true)
    (hk : k ≤ Φ.runDown c η v u w (i - lo).toNat i) :
    ∀ {n : ℕ} {i₀ : ℤ}, i₀ ≤ i → i < i₀ + n → k ≤ Φ.capFrom c η v u w lo n i₀
  | 0, _, h₁, h₂ => by omega
  | n + 1, i₀, h₁, h₂ => by
    simp only [capFrom]
    rcases h₁.eq_or_lt with rfl | h
    · simp only [hs, ↓reduceIte]
      exact le_max_of_le_left hk
    · exact le_max_of_le_right (le_capFrom hs hk (by omega) (by push_cast at h₂; omega))

/-- Every possible count of a vertex on a segment is at most its cap. -/
theorem count_le_cap {a β θ : ℝ} {η v : ℕ} {u w : ℚ} (hu : (u : ℝ) < θ) (hw : θ < w)
    (ha0 : (c.box.a0 : ℝ) ≤ a) (ha1 : a ≤ c.box.a1) (hpos : (0 : ℝ) < c.box.a0)
    (hb0 : (c.box.b0 : ℝ) ≤ β) (hb1 : β ≤ c.box.b1) (hm : 0 < Φ.labels)
    (hwalk : ∀ χ < Φ.labels, Φ.walk c.box χ c.box.a0 false (c.hosts.getD χ []) = true)
    (hends : Φ.endsOK c v u w = true) {k : ℕ}
    (hk : k = 0 ∨ ∃ i : ℤ, seat a β θ v i ≤ Φ.cutoff ∧ (Φ.cutoff : ℝ) ≤ seat a β θ v (i + 1) ∧
      ∀ j < k, Φ.InHost c.box (Φ.label η v (i - j)) (seat a β θ v (i - j))) :
    k ≤ Φ.cap c η v u w := by
  rcases hk with rfl | ⟨i, hi₁, hi₂, hrun⟩
  · exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Nat.zero_le _
  have ha : 0 ≤ a := hpos.le.trans ha0
  have hmem := fun i => seat_mem hu hw ha0 ha1 hpos hb0 hb1 v i (a := a) (β := β)
  simp only [endsOK, Bool.and_eq_true, decide_eq_true_eq] at hends
  obtain ⟨hlo, hhi⟩ := hends
  set lo := (c.window v).1
  set hi := (c.window v).2
  have hlo' : (seatHi c.box v lo u w : ℝ) ≤ c.box.a0 := by exact_mod_cast hlo
  have hhi' : (Φ.cutoff : ℝ) ≤ seatLo c.box v hi u w := by exact_mod_cast hhi
  -- Every seat of the run lies above the window's lower end.
  have habove : ∀ j < k, lo < i - j := by
    intro j hj
    by_contra hle
    have := seat_le_seat (β := β) (θ := θ) ha v (not_lt.mp hle)
    have := (hrun j hj).1
    linarith [(hmem lo).2]
  -- The top seat lies below the window's upper end.
  have hbelow : i < hi := by
    by_contra hle
    have := seat_le_seat (β := β) (θ := θ) ha v (not_lt.mp hle)
    linarith [(hmem hi).1]
  have hs : (decide (seatLo c.box v i u w < Φ.cutoff) &&
      decide (Φ.cutoff < seatHi c.box v (i + 1) u w)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact_mod_cast (hmem i).1.trans_le hi₁
    · exact_mod_cast hi₂.trans_lt (hmem (i + 1)).2
  have hp : ∀ j < k, permits (c.hosts.getD (Φ.label η v (i - j)) [])
      (seatLo c.box v (i - j) u w) (seatHi c.box v (i - j) u w) = true := by
    intro j hj
    have hχ : Φ.label η v (i - j) < Φ.labels := by
      unfold label
      have := Int.emod_lt_of_pos (-(sign v * (v / 2 : ℕ)) * Φ.shift + sign v * η +
        (i - j) * Φ.step) (by exact_mod_cast hm : (0 : ℤ) < Φ.labels)
      omega
    obtain ⟨x', y', hmem', h₁, h₂⟩ := host_cover (hwalk _ hχ) (hrun j hj)
    unfold permits
    rw [List.any_eq_true]
    refine ⟨_, hmem', ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact_mod_cast h₁.trans_lt (hmem (i - j)).2
    · exact_mod_cast (hmem (i - j)).1.trans_le h₂
  have hlen : k ≤ (i - lo).toNat := by
    have := habove (k - 1) (by omega)
    omega
  exact le_capFrom hs (runDown_ge hlen hp) (by omega) (by omega)

end Path

/-- The path maximum bounds the totals of counts at most the weights with no two neighbours
both positive. -/
theorem sum_le_pathMax {N : ℕ} {f c : ℕ → ℕ} (hc : ∀ v < N, c v ≤ f v)
    (hx : ∀ v, v + 1 < N → c v = 0 ∨ c (v + 1) = 0) :
    ∀ {n k : ℕ} {p2 p1 : ℕ}, k + n ≤ N → ∑ v ∈ Finset.range k, c v ≤ p1 →
      (k = 0 ∨ ∑ v ∈ Finset.range (k - 1), c v ≤ p2) →
      ∑ v ∈ Finset.range (k + n), c v ≤ pathMax ((List.range' k n).map f) p2 p1
  | 0, k, p2, p1, _, h1, _ => by simpa [pathMax] using h1
  | n + 1, k, p2, p1, hN, h1, h2 => by
    simp only [List.range'_succ, List.map_cons, pathMax]
    have := sum_le_pathMax hc hx (n := n) (k := k + 1) (p2 := p1)
      (p1 := max p1 (p2 + f k)) (by omega) ?_ (Or.inr (by simpa using h1))
    · rwa [show k + 1 + n = k + (n + 1) by omega] at this
    rw [Finset.sum_range_succ]
    rcases hx' : c k with _ | ck
    · simpa using le_max_of_le_left h1
    · have hck : c k ≤ f k := hc k (by omega)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        omega
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hprev : c k = 0 := by
          rcases hx k (by omega) with h | h
          · exact h
          · omega
        rcases h2 with h2 | h2
        · omega
        rw [Finset.sum_range_succ, hprev, add_zero]
        simp only [Nat.add_sub_cancel] at h2
        omega

private theorem list_sum_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

namespace Path

variable {Φ : Path} {c : Cert}

theorem stepBelow_of_cutsOK {η : ℕ} {a β : ℝ} (hm : 0 < Φ.labels)
    (ha0 : (c.box.a0 : ℝ) ≤ a) (ha1 : a ≤ c.box.a1) (hpos : (0 : ℝ) < c.box.a0)
    (hb0 : (c.box.b0 : ℝ) ≤ β) (hb1 : β ≤ c.box.b1)
    (hwalk : ∀ χ < Φ.labels, Φ.walk c.box χ c.box.a0 false (c.hosts.getD χ []) = true) :
    ∀ {cuts : List ℚ} {u : ℚ}, Φ.cutsOK c η u cuts = true →
      Φ.StepBelow c.box a β η u (Φ.segments c η u cuts)
  | [], u, h => by
    simp only [cutsOK, decide_eq_true_eq] at h
    exact h
  | w :: rest, u, h => by
    simp only [cutsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨huw, hends⟩, h⟩ := h
    refine ⟨huw, ?_, stepBelow_of_cutsOK hm ha0 ha1 hpos hb0 hb1 hwalk h⟩
    intro θ hu hw c' ⟨hseat, hpair⟩
    have := sum_le_pathMax (f := fun v => Φ.cap c η v u w)
      (fun v hv => count_le_cap hu hw ha0 ha1 hpos hb0 hb1 hm hwalk (hends v hv) (hseat v hv))
      hpair (n := Φ.size) (k := 0) (p2 := 0) (p1 := 0) (by omega) (by simp) (Or.inl rfl)
    simpa [List.range_eq_range'] using this

/-- A step function of increasing segments has a nonnegative integral. -/
theorem stepSum_nonneg :
    ∀ {segs : List (ℚ × ℕ)} {u : ℚ} {B : Box} {a β : ℝ} {η : ℕ},
      Φ.StepBelow B a β η u segs → 0 ≤ stepSum u segs
  | [], _, _, _, _, _, _ => le_refl _
  | (w, z) :: rest, u, B, a, β, η, ⟨huw, _, h⟩ => by
    simp only [stepSum]
    have := stepSum_nonneg h
    have : (0 : ℚ) ≤ z * (w - u) := mul_nonneg (Nat.cast_nonneg z) (by linarith)
    linarith

/-- **Soundness of the checker.** A passing certificate gives the phase-path bound of its
box. -/
theorem certOK_sound {T : ℚ} (h : Φ.certOK c T = true) : Φ.Below c.box T := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hm, hpos⟩, hwalk⟩, hcuts⟩, hsum⟩ := h
  have hpos' : (0 : ℝ) < c.box.a0 := by exact_mod_cast hpos
  refine ⟨fun η => Φ.segments c η 0 (c.cuts.getD η []), ?_, ?_⟩
  · intro η hη a β ha0 ha1 hb0 hb1
    exact stepBelow_of_cutsOK hm ha0 ha1 hpos' hb0 hb1 hwalk (hcuts η hη)
  · rwa [list_sum_range] at hsum

end Path

end Erdos361.Certificates.Cert11A
