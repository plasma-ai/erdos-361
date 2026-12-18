module

public import Erdos361.Certificates.Row3Central.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The central grid of row 3: soundness

`leafOK` gives `EmptyHolds` or `CoverHolds`, the same conditions in `ℚ`, and `chainOK` places
every scale of its range in a leaf. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Central

/-- The rational form of `emptyOK`. -/
def EmptyHolds (l r : ℚ) : Prop :=
  67 / 220 ≤ 3 / 55 + l / 8 + 4 * l ∨ 1 ≤ 16 * (3 / 55) + 2 * l ∨
    2 * (67 / 220) + 67 / 4 * r ≤ 1 + 2 * (3 / 55) + 8 * l ∨
    1 + 469 / 4 * r ≤ 7 + 16 * (3 / 55) + l / 4

/-- The rational form of `linksOK`. -/
def LinksHold (L : Leaf) (G : ℕ) : ℚ → List Link → Prop
  | prev, [] => (G : ℚ) / 4000 < prev
  | prev, x :: rest => 2 ≤ x.h ∧
      1 + 7 / 4 * L.r.val < prev + (x.h - 2 : ℕ) * L.bm.val + 2 * L.l.val + 2 * (3 / 55) +
        x.j * L.l.val + x.k * L.bm.val ∧
      x.s.val + (x.h - 2 : ℕ) * L.r.val + 2 * L.bp.val + 7 / 4 * L.r.val + x.j * L.r.val +
        x.k * L.bp.val < 1 + 2 * (3 / 55) ∧
      LinksHold L G x.s.val rest

/-- A checked component contains `[low/4000, high/4000]`. -/
def InComp (L : Leaf) (low high : ℕ) : Prop :=
  ∃ C ∈ L.comps, C.g ≤ low ∧ high ≤ C.G ∧ LinksHold L C.G ((C.g : ℚ) / 4000) C.links

/-- The rational form of `rangeOK`. -/
def RangeHolds (L : Leaf) (R : Range) : Prop :=
  (R.u = 0 ∧ 4000 * L.bp.val < R.lo ∧ ((R.hi + 1 : ℕ) : ℚ) / 4000 + 4 * L.r.val < 67 / 220) ∨
    InComp L (R.u * R.lo) (R.u * (R.hi + 1))

/-- The bins `e` and `i` are incompatible: a sum of multiples lies inside a component. -/
def Incompatible (L : Leaf) (e i : ℕ) : Prop :=
  ∃ u v : ℕ, InComp L (u * e + v * i) (u * (e + 1) + v * (i + 1))

/-- The rational form of `coverOK`. -/
def CoverHolds (L : Leaf) : Prop :=
  (L.bm.val ≤ 3 / 55 + L.l.val / 8 ∨ 2 * L.bm.val + 67 / 4 * L.r.val ≤ 1 + 2 * (3 / 55)) ∧
  (67 / 220 ≤ L.bp.val + 4 * L.l.val ∨ 1 ≤ 14 * L.bp.val + 2 * (3 / 55) + L.l.val / 4) ∧
  (L.imin : ℚ) < 4000 * L.l.val ∧
  (∀ R ∈ L.ranges, RangeHolds L R) ∧
  (∀ G ∈ L.groups, ∀ x ∈ G, ∀ y ∈ G,
    x.bin = y.bin ∨ Incompatible L x.bin y.bin ∨ Incompatible L y.bin x.bin) ∧
  (∀ i, L.imin ≤ i → i ≤ 1218 →
    (∃ R ∈ L.ranges, R.lo ≤ i ∧ i ≤ R.hi) ∨ ∃ G ∈ L.groups, ∃ x ∈ G, x.bin = i) ∧
  55 * L.groups.length < 12000

theorem val_cut : cut.val = 67 / 220 := by norm_num [cut, NQ.val, NQ.den]

theorem val_mu : mu.val = 3 / 55 := by norm_num [mu, NQ.val, NQ.den]

theorem val_one : one.val = 1 := by norm_num [one, NQ.val, NQ.den]

theorem val_grid (i : ℕ) : (grid i).val = i / 4000 := by norm_num [grid, NQ.val, NQ.den]

theorem val_frac (n d : ℕ) : (⟨n, d⟩ : NQ).val = n / (d + 1) := by
  simp [NQ.val, NQ.den]

theorem val_sum (l : List NQ) : (sum l).val = (l.map NQ.val).sum := by
  induction l with
  | nil => simp [sum, NQ.val, NQ.den]
  | cons x rest ih => rw [sum, NQ.val_add, ih, List.map_cons, List.sum_cons]

theorem emptyOK_sound {l r : NQ} (h : emptyOK l r = true) : EmptyHolds l.val r.val := by
  simp only [emptyOK, Bool.or_eq_true, NQ.le_iff, val_sum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, NQ.val_mul, NQ.val_nsmul, val_frac, val_cut, val_mu,
    val_one] at h
  unfold EmptyHolds
  push_cast at h
  rcases h with ((h | h) | h) | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

theorem linksOK_sound (L : Leaf) (G : ℕ) :
    ∀ (links : List Link) (prev : NQ), linksOK L G prev links = true →
      LinksHold L G prev.val links := by
  intro links
  induction links with
  | nil =>
    intro prev h
    simpa only [linksOK, NQ.lt_iff, val_grid, LinksHold] using h
  | cons x rest ih =>
    intro prev h
    simp only [linksOK, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨hh, hlo⟩, hhi⟩, hrest⟩ := h
    simp only [lowOK, highOK, NQ.lt_iff, NQ.val_add, NQ.val_mul, NQ.val_nsmul, val_sum,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_frac, val_one, val_mu,
      Nat.sub_eq] at hlo hhi
    norm_num at hlo hhi
    refine ⟨hh, by linarith, by linarith, ih _ hrest⟩

theorem inComp_sound {L : Leaf} (hC : ∀ C ∈ L.comps, compOK L C = true) {i low high : ℕ}
    (h : inComp L i low high = true) : InComp L low high := by
  simp only [inComp, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hi, hg⟩, hG⟩ := h
  have hmem : L.comps.getD i ⟨0, 0, []⟩ ∈ L.comps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  refine ⟨_, hmem, hg, hG, ?_⟩
  have := linksOK_sound L _ _ _ (hC _ hmem)
  rwa [val_grid] at this

theorem rangeOK_sound {L : Leaf} (hC : ∀ C ∈ L.comps, compOK L C = true) {R : Range}
    (h : rangeOK L R = true) : RangeHolds L R := by
  unfold rangeOK at h
  by_cases hu : R.u = 0
  · have hb : Nat.beq R.u 0 = true := Nat.beq_eq_true_eq _ _ ▸ hu
    rw [hb, Bool.cond_true] at h
    simp only [Bool.and_eq_true, NQ.lt_iff, NQ.val_nsmul, NQ.val_ofNat, NQ.val_add,
      val_grid, val_cut] at h
    refine Or.inl ⟨hu, ?_, ?_⟩
    · push_cast at h ⊢
      linarith [h.1]
    · push_cast at h ⊢
      linarith [h.2]
  · have hb : Nat.beq R.u 0 = false :=
      Bool.eq_false_iff.mpr fun h' => hu (Nat.eq_of_beq_eq_true h')
    rw [hb, Bool.cond_false] at h
    exact Or.inr (inComp_sound hC h)

theorem witsOK_sound {L : Leaf} (hC : ∀ C ∈ L.comps, compOK L C = true) (i : ℕ) :
    ∀ (prev : List ℕ) (wits : List Wit), witsOK L i prev wits = true →
      ∀ e ∈ prev, Incompatible L e i := by
  intro prev
  induction prev with
  | nil => intro _ _ e he; simp at he
  | cons e es ih =>
    intro wits h
    cases wits with
    | nil => simp [witsOK] at h
    | cons w ws =>
      simp only [witsOK, Bool.and_eq_true] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨w.u, w.v, inComp_sound hC h.1⟩
      · exact ih ws h.2 e' he'

theorem groupOK_sound {L : Leaf} (hC : ∀ C ∈ L.comps, compOK L C = true) :
    ∀ (G : List Entry) (prev : List ℕ), groupOK L prev G = true →
      (∀ x ∈ G, ∀ e ∈ prev, Incompatible L e x.bin) ∧
      ∀ x ∈ G, ∀ y ∈ G, x.bin = y.bin ∨ Incompatible L x.bin y.bin ∨
        Incompatible L y.bin x.bin := by
  intro G
  induction G with
  | nil => intro _ _; simp
  | cons x rest ih =>
    intro prev h
    simp only [groupOK, Bool.and_eq_true] at h
    have hx := witsOK_sound hC x.bin prev x.wits h.1
    obtain ⟨hrest, hpair⟩ := ih (x.bin :: prev) h.2
    refine ⟨?_, ?_⟩
    · intro y hy e he
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx e he
      · exact hrest y hy e (List.mem_cons_of_mem _ he)
    · intro y hy z hz
      rcases List.mem_cons.mp hy with hyx | hy'
      · rcases List.mem_cons.mp hz with hzx | hz'
        · exact Or.inl (by rw [hyx, hzx])
        · exact Or.inr (Or.inl (hyx ▸ hrest z hz' _ List.mem_cons_self))
      · rcases List.mem_cons.mp hz with hzx | hz'
        · exact Or.inr (Or.inr (hzx ▸ hrest y hy' _ List.mem_cons_self))
        · exact hpair y hy' z hz'

theorem testBit_bits (lo hi i : ℕ) : (bits lo hi).testBit i = true ↔ lo ≤ i ∧ i ≤ hi := by
  simp only [bits, nat_shiftLeft, Nat.sub_eq, Nat.succ_eq_add_one, Nat.one_shiftLeft,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem testBit_ranges (rs : List Range) (m i : ℕ)
    (h : (rs.foldr (fun R m => Nat.lor (bits R.lo R.hi) m) m).testBit i = true) :
    (∃ R ∈ rs, R.lo ≤ i ∧ i ≤ R.hi) ∨ m.testBit i = true := by
  induction rs with
  | nil => exact Or.inr h
  | cons R rest ih =>
    rw [List.foldr_cons, nat_lor, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl ⟨R, List.mem_cons_self, (testBit_bits _ _ _).mp h⟩
    · rcases ih h with ⟨R', hR', hR'i⟩ | h
      · exact Or.inl ⟨R', List.mem_cons_of_mem _ hR', hR'i⟩
      · exact Or.inr h

theorem testBit_entries (G : List Entry) (m i : ℕ)
    (h : (G.foldr (fun x m => Nat.lor (Nat.shiftLeft 1 x.bin) m) m).testBit i = true) :
    (∃ x ∈ G, x.bin = i) ∨ m.testBit i = true := by
  induction G with
  | nil => exact Or.inr h
  | cons x rest ih =>
    rw [List.foldr_cons, nat_lor, Nat.testBit_or, Bool.or_eq_true, nat_shiftLeft,
      Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl ⟨x, List.mem_cons_self, h⟩
    · rcases ih h with ⟨y, hy, hyi⟩ | h
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hyi⟩
      · exact Or.inr h

theorem testBit_groups (gs : List (List Entry)) (i : ℕ)
    (h : (gs.foldr (fun (G : List Entry) m =>
      G.foldr (fun x m => Nat.lor (Nat.shiftLeft 1 x.bin) m) m)
      0).testBit i = true) : ∃ G ∈ gs, ∃ x ∈ G, x.bin = i := by
  induction gs with
  | nil => simp at h
  | cons G rest ih =>
    rw [List.foldr_cons] at h
    rcases testBit_entries G _ i h with ⟨x, hx, hxi⟩ | h
    · exact ⟨G, List.mem_cons_self, x, hx, hxi⟩
    · obtain ⟨G', hG', x, hx, hxi⟩ := ih h
      exact ⟨G', List.mem_cons_of_mem _ hG', x, hx, hxi⟩

theorem testBit_mask {L : Leaf} {i : ℕ} (h : (mask L).testBit i = true) :
    (∃ R ∈ L.ranges, R.lo ≤ i ∧ i ≤ R.hi) ∨ ∃ G ∈ L.groups, ∃ x ∈ G, x.bin = i := by
  rcases testBit_ranges L.ranges _ i h with h | h
  · exact Or.inl h
  · exact Or.inr (testBit_groups L.groups i h)

theorem coverOK_sound {L : Leaf} (h : coverOK L = true) : CoverHolds L := by
  simp only [coverOK, Bool.and_eq_true, Bool.or_eq_true, NQ.le_iff, NQ.lt_iff, List.all_eq_true,
    Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hbm, hbp⟩, himin⟩, hC⟩, hR⟩, hG⟩, hmask⟩, hcount⟩ := h
  refine ⟨?_, ?_, ?_, fun R hR' => rangeOK_sound hC (hR R hR'),
    fun G hG' => (groupOK_sound hC G [] (hG G hG')).2, ?_, ?_⟩
  · simp only [NQ.val_add, NQ.val_mul, NQ.val_nsmul, val_frac, val_mu, val_one] at hbm
    push_cast at hbm
    rcases hbm with h | h
    · left; linarith
    · right; linarith
  · simp only [NQ.val_add, NQ.val_mul, NQ.val_nsmul, val_frac, val_mu, val_one, val_cut,
      val_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbp
    push_cast at hbp
    rcases hbp with h | h
    · left; linarith
    · right; linarith
  · simpa only [NQ.val_ofNat, NQ.val_nsmul, Nat.cast_ofNat] using himin
  · intro i hlo hhi
    have hi : (bits L.imin top).testBit i = true := (testBit_bits _ _ _).mpr ⟨hlo, hhi⟩
    rw [← hmask, show Nat.land (bits L.imin top) (mask L) = bits L.imin top &&& mask L from rfl,
      Nat.testBit_and, Bool.and_eq_true] at hi
    exact testBit_mask hi.2
  · simpa using hcount

/-- **Soundness of a leaf.** -/
theorem leafOK_sound {L : Leaf} (h : leafOK L = true) : EmptyHolds L.l.val L.r.val ∨ CoverHolds L := by
  unfold leafOK at h
  cases hL : L.empty
  · rw [hL, Bool.cond_false] at h
    exact Or.inr (coverOK_sound h)
  · rw [hL, Bool.cond_true] at h
    exact Or.inl (emptyOK_sound h)

/-- **Soundness of the chain.** Every scale above `prev` through `high` lies in a leaf. -/
theorem chainOK_sound : ∀ (leaves : List Leaf) (prev high : NQ), chainOK prev high leaves = true →
    ∀ a : ℝ, (prev.val : ℝ) < a → a ≤ high.val → ∃ L ∈ leaves, (L.l.val : ℝ) ≤ a ∧ a ≤ L.r.val := by
  intro leaves
  induction leaves with
  | nil =>
    intro prev high h a hp hh
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h
    have : (high.val : ℝ) ≤ prev.val := by exact_mod_cast h.2
    linarith
  | cons L rest ih =>
    intro prev high h a hp hh
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h
    obtain ⟨⟨⟨-, h₂⟩, -⟩, h₄⟩ := h
    by_cases ha : a ≤ L.r.val
    · refine ⟨L, List.mem_cons_self, ?_, ha⟩
      have : (L.l.val : ℝ) ≤ prev.val := by exact_mod_cast h₂
      linarith
    · obtain ⟨L', hL', h'⟩ := ih _ _ h₄ a (lt_of_not_ge ha) hh
      exact ⟨L', List.mem_cons_of_mem _ hL', h'⟩

/-- The first leaf of a chain starts at `prev`. -/
theorem chainOK_head {L : Leaf} {rest : List Leaf} {prev high : NQ}
    (h : chainOK prev high (L :: rest) = true) : L.l.val = prev.val ∧ L.l.val ≤ L.r.val := by
  simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h
  exact ⟨le_antisymm h.1.1.2 h.1.1.1, h.1.2⟩

end Erdos361.Certificates.Row3Central
