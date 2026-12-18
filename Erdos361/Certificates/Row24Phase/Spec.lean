module

public import Erdos361.Certificates.Row24Phase.Corners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The checks of a trapezoid as affine facts

Every test of `Cell.cornerOK` but the bound compares affine functions of the corner, so it
states that an affine form is nonnegative there. `PieceFacts c pc pos` lists these forms, with
`pos F` the statement that `F` is nonnegative, and `Cell.cornerOK_facts` proves it at a checked
corner for `pos F = 0 ≤ F.eval p`. The facts at the four corners give the facts at a point of
the trapezoid (`PieceFacts.of_corners`), since a form nonnegative at the corners is nonnegative
there. The tests that do not depend on the corner, such as the bins being below `K`, are
`PieceComb`. -/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

/-! ## Forms of a cell -/

/-- The prefix cutoff of a hole, as a form. -/
def Hole.cutoffF (hl : Hole) : Form :=
  match hl.branch with
  | 0 => ⟨0, 0, 88⟩
  | 1 => ⟨22, 22 * (2 * (hl.K : ℤ) - 1), 0⟩
  | _ => ⟨0, 88 * ((hl.K : ℤ) + 1), 0⟩

/-- The margin `δ = ρ - K a / 4` of a hole, as a form. -/
def Hole.deltaF (hl : Hole) : Form := ⟨-8, -22 * (hl.K : ℤ), 40⟩

/-- The lower end `1 - 2T - 2δ - j a` of a pulled-back hole, times its multiplier. -/
def Hole.lowF (hl : Hole) : Form :=
  (((Form.const 88).sub (hl.cutoffF.smul 2)).sub (hl.deltaF.smul 2)).sub
    (Form.scale (88 * (hl.j : ℤ)))

/-- The upper end `1 - 2s + 2δ - j a` of a pulled-back hole, times its multiplier. -/
def Hole.highF (hl : Hole) : Form :=
  ((⟨88, 0, -176⟩ : Form).add (hl.deltaF.smul 2)).sub (Form.scale (88 * (hl.j : ℤ)))

/-- The hole `f` of a cell. -/
def Cell.hole (c : Cell) (f : ℕ) : Hole := c.holes.getD f ⟨1, 0, 1, 0⟩

/-- The cut form `k` of a trapezoid. -/
def Cell.cutF (c : Cell) (pc : Piece) (k : ℕ) : Form := c.cuts.getD (pc.cuts.getD k 0) Form.zero

/-- The configuration of the strip `k` of a trapezoid. -/
def Cell.cfg (c : Cell) (pc : Piece) (k : ℕ) : RayCfg × RayCfg :=
  c.configs.getD (pc.cfgs.getD k 0) noCfg

/-! ## Facts -/

/-- The level `t` of a ray position as a form: `t a`. -/
def lvl (t : ℤ) : Form := Form.scale (88 * t)

/-- The positions of one ray on a strip whose positions of level `t` run from `lo + t a` to
`hi + t a`. -/
structure RayFacts (c : Cell) (rc : RayCfg) (lo hi : Form) (pos : Form → Prop) : Prop where
  /-- The position above the list lies above `s`. -/
  above : pos ((lo.add (lvl (rc.top + 1))).sub (c.edge 0))
  /-- The listed positions lie in their bins. -/
  bin : ∀ m < rc.bins.length,
    pos ((lo.add (lvl (rc.top - m))).sub (c.edge (rc.bins.getD m 0 + 1))) ∧
      pos ((c.edge (rc.bins.getD m 0)).sub (hi.add (lvl (rc.top - m))))
  /-- Without a hole, the position below the list lies below `a`. -/
  below : rc.stop = 0 → pos ((Form.scale 88).sub (hi.add (lvl (rc.top - rc.bins.length))))
  /-- With a hole, the position below the list lies in it. -/
  forbidden : ∀ f, rc.stop = f + 1 →
    pos (((lo.add (lvl (rc.top - rc.bins.length))).smul (c.hole f).h).sub (c.hole f).lowF) ∧
      pos ((c.hole f).highF.sub ((hi.add (lvl (rc.top - rc.bins.length))).smul (c.hole f).h))

/-- The gates of a window of the period `k a`. -/
def windowFacts (c : Cell) (pos : Form → Prop) (k : ℕ) (w : ℕ × ℕ × ℕ) : Prop :=
  (w.2.2 = 1 → pos ((Form.scale (88 * ((k : ℤ) + 1))).sub (c.edge w.1))) ∧
    (w.2.2 = 2 → pos (((c.edge w.2.1).add (Form.scale 88)).sub (c.edge 0)))

/-- The gates of a row. -/
def Row.facts (c : Cell) (pos : Form → Prop) : Row → Prop
  | .pair w v => windowFacts c pos 1 w ∧ windowFacts c pos 1 v
  | .g31 k j w v _ => windowFacts c pos k w ∧ windowFacts c pos k v ∧
      pos ((((Form.const 88).add (Form.scale (88 * k))).sub ((c.edge w.1).smul j)).sub
        ((c.edge v.1).smul (3 - j : ℕ))) ∧
      (j = 2 → pos (((Form.const 88).add (Form.scale (88 * k))).sub ((c.edge v.1).smul 2)))
  | _ => True

/-- The family gates of a hole. -/
def Hole.facts (hl : Hole) (pos : Form → Prop) : Prop :=
  pos hl.cutoffF ∧ pos ((⟨0, 0, 88⟩ : Form).sub hl.cutoffF) ∧
    pos ((⟨88, 88, 0⟩ : Form).sub (hl.cutoffF.smul 2)) ∧
    pos ((Form.scale (88 * ((hl.K : ℤ) + 1))).sub hl.cutoffF) ∧
    pos ((⟨88, 88 * (2 * (hl.K : ℤ) - 1), 0⟩ : Form).sub (hl.cutoffF.smul 4))

/-- The affine facts of a trapezoid. -/
structure PieceFacts (c : Cell) (pc : Piece) (pos : Form → Prop) : Prop where
  /-- The edges decrease. -/
  edges : ∀ r < c.K, pos ((c.edge r).sub (c.edge (r + 1)))
  /-- The gates of the rows. -/
  rows : ∀ r ∈ c.rows, r.1.facts c pos
  /-- The gates of the holes. -/
  holes : ∀ hl ∈ c.holes, hl.facts pos
  /-- The cuts increase. -/
  cuts : ∀ k < pc.cfgs.length, pos ((c.cutF pc (k + 1)).sub (c.cutF pc k))
  /-- The plus ray of every strip. -/
  plus : ∀ k < pc.cfgs.length, RayFacts c (c.cfg pc k).1 ((Form.const 44).add (c.cutF pc k))
    ((Form.const 44).add (c.cutF pc (k + 1))) pos
  /-- The minus ray of every strip. -/
  minus : ∀ k < pc.cfgs.length, RayFacts c (c.cfg pc k).2
    ((Form.const 44).sub (c.cutF pc (k + 1))) ((Form.const 44).sub (c.cutF pc k)) pos

/-- The checks of one ray that do not depend on the corner. -/
def RayComb (c : Cell) (rc : RayCfg) : Prop :=
  (∀ m < rc.bins.length, rc.bins.getD m 0 < c.K) ∧ ∀ f, rc.stop = f + 1 → f < c.holes.length

/-- The checks of a trapezoid that do not depend on the corner. -/
def PieceComb (c : Cell) (pc : Piece) : Prop :=
  pc.cuts.length = pc.cfgs.length + 1 ∧ ∀ k < pc.cfgs.length, pc.cfgs.getD k 0 < c.configs.length ∧
    RayComb c (c.cfg pc k).1 ∧ RayComb c (c.cfg pc k).2

/-! ## Combining facts -/

section Comb

variable {c : Cell} {ps : List Corner} {pos' : Corner → Form → Prop} {pos : Form → Prop}

/-- Ray facts at every corner give the ray facts of any `pos` that the corners imply. -/
theorem RayFacts.comb (hpos : ∀ F, (∀ p ∈ ps, pos' p F) → pos F) {rc : RayCfg} {lo hi : Form}
    (h : ∀ p ∈ ps, RayFacts c rc lo hi (pos' p)) : RayFacts c rc lo hi pos where
  above := hpos _ fun p hp => (h p hp).above
  bin m hm := ⟨hpos _ fun p hp => ((h p hp).bin m hm).1, hpos _ fun p hp => ((h p hp).bin m hm).2⟩
  below hs := hpos _ fun p hp => (h p hp).below hs
  forbidden f hf := ⟨hpos _ fun p hp => ((h p hp).forbidden f hf).1,
    hpos _ fun p hp => ((h p hp).forbidden f hf).2⟩

/-- Window gates at every corner give the gates of any `pos` that the corners imply. -/
theorem windowFacts_comb (hpos : ∀ F, (∀ p ∈ ps, pos' p F) → pos F) {k : ℕ} {w : ℕ × ℕ × ℕ}
    (h : ∀ p ∈ ps, windowFacts c (pos' p) k w) : windowFacts c pos k w :=
  ⟨fun hw => hpos _ fun p hp => (h p hp).1 hw, fun hw => hpos _ fun p hp => (h p hp).2 hw⟩

/-- Row gates at every corner give the gates of any `pos` that the corners imply. -/
theorem Row.facts_comb (hpos : ∀ F, (∀ p ∈ ps, pos' p F) → pos F) :
    ∀ {row : Row}, (∀ p ∈ ps, row.facts c (pos' p)) → row.facts c pos
  | .pair _ _, h => ⟨windowFacts_comb hpos fun p hp => (h p hp).1,
      windowFacts_comb hpos fun p hp => (h p hp).2⟩
  | .g31 _ _ _ _ _, h => ⟨windowFacts_comb hpos fun p hp => (h p hp).1,
      windowFacts_comb hpos fun p hp => (h p hp).2.1, hpos _ fun p hp => (h p hp).2.2.1,
      fun hj => hpos _ fun p hp => (h p hp).2.2.2 hj⟩
  | .growth .., _ => trivial
  | .reflect .., _ => trivial

/-- Hole gates at every corner give the gates of any `pos` that the corners imply. -/
theorem Hole.facts_comb (hpos : ∀ F, (∀ p ∈ ps, pos' p F) → pos F) {hl : Hole}
    (h : ∀ p ∈ ps, hl.facts (pos' p)) : hl.facts pos :=
  ⟨hpos _ fun p hp => (h p hp).1, hpos _ fun p hp => (h p hp).2.1,
    hpos _ fun p hp => (h p hp).2.2.1, hpos _ fun p hp => (h p hp).2.2.2.1,
    hpos _ fun p hp => (h p hp).2.2.2.2⟩

/-- Facts at every corner give the facts of any `pos` that the corners imply. -/
theorem PieceFacts.comb (hpos : ∀ F, (∀ p ∈ ps, pos' p F) → pos F) {pc : Piece}
    (h : ∀ p ∈ ps, PieceFacts c pc (pos' p)) : PieceFacts c pc pos where
  edges r hr := hpos _ fun p hp => (h p hp).edges r hr
  rows r hr := Row.facts_comb hpos fun p hp => (h p hp).rows r hr
  holes hl hl' := Hole.facts_comb hpos fun p hp => (h p hp).holes hl hl'
  cuts k hk := hpos _ fun p hp => (h p hp).cuts k hk
  plus k hk := RayFacts.comb hpos fun p hp => (h p hp).plus k hk
  minus k hk := RayFacts.comb hpos fun p hp => (h p hp).minus k hk

end Comb

/-- The facts at the corners of a trapezoid hold at every point of it. -/
theorem PieceFacts.of_corners {c : Cell} {pc : Piece} {a s : ℝ} {w : Weights}
    (hw : pc.Mix a s w) (hQ : ∀ p ∈ pc.corners, 0 < p.Q)
    (h : ∀ p ∈ pc.corners, PieceFacts c pc fun F => 0 ≤ F.eval p) :
    PieceFacts c pc fun F => 0 ≤ F.val a s :=
  PieceFacts.comb (fun _ hF => hw.nonneg fun p hp => Form.val_nonneg (hQ p hp) (hF p hp)) h

/-! ## The integer checks -/

/-- The checks of the listed positions of a ray. -/
theorem binsOK_spec {α lo hi : ℤ} {E : List ℤ} : ∀ {t : ℤ} {b : ℕ} {bins : List ℕ},
    binsOK α lo hi t b (E.drop b) bins = true → ∀ m < bins.length,
      bins.getD m 0 + 1 < E.length ∧ E.getD (bins.getD m 0 + 1) 0 ≤ lo + (t - m) * α ∧
        hi + (t - m) * α ≤ E.getD (bins.getD m 0) 0
  | _, _, [], _ => fun m hm => absurd hm (by simp)
  | t, b, b' :: bs, h => by
    simp only [binsOK, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hbb, h⟩ := h
    rw [List.drop_drop, Nat.add_sub_cancel' hbb] at h
    have hd (i : ℕ) : (E.drop b').getD i 0 = E.getD (b' + i) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rcases hE : E.drop b' with _ | ⟨e₀, _ | ⟨e₁, rest⟩⟩ <;> rw [hE] at h
    · simp [headPair] at h
    · simp [headPair] at h
    simp only [headPair, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have hlen : b' + 1 < E.length := by
      have := congrArg List.length hE
      simp only [List.length_drop, List.length_cons] at this
      omega
    have he₀ : e₀ = E.getD b' 0 := by simpa [hE] using hd 0
    have he₁ : e₁ = E.getD (b' + 1) 0 := by simpa [hE] using hd 1
    rw [← hE] at h₃
    have ih := binsOK_spec h₃
    intro m hm
    rcases m with _ | m
    · simp only [List.getD_cons_zero, Nat.cast_zero, sub_zero]
      exact ⟨hlen, he₁ ▸ h₁, he₀ ▸ h₂⟩
    · simp only [List.getD_cons_succ, List.length_cons] at hm ⊢
      obtain ⟨g₁, g₂, g₃⟩ := ih m (by omega)
      refine ⟨g₁, ?_, ?_⟩ <;> push_cast at g₂ g₃ ⊢ <;> linarith

/-- The checks of one ray on a strip. -/
theorem rayOK_spec {E : List ℤ} {H : List (ℤ × ℤ × ℤ)} {α lo hi : ℤ} {rc : RayCfg}
    (h : rayOK E H α lo hi rc = true) :
    E.getD 0 0 ≤ lo + (rc.top + 1) * α ∧
      (∀ m < rc.bins.length, rc.bins.getD m 0 + 1 < E.length ∧
        E.getD (rc.bins.getD m 0 + 1) 0 ≤ lo + (rc.top - m) * α ∧
        hi + (rc.top - m) * α ≤ E.getD (rc.bins.getD m 0) 0) ∧
      (rc.stop = 0 → hi + (rc.top - rc.bins.length) * α ≤ α) ∧
      ∀ f, rc.stop = f + 1 → f < H.length ∧
        (H.getD f (1, 0, 0)).2.1 ≤ (H.getD f (1, 0, 0)).1 * (lo + (rc.top - rc.bins.length) * α) ∧
        (H.getD f (1, 0, 0)).1 * (hi + (rc.top - rc.bins.length) * α) ≤
          (H.getD f (1, 0, 0)).2.2 := by
  unfold rayOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨h₁, binsOK_spec (b := 0) (by simpa using h₂), fun hs => ?_, fun f hf => ?_⟩
  · rw [hs] at h₃
    simpa using h₃
  · rw [hf] at h₃
    simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h₃
    exact ⟨h₃.1.1, h₃.1.2, h₃.2⟩

/-- The checks of the strips of a trapezoid. -/
theorem Cell.stripsOK_spec (c : Cell) {E : List ℤ} {H : List (ℤ × ℤ × ℤ)} {α half : ℤ} :
    ∀ {C : List ℤ} {is : List ℕ}, c.stripsOK E H α half C is = true →
      C.length = is.length + 1 ∧ ∀ k < is.length, C.getD k 0 ≤ C.getD (k + 1) 0 ∧
        is.getD k 0 < c.configs.length ∧
        rayOK E H α (half + C.getD k 0) (half + C.getD (k + 1) 0)
          (c.configs.getD (is.getD k 0) noCfg).1 = true ∧
        rayOK E H α (half - C.getD (k + 1) 0) (half - C.getD k 0)
          (c.configs.getD (is.getD k 0) noCfg).2 = true
  | u :: v :: cs, i :: is, h => by
    simp only [Cell.stripsOK, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
    obtain ⟨ih₁, ih₂⟩ := c.stripsOK_spec h₅
    refine ⟨by simpa using ih₁, fun k hk => ?_⟩
    rcases k with _ | k
    · exact ⟨h₁, h₂, h₃, h₄⟩
    · simpa using ih₂ k (by simpa using hk)
  | [_], [], _ => ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | [], _, h => by simp [Cell.stripsOK] at h
  | [_], _ :: _, h => by simp [Cell.stripsOK] at h
  | _ :: _ :: _, [], h => by simp [Cell.stripsOK] at h

/-! ## Evaluation -/

namespace Form

/-- The integer value of a sum. -/
@[simp] theorem eval_add (f g : Form) (p : Corner) : (f.add g).eval p = f.eval p + g.eval p := by
  simp only [eval, add]
  ring

/-- The integer value of a difference. -/
@[simp] theorem eval_sub (f g : Form) (p : Corner) : (f.sub g).eval p = f.eval p - g.eval p := by
  simp only [eval, sub]
  ring

/-- The integer value of a multiple. -/
@[simp] theorem eval_smul (k : ℤ) (f : Form) (p : Corner) : (f.smul k).eval p = k * f.eval p := by
  simp only [eval, smul]
  ring

/-- The integer value of a constant. -/
@[simp] theorem eval_const (n : ℤ) (p : Corner) : (const n).eval p = n * p.Q := by
  simp [eval, const]

/-- The integer value of a multiple of the scale. -/
@[simp] theorem eval_scale (n : ℤ) (p : Corner) : (scale n).eval p = n * p.A := by
  simp [eval, scale]

/-- The integer value of a form given by its coefficients. -/
@[simp] theorem eval_mk (c x y : ℤ) (p : Corner) :
    (⟨c, x, y⟩ : Form).eval p = c * p.Q + x * p.A + y * p.S :=
  rfl

end Form

/-- The edge values at a corner. -/
theorem Cell.edges_getD (c : Cell) (p : Corner) (i : ℕ) :
    (c.edges.map (·.eval p)).getD i 0 = (c.edge i).eval p := by
  simp only [Cell.edge, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c.edges[i]? <;> simp [Form.eval, Form.zero]

/-- The prefix cutoff of a hole at a corner. -/
theorem Hole.cutoff_eq (hl : Hole) (p : Corner) : hl.cutoff p = hl.cutoffF.eval p := by
  unfold Hole.cutoff Hole.cutoffF
  rcases hl.branch with _ | _ | b <;> simp

/-- The hole ends at a corner. -/
theorem Hole.ends_eq (hl : Hole) (p : Corner) :
    hl.ends p = ((hl.h : ℤ), hl.lowF.eval p, hl.highF.eval p) := by
  simp only [Hole.ends, Hole.lowF, Hole.highF, Hole.deltaF, hl.cutoff_eq p, Form.eval_sub,
    Form.eval_add, Form.eval_smul, Form.eval_const, Form.eval_scale, Form.eval_mk]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The hole entries at a corner. -/
theorem Cell.holes_getD (c : Cell) (p : Corner) {f : ℕ} (hf : f < c.holes.length) :
    (c.holes.map (·.ends p)).getD f (1, 0, 0) = (c.hole f).ends p := by
  simp [Cell.hole, List.getD_eq_getElem?_getD, hf]

/-- The cut values at a corner. -/
theorem Cell.cuts_getD (c : Cell) (pc : Piece) (p : Corner) {k : ℕ} (hk : k < pc.cuts.length) :
    (pc.cuts.map fun i => (c.cuts.getD i Form.zero).eval p).getD k 0 = (c.cutF pc k).eval p := by
  simp [Cell.cutF, List.getD_eq_getElem?_getD, hk]

/-- A weakly decreasing list. -/
theorem decreasing_spec : ∀ {L : List ℤ}, decreasing L = true → ∀ r, r + 1 < L.length →
    L.getD (r + 1) 0 ≤ L.getD r 0
  | x :: y :: l, h, r, hr => by
    simp only [decreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases r with _ | r
    · simpa using h.1
    · simpa using decreasing_spec h.2 r (by simpa using hr)
  | [], _, _, hr => absurd hr (by simp)
  | [_], _, _, hr => absurd hr (by simp)

/-- The checks of one ray at a corner as affine facts. -/
theorem Cell.rayOK_facts (c : Cell) {p : Corner} {rc : RayCfg} {lo hi : Form}
    (hlen : c.edges.length = c.K + 1)
    (h : rayOK (c.edges.map (·.eval p)) (c.holes.map (·.ends p)) (88 * p.A) (lo.eval p)
      (hi.eval p) rc = true) :
    RayComb c rc ∧ RayFacts c rc lo hi fun F => 0 ≤ F.eval p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := rayOK_spec h
  simp only [List.length_map, c.edges_getD] at h₁ h₂ h₄
  refine ⟨⟨fun m hm => by have := (h₂ m hm).1; omega, fun f hf => by simpa using (h₄ f hf).1⟩,
    ⟨?_, fun m hm => ?_, fun hs => ?_, fun f hf => ?_⟩⟩
  · simp only [lvl, Form.eval_sub, Form.eval_add, Form.eval_scale]
    linarith
  · obtain ⟨-, g₁, g₂⟩ := h₂ m hm
    simp only [lvl, Form.eval_sub, Form.eval_add, Form.eval_scale]
    constructor <;> linarith
  · have := h₃ hs
    simp only [lvl, Form.eval_sub, Form.eval_add, Form.eval_scale]
    linarith
  · obtain ⟨hf', g₁, g₂⟩ := h₄ f hf
    rw [c.holes_getD p (by simpa using hf'), Hole.ends_eq] at g₁ g₂
    simp only [lvl, Form.eval_sub, Form.eval_add, Form.eval_scale, Form.eval_smul]
    push_cast at g₁ g₂ ⊢
    constructor <;> linarith

/-- The gates of a window at a corner as affine facts. -/
theorem Cell.windowGate_facts (c : Cell) {p : Corner} {k : ℕ} {w : ℕ × ℕ × ℕ}
    (h : windowGate (c.edges.map (·.eval p)) (88 * p.A) k w = true) :
    windowFacts c (fun F => 0 ≤ F.eval p) k w := by
  unfold windowGate at h
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rw [hw] at h
    simp only [decide_eq_true_eq, c.edges_getD] at h
    simp only [Form.eval_sub, Form.eval_scale]
    linarith
  · rw [hw] at h
    simp only [decide_eq_true_eq, c.edges_getD] at h
    simp only [Form.eval_sub, Form.eval_add, Form.eval_scale]
    linarith

/-- The gates of a row at a corner as affine facts. -/
theorem Cell.gates_facts (c : Cell) {p : Corner} :
    ∀ {row : Row}, row.gates (c.edges.map (·.eval p)) (88 * p.Q) (88 * p.A) = true →
      row.facts c fun F => 0 ≤ F.eval p
  | .pair w v, h => by
    simp only [Row.gates, Bool.and_eq_true] at h
    exact ⟨c.windowGate_facts h.1, c.windowGate_facts h.2⟩
  | .g31 k j w v _, h => by
    simp only [Row.gates, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq,
      c.edges_getD] at h
    obtain ⟨⟨⟨hw, hv⟩, hb⟩, hj⟩ := h
    refine ⟨c.windowGate_facts hw, c.windowGate_facts hv, ?_, fun hj2 => ?_⟩
    · simp only [Form.eval_sub, Form.eval_add, Form.eval_smul, Form.eval_const, Form.eval_scale]
      linarith
    · rcases hj with hj | hj
      · omega
      · simp only [Form.eval_sub, Form.eval_add, Form.eval_smul, Form.eval_const,
          Form.eval_scale]
        linarith
  | .growth .., _ => trivial
  | .reflect .., _ => trivial

/-- The gates of a hole at a corner as affine facts. -/
theorem Hole.gatesAt_facts (hl : Hole) {p : Corner} (h : hl.gatesAt p = true) :
    hl.facts fun F => 0 ≤ F.eval p := by
  simp only [Hole.gatesAt, Bool.and_eq_true, decide_eq_true_eq, hl.cutoff_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  refine ⟨h₁, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Form.eval_sub, Form.eval_smul, Form.eval_mk, Form.eval_scale] <;>
    linarith

/-- **The checks at a corner.** A checked corner of a cell with checked head satisfies the
facts of its trapezoid and the bound. -/
theorem Cell.cornerOK_facts {c : Cell} (hc : c.headOK = true) {pc : Piece} {p : Corner}
    (h : c.cornerOK pc p = true) :
    PieceComb c pc ∧ (PieceFacts c pc fun F => 0 ≤ F.eval p) ∧
      2 * c.rowsCost p + 48 * phaseSum c.values
        (pc.cuts.map fun i => (c.cuts.getD i Form.zero).eval p) pc.cfgs ≤
        96 * c.wden * (40 * p.S - 8 * p.Q) := by
  have hlen : c.edges.length = c.K + 1 := by
    simp only [Cell.headOK, Bool.and_eq_true, Nat.ble_eq] at hc
    have := hc.1.1.1.1.1.1.1.1.1.1
    unfold Cell.K
    omega
  unfold Cell.cornerOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hdec, hrows⟩, hholes⟩, hstrips⟩, hbound⟩ := h
  obtain ⟨hC, hk⟩ := c.stripsOK_spec hstrips
  rw [List.length_map] at hC
  have hcut (k : ℕ) (hk : k < pc.cfgs.length + 1) :
      (pc.cuts.map fun i => (c.cuts.getD i Form.zero).eval p).getD k 0 = (c.cutF pc k).eval p :=
    c.cuts_getD pc p (by omega)
  have hray (k : ℕ) (hkN : k < pc.cfgs.length) :
      (RayComb c (c.cfg pc k).1 ∧ RayFacts c (c.cfg pc k).1 ((Form.const 44).add (c.cutF pc k))
        ((Form.const 44).add (c.cutF pc (k + 1))) fun F => 0 ≤ F.eval p) ∧
      (RayComb c (c.cfg pc k).2 ∧ RayFacts c (c.cfg pc k).2
        ((Form.const 44).sub (c.cutF pc (k + 1))) ((Form.const 44).sub (c.cutF pc k))
        fun F => 0 ≤ F.eval p) := by
    obtain ⟨-, -, h₁, h₂⟩ := hk k hkN
    rw [hcut k (by omega), hcut (k + 1) (by omega)] at h₁ h₂
    refine ⟨c.rayOK_facts hlen ?_, c.rayOK_facts hlen ?_⟩
    · simpa [Cell.cfg] using h₁
    · simpa [Cell.cfg] using h₂
  refine ⟨⟨hC, fun k hkN => ⟨(hk k hkN).2.1, (hray k hkN).1.1, (hray k hkN).2.1⟩⟩, ⟨fun r hr => ?_,
    fun r hr => c.gates_facts (hrows r hr), fun hl hl' => hl.gatesAt_facts (hholes hl hl'),
    fun k hkN => ?_, fun k hkN => (hray k hkN).1.2, fun k hkN => (hray k hkN).2.2⟩, hbound⟩
  · have := decreasing_spec hdec r (by simp only [List.length_map]; omega)
    rw [c.edges_getD, c.edges_getD] at this
    simp only [Form.eval_sub]
    linarith
  · have := (hk k hkN).1
    rw [hcut k (by omega), hcut (k + 1) (by omega)] at this
    simp only [Form.eval_sub]
    linarith

end Erdos361.Certificates.Row24Phase
