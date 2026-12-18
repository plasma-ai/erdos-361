module

public import Erdos361.Certificates.Cert8A.Rows
public import Erdos361.UpperBound.General.ForbiddenScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the forbidden holes of Certificates 8.A and 8.B

A piece checked at both knots of a subcell excludes, at every least scale `a` of the
subcell, each point strictly inside its interpolated ends, and also its ends when its family
is closed: the pulled-back point lies in the family interval at `a`, where the family gates
hold by interpolation. A chain of pieces that overlap, or touch where a closed piece holds
the contact, then forbids the open interval between its outer ends. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Certificates.Cert8A

open Erdos361 Erdos361.Shared

/-- An affine function of `ζ` nonnegative at both ends of an interval is nonnegative inside. -/
theorem Aff2.real_nonneg_of_between (g : Aff2) {L R ζ a : ℝ} (hL : 0 ≤ g.real L a)
    (hR : 0 ≤ g.real R a) (hLζ : L ≤ ζ) (hζR : ζ ≤ R) : 0 ≤ g.real ζ a := by
  unfold Aff2.real at *
  rcases le_total 0 (g.c₁.val : ℝ) with hc | hc
  · nlinarith
  · nlinarith

/-- The checks of a piece at one knot, over the reals. -/
theorem Piece.ok_real {s B x : NQ} {Q : ℕ} {pc : Piece} {lu : ℕ × ℕ}
    (h : pc.ok s B x Q lu = true) (hQ : 0 < Q) :
    1 ≤ pc.h ∧ 1 ≤ lu.1 ∧ (∀ g ∈ (pc.src.parts s B).2.2.1, 0 ≤ g.real x.val) ∧
      (∀ g ∈ (pc.src.parts s B).2.2.2,
        0 ≤ g.real ((pc.src.parts s B).1.real x.val) x.val ∧
        0 ≤ g.real ((pc.src.parts s B).2.1.real x.val) x.val) ∧
      ((pc.src.parts s B).1.real x.val - pc.j * x.val) / pc.h ≤ (lu.1 : ℝ) / Q ∧
      (lu.2 : ℝ) / Q ≤ ((pc.src.parts s B).2.1.real x.val - pc.j * x.val) / pc.h := by
  unfold Piece.ok at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, SQ.le_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hh, -⟩, hl⟩, hg⟩, hG⟩, hL⟩, hU⟩ := h
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hcast (q : SQ) (r : ℝ) (hr : (q.val : ℝ) = r) (h0 : (SQ.ofNat 0).val ≤ q.val) : 0 ≤ r := by
    rw [SQ.val_ofNat, Nat.cast_zero] at h0
    rw [← hr]
    exact_mod_cast h0
  refine ⟨hh, hl, fun g hm => hcast _ _ (Aff.eval_val g x) (hg g hm), fun g hm => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hcast _ _ (by rw [Aff2.eval_val, Aff.eval_val]) (hG g hm).1
  · exact hcast _ _ (by rw [Aff2.eval_val, Aff.eval_val]) (hG g hm).2
  · have h' : (((SQ.nsmul Q (SQ.divNat (SQ.sub ((pc.src.parts s B).1.eval x)
        (SQ.ofNQ (NQ.nsmul pc.j x))) pc.h)).val : ℚ) : ℝ) ≤ ((SQ.ofNat lu.1).val : ℝ) := by
      exact_mod_cast hL
    simp only [SQ.val_nsmul, SQ.val_divNat, SQ.val_sub, SQ.val_ofNQ, NQ.val_nsmul,
      SQ.val_ofNat] at h'
    push_cast at h'
    rw [Aff.eval_val] at h'
    rw [le_div_iff₀ hQ', mul_comm]
    exact h'
  · have h' : (((SQ.ofNat lu.2).val : ℚ) : ℝ) ≤ ((SQ.nsmul Q (SQ.divNat (SQ.sub
        ((pc.src.parts s B).2.1.eval x) (SQ.ofNQ (NQ.nsmul pc.j x))) pc.h)).val : ℝ) := by
      exact_mod_cast hU
    simp only [SQ.val_nsmul, SQ.val_divNat, SQ.val_sub, SQ.val_ofNQ, NQ.val_nsmul,
      SQ.val_ofNat] at h'
    push_cast at h'
    rw [Aff.eval_val] at h'
    rw [div_le_iff₀ hQ', mul_comm]
    exact h'

/-- The pulled-back end of a family interval is affine in the scale. -/
private theorem pull_lerp (f : Aff) (h j : ℕ) (μ x₀ x₁ : ℝ) :
    (f.real (lerp μ x₀ x₁) - j * lerp μ x₀ x₁) / h =
      lerp μ ((f.real x₀ - j * x₀) / h) ((f.real x₁ - j * x₁) / h) := by
  rw [Aff.real_lerp]
  unfold lerp
  ring

/-- An interpolation of positive values is positive. -/
theorem lerp_pos {μ y₀ y₁ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (h₀ : 0 < y₀) (h₁ : 0 < y₁) :
    0 < lerp μ y₀ y₁ := by
  have := lerp_lt hμ₀ hμ₁ h₀ h₁
  rwa [lerp_const] at this

/-- **A piece excludes its points.** Let a piece pass at two knots `x₀ < x₁` and let
`a = lerp μ x₀ x₁`. Every point `ζ` between its interpolated ends is excluded, if it lies
strictly inside or the family is closed. -/
theorem piece_limitFree {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P) {s B : NQ}
    (hB : (B.val : ℝ) < P s.val) {pc : Piece} {x₀ x₁ : NQ} {Q₀ Q₁ : ℕ} (hQ₀ : 0 < Q₀)
    (hQ₁ : 0 < Q₁) {lu₀ lu₁ : ℕ × ℕ} (h₀ : pc.ok s B x₀ Q₀ lu₀ = true)
    (h₁ : pc.ok s B x₁ Q₁ lu₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ x₀.val x₁.val) {ζ : ℝ}
    (hlo : lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) ≤ ζ)
    (hhi : ζ ≤ lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁))
    (hopen : pc.src.closed = true ∨ (lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) < ζ ∧
      ζ < lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁))) : LimitFree U S ζ := by
  obtain ⟨hh, hpos₀, hg₀, hG₀, hL₀, hU₀⟩ := Piece.ok_real h₀ hQ₀
  obtain ⟨-, hpos₁, hg₁, hG₁, hL₁, hU₁⟩ := Piece.ok_real h₁ hQ₁
  have hx := leastPositive_actualPeriod hP ha
  have hh' : (0 : ℝ) < pc.h := by exact_mod_cast hh
  -- the pulled-back family interval holds the piece at `a`
  have hLa : ((pc.src.parts s B).1.real a - pc.j * a) / pc.h ≤
      lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) := by
    rw [hμa, pull_lerp]
    exact lerp_le hμ₀ hμ₁ hL₀ hL₁
  have hUa : lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁) ≤
      ((pc.src.parts s B).2.1.real a - pc.j * a) / pc.h := by
    rw [hμa, pull_lerp]
    exact lerp_le hμ₀ hμ₁ hU₀ hU₁
  have hζ : 0 < ζ := (lerp_pos hμ₀ hμ₁
    (div_pos (by exact_mod_cast hpos₀) (by exact_mod_cast hQ₀))
    (div_pos (by exact_mod_cast hpos₁) (by exact_mod_cast hQ₁))).trans_le hlo
  -- the pulled-back point
  set ζ' := (pc.h : ℝ) * ζ + pc.j * a with hζ'
  have hζ'pos : 0 < ζ' := by
    have : (0 : ℝ) ≤ pc.j * a := by positivity
    have : (0 : ℝ) < pc.h * ζ := by positivity
    linarith
  have hL' : (pc.src.parts s B).1.real a ≤ ζ' := by
    have := hLa.trans hlo
    rw [div_le_iff₀ hh'] at this
    linarith
  have hU' : ζ' ≤ (pc.src.parts s B).2.1.real a := by
    have := hhi.trans hUa
    rw [le_div_iff₀ hh'] at this
    linarith
  have hgates (g : Aff) (hg : g ∈ (pc.src.parts s B).2.2.1) : 0 ≤ g.real a := by
    have := lerp_le hμ₀ hμ₁ (hg₀ g hg) (hg₁ g hg)
    rwa [lerp_const, ← Aff.real_lerp, ← hμa] at this
  have hGates (g : Aff2) (hg : g ∈ (pc.src.parts s B).2.2.2) : 0 ≤ g.real ζ' a := by
    have hlow := lerp_le hμ₀ hμ₁ (hG₀ g hg).1 (hG₁ g hg).1
    have hupp := lerp_le hμ₀ hμ₁ (hG₀ g hg).2 (hG₁ g hg).2
    rw [lerp_const, ← Aff2.real_comp_lerp, ← hμa] at hlow hupp
    exact g.real_nonneg_of_between hlow hupp hL' hU'
  apply LimitFree.of_pullback hx.mem hx.tendsto pc.h pc.j
  rcases pc with ⟨src, h, j⟩
  cases src with
  | fam2 K branch =>
    have hstrict : (Source.fam2 K branch).closed = false := rfl
    rcases hopen with hopen | ⟨hlt, hgt⟩
    · rw [hstrict] at hopen
      exact absurd hopen Bool.false_ne_true
    have hL'' : (Source.parts s B (.fam2 K branch)).1.real a < ζ' := by
      have := hLa.trans_lt hlt
      rw [div_lt_iff₀ hh'] at this
      simp only [hζ']
      linarith
    have hU'' : ζ' < (Source.parts s B (.fam2 K branch)).2.1.real a := by
      have := hgt.trans_le hUa
      rw [lt_div_iff₀ hh'] at this
      simp only [hζ']
      linarith
    simp only [Source.parts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hgates
    obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ := hgates
    simp only [Source.parts, Aff.real_sub, Aff.real_add, Aff.real_smul, Aff.real_const,
      Aff.real_scale, Aff.real_mk, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_nsmul,
      SQ.val_negate] at hL'' hU'' g₀ g₁ g₂ g₃ g₄
    push_cast at hL'' hU'' g₀ g₁ g₂ g₃ g₄
    simp only [val_frac _ (by norm_num : 0 < 4), val_twoKm1] at hL'' hU'' g₀ g₁ g₂ g₃ g₄
    exact limitFree_family2 hP ha (hcaps _ _ hx).1 hB (K := K)
      (T := (fam2Cutoff s K branch).real a) g₀ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  | fam3s K L₀ L₁ U₀ U₁ =>
    simp only [Source.parts, gates3s, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hGates
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hGates
    simp only [Aff2.real, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_nsmul,
      SQ.val_negate] at g₁ g₂ g₃ g₄
    push_cast at g₁ g₂ g₃ g₄
    simp only [val_frac _ (by norm_num : 0 < 4), val_twoKm1] at g₁ g₂ g₃ g₄
    exact limitFree_family3s hP (fun y Y hy => (hcaps y Y hy).1) hB (K := K) hζ'pos
      (by linarith) (by linarith) (by linarith) (by linarith)
  | fam3t K j' p' L₀ L₁ U₀ U₁ =>
    simp only [Source.parts, gates3t, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hGates
    obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅⟩ := hGates
    simp only [Aff2.real, SQ.val_add, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_divNat,
      SQ.val_negate] at g₀ g₁ g₂ g₃ g₄ g₅
    push_cast at g₀ g₁ g₂ g₃ g₄ g₅
    simp only [val_frac _ (by norm_num : 0 < 4), val_frac _ (by norm_num : 0 < 2), val_twoKm1,
      Nat.cast_one] at g₀ g₁ g₂ g₃ g₄ g₅
    exact limitFree_family3t hP ha (fun y Y hy => (hcaps y Y hy).1) hB (K := K) (j := j')
      (p := p') hζ'pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)

/-! ## Chains -/

/-- Real intervals with a closedness flag that overlap, or touch where a flag is set. -/
def RealChain : List (ℝ × ℝ × Bool) → Prop
  | p :: q :: ps => p.1 < p.2.1 ∧ q.1 ≤ p.2.1 ∧
      (q.1 < p.2.1 ∨ p.2.2 = true ∨ q.2.2 = true) ∧ RealChain (q :: ps)
  | _ => True

/-- A chain of intervals each excluding its points covers the open interval between its outer
ends. -/
theorem RealChain.cover {Free : ℝ → Prop} :
    ∀ {L : List (ℝ × ℝ × Bool)}, L ≠ [] → RealChain L →
      (∀ t ∈ L, ∀ ζ, t.1 ≤ ζ → ζ ≤ t.2.1 → (t.2.2 = true ∨ (t.1 < ζ ∧ ζ < t.2.1)) → Free ζ) →
      ∀ ζ, (L.headD (0, 0, false)).1 < ζ → ζ < (L.getLastD (0, 0, false)).2.1 → Free ζ
  | [p], _, _, hfree, ζ, h₁, h₂ =>
    hfree p (List.mem_singleton_self p) ζ h₁.le h₂.le (Or.inr ⟨h₁, h₂⟩)
  | p :: q :: ps, _, ⟨hp, hqp, htouch, hchain⟩, hfree, ζ, h₁, h₂ => by
    simp only [List.headD_cons] at h₁
    rw [List.getLastD_cons] at h₂
    rcases lt_or_ge ζ p.2.1 with hζp | hζp
    · exact hfree p (List.mem_cons_self ..) ζ h₁.le hζp.le (Or.inr ⟨h₁, hζp⟩)
    have hrest := RealChain.cover (L := q :: ps) (List.cons_ne_nil _ _) hchain
      (fun t ht => hfree t (List.mem_cons_of_mem _ ht))
    rcases lt_or_ge q.1 ζ with hqζ | hqζ
    · exact hrest ζ hqζ (by rw [List.getLastD_cons] at h₂ ⊢; exact h₂)
    -- the contact point `ζ = q.1 = p.2.1`
    have hq : q.1 = ζ := le_antisymm (hqp.trans hζp) hqζ
    have hpζ : p.2.1 = ζ := le_antisymm hζp (by rw [← hq]; exact hqp)
    rcases htouch with hlt | hpc | hqc
    · exact absurd hlt (by rw [hq, hpζ]; exact lt_irrefl ζ)
    · exact hfree p (List.mem_cons_self ..) ζ h₁.le hpζ.ge (Or.inl hpc)
    · have hqu : ζ ≤ q.2.1 := by
        cases ps with
        | nil => exact h₂.le
        | cons r rs =>
          have := hchain.1
          linarith
      exact hfree q (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ζ hq.le hqu (Or.inl hqc)
  | [], h, _, _, _, _, _ => absurd rfl h

/-- The real pieces of a hole at `a`: their interpolated ends and their closedness. -/
noncomputable def realPieces (μ : ℝ) (Q₀ Q₁ : ℕ) :
    List Piece → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℝ × ℝ × Bool)
  | p :: ps, u :: us, v :: vs =>
      (lerp μ ((u.1 : ℝ) / Q₀) ((v.1 : ℝ) / Q₁), lerp μ ((u.2 : ℝ) / Q₀) ((v.2 : ℝ) / Q₁),
        p.src.closed) :: realPieces μ Q₀ Q₁ ps us vs
  | _, _, _ => []

/-- Checked chains at both knots give a real chain at `a`. -/
theorem realPieces_chain {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) {Q₀ Q₁ : ℕ} (hQ₀ : 0 < Q₀)
    (hQ₁ : 0 < Q₁) : ∀ (ps : List Piece) (us vs : List (ℕ × ℕ)), chainOK ps us = true →
      chainOK ps vs = true → RealChain (realPieces μ Q₀ Q₁ ps us vs) := by
  have hQ₀' : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀
  have hQ₁' : (0 : ℝ) < Q₁ := by exact_mod_cast hQ₁
  intro ps
  induction ps with
  | nil => intro us vs _ _; simp only [realPieces]; trivial
  | cons p₁ ps ih =>
    intro us vs hu hv
    rcases ps with _ | ⟨p₂, ps⟩
    · rcases us with _ | ⟨u, us⟩ <;> rcases vs with _ | ⟨v, vs⟩ <;> simp only [realPieces] <;>
        trivial
    rcases us with _ | ⟨u₁, _ | ⟨u₂, us⟩⟩
    · simp [chainOK] at hu
    · simp [chainOK] at hu
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, vs⟩⟩
    · simp [chainOK] at hv
    · simp [chainOK] at hv
    simp only [chainOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hu hv
    obtain ⟨⟨hu₁, hu₂⟩, hu₃⟩ := hu
    obtain ⟨⟨hv₁, hv₂⟩, hv₃⟩ := hv
    have hrest := ih (u₂ :: us) (v₂ :: vs) hu₃ hv₃
    simp only [realPieces] at hrest ⊢
    have hle {m n : ℕ} {Q : ℕ} (h : m ≤ n) : (m : ℝ) / Q ≤ n / Q :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
    have hlt {m n : ℕ} {Q : ℕ} (hQ : (0 : ℝ) < Q) (h : m < n) : (m : ℝ) / Q < n / Q :=
      div_lt_div_of_pos_right (by exact_mod_cast h) hQ
    have hu₂' : u₂.1 ≤ u₁.2 := by rcases hu₂ with h | ⟨h, -⟩ <;> omega
    have hv₂' : v₂.1 ≤ v₁.2 := by rcases hv₂ with h | ⟨h, -⟩ <;> omega
    refine ⟨lerp_lt hμ₀ hμ₁ (hlt hQ₀' hu₁) (hlt hQ₁' hv₁),
      lerp_le hμ₀ hμ₁ (hle hu₂') (hle hv₂'), ?_, hrest⟩
    by_cases hc : p₁.src.closed = true ∨ p₂.src.closed = true
    · exact Or.inr hc
    · have hu₄ : u₂.1 < u₁.2 := by rcases hu₂ with h | ⟨-, h⟩; exact h; exact absurd h hc
      have hv₄ : v₂.1 < v₁.2 := by rcases hv₂ with h | ⟨-, h⟩; exact h; exact absurd h hc
      exact Or.inl (lerp_lt hμ₀ hμ₁ (hlt hQ₀' hu₄) (hlt hQ₁' hv₄))

/-- The outer ends of the real pieces are the interpolated outer ends of the knot pieces. -/
theorem realPieces_ends (μ : ℝ) (Q₀ Q₁ : ℕ) : ∀ (ps : List Piece) (us vs : List (ℕ × ℕ)),
    ps ≠ [] → us.length = ps.length → vs.length = ps.length →
      ((realPieces μ Q₀ Q₁ ps us vs).headD (0, 0, false)).1 =
        lerp μ (((us.headD (0, 0)).1 : ℝ) / Q₀) (((vs.headD (0, 0)).1 : ℝ) / Q₁) ∧
      ((realPieces μ Q₀ Q₁ ps us vs).getLastD (0, 0, false)).2.1 =
        lerp μ (((us.getLastD (0, 0)).2 : ℝ) / Q₀) (((vs.getLastD (0, 0)).2 : ℝ) / Q₁)
  | [], _, _, h, _, _ => absurd rfl h
  | p :: ps, u :: us, v :: vs, _, hu, hv => by
    simp only [List.length_cons, add_left_inj] at hu hv
    refine ⟨rfl, ?_⟩
    rcases ps with _ | ⟨p', ps'⟩
    · rw [List.length_nil, List.length_eq_zero_iff] at hu hv
      subst hu hv
      rfl
    · rcases us with _ | ⟨u', us'⟩
      · simp at hu
      rcases vs with _ | ⟨v', vs'⟩
      · simp at hv
      have := (realPieces_ends μ Q₀ Q₁ (p' :: ps') (u' :: us') (v' :: vs') (List.cons_ne_nil _ _)
        hu hv).2
      simp only [realPieces, List.getLastD_cons] at this ⊢
      exact this
  | _ :: _, [], _, _, hu, _ => by simp at hu
  | _ :: _, _ :: _, [], _, _, hv => by simp at hv

/-- An element of the real pieces comes from a piece and its ends at both knots. -/
theorem mem_realPieces {μ : ℝ} {Q₀ Q₁ : ℕ} {t : ℝ × ℝ × Bool} :
    ∀ {ps : List Piece} {us vs : List (ℕ × ℕ)}, t ∈ realPieces μ Q₀ Q₁ ps us vs →
      ∃ p u v, (p, u) ∈ ps.zip us ∧ (p, v) ∈ ps.zip vs ∧
        t = (lerp μ ((u.1 : ℝ) / Q₀) ((v.1 : ℝ) / Q₁),
          lerp μ ((u.2 : ℝ) / Q₀) ((v.2 : ℝ) / Q₁), p.src.closed)
  | p :: ps, u :: us, v :: vs, ht => by
    simp only [realPieces, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨p, u, v, by simp, by simp, rfl⟩
    · obtain ⟨p', u', v', h₁, h₂, rfl⟩ := mem_realPieces ht
      exact ⟨p', u', v', by simp [h₁], by simp [h₂], rfl⟩
  | [], _, _, ht => by simp [realPieces] at ht
  | _ :: _, [], _, ht => by simp [realPieces] at ht
  | _ :: _, _ :: _, [], ht => by simp [realPieces] at ht

/-- The checks of every hole at one knot, by index. -/
theorem holesOK_get {s B x : NQ} {Q : ℕ} : ∀ {hs : List (List Piece)}
    {vs : List (List (ℕ × ℕ))}, holesOK s B x Q hs vs = true →
      hs.length = vs.length ∧ ∀ f < hs.length, chainOK (hs.getD f []) (vs.getD f []) = true ∧
        (hs.getD f []).length = (vs.getD f []).length ∧
        ∀ pv ∈ (hs.getD f []).zip (vs.getD f []), pv.1.ok s B x Q pv.2 = true
  | [], [], _ => ⟨rfl, fun f hf => absurd hf (Nat.not_lt_zero f)⟩
  | h :: hs, v :: vs, hok => by
    simp only [holesOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hok
    obtain ⟨⟨⟨hc, hl⟩, hp⟩, hrest⟩ := hok
    obtain ⟨hlen, hget⟩ := holesOK_get hrest
    refine ⟨by simp [hlen], fun f hf => ?_⟩
    cases f with
    | zero => exact ⟨hc, hl, hp⟩
    | succ f =>
      simp only [List.getD_cons_succ]
      exact hget f (by simpa using hf)
  | [], _ :: _, hok => by simp [holesOK] at hok
  | _ :: _, [], hok => by simp [holesOK] at hok

/-- **A hole is forbidden.** A hole checked at two knots forbids, at every least scale of the
subcell, the open interval between its interpolated outer ends. -/
theorem hole_forbidden {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P) {s B : NQ}
    (hB : (B.val : ℝ) < P s.val) {holes : List (List Piece)} {f₀ f₁ : Frame}
    (hQ₀ : 0 < f₀.Q) (hQ₁ : 0 < f₁.Q)
    (h₀ : holesOK s B f₀.x f₀.Q holes f₀.pieces = true)
    (h₁ : holesOK s B f₁.x f₁.Q holes f₁.pieces = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ f₀.x.val f₁.x.val) {f : ℕ} (hf : f < holes.length) :
    ForbiddenInterval U S
      (lerp μ ((((holeEnds f₀).getD f (0, 0)).1 : ℝ) / f₀.Q)
        ((((holeEnds f₁).getD f (0, 0)).1 : ℝ) / f₁.Q))
      (lerp μ ((((holeEnds f₀).getD f (0, 0)).2 : ℝ) / f₀.Q)
        ((((holeEnds f₁).getD f (0, 0)).2 : ℝ) / f₁.Q)) := by
  obtain ⟨hlen₀, hget₀⟩ := holesOK_get h₀
  obtain ⟨hlen₁, hget₁⟩ := holesOK_get h₁
  obtain ⟨hc₀, hl₀, hp₀⟩ := hget₀ f hf
  obtain ⟨hc₁, hl₁, hp₁⟩ := hget₁ f hf
  set ps := holes.getD f []
  have hne : ps ≠ [] := by
    rintro hnil
    rw [hnil] at hc₀
    simp [chainOK] at hc₀
  have hends (fr : Frame) (hlen : holes.length = fr.pieces.length) :
      (holeEnds fr).getD f (0, 0) =
        (((fr.pieces.getD f []).headD (0, 0)).1, ((fr.pieces.getD f []).getLastD (0, 0)).2) := by
    rw [holeEnds, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hends f₀ hlen₀, hends f₁ hlen₁]
  obtain ⟨hhead, hlast⟩ := realPieces_ends μ f₀.Q f₁.Q ps (f₀.pieces.getD f [])
    (f₁.pieces.getD f []) hne hl₀.symm hl₁.symm
  rw [← hhead, ← hlast]
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ hζ₁ hζ₂ =>
    RealChain.cover (List.ne_nil_of_length_pos ?_) (realPieces_chain hμ₀ hμ₁ hQ₀ hQ₁ _ _ _ hc₀ hc₁)
      ?_ ζ hζ₁ hζ₂
  · rcases ps with _ | ⟨p, ps⟩
    · exact absurd rfl hne
    rcases hpv₀ : f₀.pieces.getD f [] with _ | ⟨u, us⟩
    · rw [hpv₀] at hl₀; simp at hl₀
    rcases hpv₁ : f₁.pieces.getD f [] with _ | ⟨v, vs⟩
    · rw [hpv₁] at hl₁; simp at hl₁
    simp [realPieces]
  · intro t ht ζ' hlo hhi hopen
    obtain ⟨p, u, v, hu, hv, rfl⟩ := mem_realPieces ht
    exact piece_limitFree hP ha hcaps hB hQ₀ hQ₁ (hp₀ (p, u) hu) (hp₁ (p, v) hv) hμ₀ hμ₁ hμa hlo
      hhi hopen

end Erdos361.Certificates.Cert8A
