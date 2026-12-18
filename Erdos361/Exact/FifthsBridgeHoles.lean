module

public import Erdos361.Exact.FifthsBridgeCosts
import all Erdos361.Exact.FinalMidPhaseHoles
public import Erdos361.Certificates.Row6Mid.Holes
import all Erdos361.Certificates.Row6Mid.Holes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The open holes at equality

Every hole in the signed tilings has one piece. On the interior of
a reflected piece the lower shell gate improves strictly from the left
endpoint and the upper shell gate improves strictly from the right.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Certificates.Row6Mid.Fifths

open Erdos361 Erdos361.Shared Cert8A

set_option maxHeartbeats 1500000 in
private theorem piece_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (ha1 : a < 1) (hcaps : ShortCaps U S P)
    {s B : NQ} (hB : (B.val : ℝ) ≤ P s.val)
    (hBs : 2 * (B.val : ℝ) < s.val) {pc : Piece} {x₀ x₁ : NQ}
    {Q₀ Q₁ : ℕ} (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁) {lu₀ lu₁ : ℕ × ℕ}
    (h₀ : pc.ok s B x₀ Q₀ lu₀ = true) (h₁ : pc.ok s B x₁ Q₁ lu₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ)
    (hμ₁ : μ ≤ 1) (hμa : a = lerp μ x₀.val x₁.val) {ζ : ℝ}
    (hlo : lerp μ ((lu₀.1 : ℝ) / Q₀) ((lu₁.1 : ℝ) / Q₁) < ζ)
    (hhi : ζ < lerp μ ((lu₀.2 : ℝ) / Q₀) ((lu₁.2 : ℝ) / Q₁))
    (hsrc : strictSource pc = true) : LimitFree U S ζ := by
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
    (div_pos (by exact_mod_cast hpos₁) (by exact_mod_cast hQ₁))).trans hlo
  -- the pulled-back point
  set ζ' := (pc.h : ℝ) * ζ + pc.j * a with hζ'
  have hζ'pos : 0 < ζ' := by
    have : (0 : ℝ) ≤ pc.j * a := by positivity
    have : (0 : ℝ) < pc.h * ζ := by positivity
    linarith
  have hL' : (pc.src.parts s B).1.real a < ζ' := by
    have := hLa.trans_lt hlo
    rw [div_lt_iff₀ hh'] at this
    linarith
  have hU' : ζ' < (pc.src.parts s B).2.1.real a := by
    have := hhi.trans_le hUa
    rw [lt_div_iff₀ hh'] at this
    linarith
  have hgates (g : Aff) (hg : g ∈ (pc.src.parts s B).2.2.1) : 0 ≤ g.real a := by
    have := lerp_le hμ₀ hμ₁ (hg₀ g hg) (hg₁ g hg)
    rwa [lerp_const, ← Aff.real_lerp, ← hμa] at this
  have hGates (g : Aff2) (hg : g ∈ (pc.src.parts s B).2.2.2) :
      0 ≤ g.real ((pc.src.parts s B).1.real a) a ∧
      0 ≤ g.real ((pc.src.parts s B).2.1.real a) a := by
    have hlow := lerp_le hμ₀ hμ₁ (hG₀ g hg).1 (hG₁ g hg).1
    have hupp := lerp_le hμ₀ hμ₁ (hG₀ g hg).2 (hG₁ g hg).2
    rw [lerp_const, ← Aff2.real_comp_lerp, ← hμa] at hlow hupp
    exact ⟨hlow, hupp⟩
  apply LimitFree.of_pullback hx.mem hx.tendsto pc.h pc.j
  rcases pc with ⟨src, h, j⟩
  cases src with
  | fam2 K branch =>
    simp only [Source.parts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hgates
    obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ := hgates
    simp only [Source.parts, Aff.real_sub, Aff.real_add, Aff.real_smul, Aff.real_const,
      Aff.real_scale, Aff.real_mk, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_nsmul,
      SQ.val_negate] at hL' hU' g₀ g₁ g₂ g₃ g₄
    push_cast at hL' hU' g₀ g₁ g₂ g₃ g₄
    simp only [val_frac _ (by norm_num : 0 < 4), val_twoKm1] at hL' hU' g₀ g₁ g₂ g₃ g₄
    exact family2_eq hP ha (hcaps _ _ hx ha1) hB (K := K)
      (T := (fam2Cutoff s K branch).real a) g₀ (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  | fam3s K L₀ L₁ U₀ U₁ =>
    have hK : K = 4 := Nat.eq_of_beq_eq_true hsrc
    subst K
    simp only [Source.parts] at hL' hU'
    have hg' (g : Aff2) (hg : g ∈ gates3s s B 4) : 0 ≤ g.real ζ' a :=
      g.real_nonneg_of_between (hGates g hg).1 (hGates g hg).2 hL'.le hU'.le
    simp only [Source.parts, gates3s, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hGates hg'
    obtain ⟨g₁, g₂, g₃, -⟩ := hg'
    obtain ⟨-, -, -, ⟨-, g₄⟩⟩ := hGates
    simp only [Aff2.real, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_nsmul,
      SQ.val_negate] at g₁ g₂ g₃ g₄
    push_cast at g₁ g₂ g₃ g₄
    simp only [val_frac _ (by norm_num : 0 < 4), val_twoKm1, Nat.cast_ofNat]
      at g₁ g₂ g₃ g₄
    intro z hz hlim
    have hlt : ζ' < 1 := by linarith
    have := pairedPrefix (K := 4) (T := s.val) hP hζ'pos.le
      (hcaps z ζ' ⟨hz, hlim, hζ'pos⟩ hlt) (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)
    push_cast at this
    linarith
  | fam3t K j' p' L₀ L₁ U₀ U₁ =>
    have hK : K = 4 ∨ K = 3 := by
      simpa only [strictSource, Bool.or_eq_true, Nat.beq_eq] using hsrc
    simp only [Source.parts] at hL' hU'
    have hg' (g : Aff2) (hg : g ∈ gates3t s B K j' p') : 0 ≤ g.real ζ' a :=
      g.real_nonneg_of_between (hGates g hg).1 (hGates g hg).2 hL'.le hU'.le
    simp only [Source.parts, gates3t, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hGates hg'
    obtain ⟨g₀, g₁, g₂, g₃, -, -⟩ := hg'
    obtain ⟨-, -, -, -, ⟨g₄, -⟩, ⟨-, g₅⟩⟩ := hGates
    simp only [Aff2.real, SQ.val_add, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNQ, SQ.val_divNat,
      SQ.val_negate] at g₀ g₁ g₂ g₃ g₄ g₅
    push_cast at g₀ g₁ g₂ g₃ g₄ g₅
    simp only [val_frac _ (by norm_num : 0 < 4), val_frac _ (by norm_num : 0 < 2), val_twoKm1,
      Nat.cast_one, Nat.cast_ofNat] at g₀ g₁ g₂ g₃ g₄ g₅
    have hL := mul_le_mul_of_nonneg_left hL'.le (Nat.cast_nonneg (α := ℝ) j')
    have hU := mul_le_mul_of_nonneg_left hU'.le (Nat.cast_nonneg (α := ℝ) j')
    apply family3_eq hP ha hcaps hB hBs (K := K) (j := j') (p := p') hζ'pos
    all_goals
      rcases hK with rfl | rfl <;> norm_num only [Nat.cast_ofNat] at * <;> linarith

theorem hole_forbidden_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (ha1 : a < 1) (hcaps : ShortCaps U S P)
    {s B : NQ} (hB : (B.val : ℝ) ≤ P s.val)
    (hBs : 2 * (B.val : ℝ) < s.val) {holes : List (List Piece)}
    {f₀ f₁ : Frame} (hQ₀ : 0 < f₀.Q) (hQ₁ : 0 < f₁.Q)
    (h₀ : holesOK s B f₀.x f₀.Q holes f₀.pieces = true)
    (h₁ : holesOK s B f₁.x f₁.Q holes f₁.pieces = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ f₀.x.val f₁.x.val) {f : ℕ} (hf : f < holes.length)
    (hshape : strictHoles holes = true) :
    ForbiddenInterval U S
      (lerp μ ((((holeEnds f₀).getD f (0, 0)).1 : ℝ) / f₀.Q)
        ((((holeEnds f₁).getD f (0, 0)).1 : ℝ) / f₁.Q))
      (lerp μ ((((holeEnds f₀).getD f (0, 0)).2 : ℝ) / f₀.Q)
        ((((holeEnds f₁).getD f (0, 0)).2 : ℝ) / f₁.Q)) := by
  obtain ⟨hlen₀, hget₀⟩ := holesOK_get h₀
  obtain ⟨hlen₁, hget₁⟩ := holesOK_get h₁
  obtain ⟨hc₀, hl₀, hp₀⟩ := hget₀ f hf
  obtain ⟨hc₁, hl₁, hp₁⟩ := hget₁ f hf
  have hends (fr : Frame) (hlen : holes.length = fr.pieces.length) :
      (holeEnds fr).getD f (0, 0) =
        (((fr.pieces.getD f []).headD (0, 0)).1, ((fr.pieces.getD f []).getLastD (0, 0)).2) := by
    rw [holeEnds, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hends f₀ hlen₀, hends f₁ hlen₁]
  have hmem : holes.getD f [] ∈ holes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some]
    exact List.getElem_mem hf
  have hshape' := List.all_eq_true.mp hshape _ hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at hshape'
  obtain ⟨pc, hpc⟩ := List.length_eq_one_iff.mp hshape'.1
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (hl₀.symm.trans hshape'.1)
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp (hl₁.symm.trans hshape'.1)
  rw [hpc, hu] at hp₀
  rw [hpc, hv] at hp₁
  rw [hu, hv]
  have hsrc := List.all_eq_true.mp hshape'.2 pc (by rw [hpc]; simp)
  exact forbiddenInterval_of_limitFree hP.le_atTop fun ζ hlo hhi =>
    piece_eq hP ha ha1 hcaps hB hBs hQ₀ hQ₁
      (hp₀ (pc, u) (by simp)) (hp₁ (pc, v) (by simp)) hμ₀ hμ₁ hμa hlo hhi hsrc

end Erdos361.Certificates.Row6Mid.Fifths
