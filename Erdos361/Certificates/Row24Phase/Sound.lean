module

public import Erdos361.Certificates.Row24Phase.Rows
public import Erdos361.UpperBound.General.ForbiddenScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of a signed-phase cell

`Cell.sound`: at a point `(a, s)` of a checked trapezoid of a checked cell, along targets
divisible by `420` with least scale `a`, `s ≤ 1` and the pair cap `WindowPairCap P a`, the prefix
mass is at most `ρ(s) = (5s - 1)/11`.

Suppose instead `ρ(s) < P(s)`. The facts of the four corners hold at the point
(`PieceFacts.of_corners`): the edges decrease from `s` to `a`, the gates of the rows and holes
hold, and the ray positions of every strip lie in their bins or holes. Each row bounds the bin
masses its coefficients select by its cost (`Row.sound`). The pullback of each family-2 hole is
forbidden (`Hole.forbidden`), so the residual weights of the bins are
at most half the strip sum (`Cell.phase_le`, from `rayPhase_le` with the two conflicting rays
`1/2 ± u + j a`). The bins telescope to `P(s) - P(a) = P(s)`, and the corner bound, convex in
the point, gives `P(s) ≤ ρ(s)`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.Row24Phase

open Erdos361 Erdos361.Shared Cert8A

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The value of an edge at the point. -/
local notation "Ev" c:max i:max => Form.val (Cell.edge c i) a s

/-! ## Holes and strips -/

/-- **A pulled-back hole is forbidden.** Under `ρ(s) < P(s)` and the pair cap, the scales `ζ`
with `h ζ + j a` strictly inside the family-2 interval hold no member. -/
theorem Hole.forbidden (hP : StandingProfile U S P a) (ha : 0 < a) (hcap : WindowPairCap P a)
    (hB : (5 * s - 1) / 11 < P s) {hl : Hole} (hh : 1 ≤ hl.h)
    (hf : hl.facts fun F => 0 ≤ F.val a s) :
    ForbiddenInterval U S (hl.lowF.val a s / hl.h) (hl.highF.val a s / hl.h) := by
  have hx := leastPositive_actualPeriod hP ha
  have hh' : (0 : ℝ) < hl.h := by exact_mod_cast hh
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ h₁ h₂ => ?_
  refine LimitFree.of_pullback hx.mem hx.tendsto hl.h hl.j ?_
  obtain ⟨g₀, g₁, g₂, g₃, g₄⟩ := hf
  rw [div_lt_iff₀ hh'] at h₁
  rw [lt_div_iff₀ hh'] at h₂
  simp only [Hole.lowF, Hole.highF, Hole.deltaF, Form.val_sub, Form.val_add, Form.val_smul,
    Form.val_const, Form.val_scale, Form.val_mk] at h₁ h₂ g₁ g₂ g₃ g₄
  push_cast at h₁ h₂ g₁ g₂ g₃ g₄
  exact limitFree_family2 hP ha hcap hB (K := hl.K) (T := hl.cutoffF.val a s) g₀ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The strip data of a ray configuration. -/
def RayCfg.strip (rc : RayCfg) : RayStrip :=
  ⟨rc.top, rc.bins, if rc.stop = 0 then none else some (rc.stop - 1)⟩

/-- The forbidden interval of the hole `f` at the point. -/
noncomputable def Cell.holeAt (c : Cell) (a s : ℝ) (f : ℕ) : ℝ × ℝ :=
  ((c.hole f).lowF.val a s / (c.hole f).h, (c.hole f).highF.val a s / (c.hole f).h)

/-- A checked cell has holes of positive multiplier. -/
theorem Cell.hole_h {c : Cell} (hc : c.headOK = true) {f : ℕ} (hf : f < c.holes.length) :
    1 ≤ (c.hole f).h := by
  simp only [Cell.headOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hc
  have hmem : c.hole f ∈ c.holes := by
    simp only [Cell.hole, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf,
      Option.getD_some]
    exact List.getElem_mem hf
  exact (hc.1.1.1.2 _ hmem).2

/-- **The strip data of a ray.** The facts of a ray at the point give the strip data of
`rayPhase_le` for the positions `lo + j a` to `hi + j a` of level `j`. -/
theorem RayFacts.holds {c : Cell} (hc : c.headOK = true) {rc : RayCfg} {lo hi : Form}
    (hcomb : RayComb c rc) (h : RayFacts c rc lo hi fun F => 0 ≤ F.val a s)
    (hEK : Ev c c.K = a) :
    rc.strip.Holds c.K (fun r => Ev c r) c.holes.length (c.holeAt a s)
      (fun j => lo.val a s + j * a) (fun j => hi.val a s + j * a) := by
  obtain ⟨hb, hf⟩ := hcomb
  refine ⟨?_, fun i hi' => ?_, fun hs => ?_, fun f hs => ?_⟩
  · have := h.above
    simp only [lvl, Form.val_sub, Form.val_add, Form.val_scale] at this
    push_cast at this ⊢
    simp only [RayCfg.strip]
    linarith
  · obtain ⟨g₁, g₂⟩ := h.bin i hi'
    simp only [lvl, Form.val_sub, Form.val_add, Form.val_scale] at g₁ g₂
    push_cast at g₁ g₂ ⊢
    simp only [RayCfg.strip] at hi' ⊢
    exact ⟨hb i hi', by linarith, by linarith⟩
  · have hs' : rc.stop = 0 := by
      simp only [RayCfg.strip] at hs
      split_ifs at hs with h0
      exact h0
    have := h.below hs'
    simp only [lvl, Form.val_sub, Form.val_add, Form.val_scale] at this
    push_cast at this ⊢
    simp only [RayCfg.strip]
    linarith
  · have hs' : rc.stop = f + 1 := by
      simp only [RayCfg.strip] at hs
      split_ifs at hs with h0
      simp only [Option.some.injEq] at hs
      omega
    have hfh := hf f hs'
    have hh : (0 : ℝ) < (c.hole f).h := by exact_mod_cast c.hole_h hc hfh
    obtain ⟨g₁, g₂⟩ := h.forbidden f hs'
    simp only [lvl, Form.val_sub, Form.val_add, Form.val_scale, Form.val_smul] at g₁ g₂
    push_cast at g₁ g₂ ⊢
    simp only [RayCfg.strip, Cell.holeAt]
    refine ⟨hfh, ?_, ?_⟩
    · rw [div_le_iff₀ hh]
      linarith
    · rw [le_div_iff₀ hh]
      linarith

/-- A weakly increasing prefix check bounds every prefix sum. -/
theorem prefixOK_spec {w : List ℤ} {V : ℕ} : ∀ {t : ℤ} {bins : List ℕ},
    prefixOK w V t bins = true → ∀ m ≤ bins.length, t ≤ V →
      t + ∑ i ∈ Finset.range m, w.getD (bins.getD i 0) 0 ≤ V
  | t, [], _, m, hm, ht => by
    simp only [List.length_nil, Nat.le_zero] at hm
    subst hm
    simpa using ht
  | t, b :: bs, h, m, hm, ht => by
    simp only [prefixOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases m with _ | m
    · simpa using ht
    · rw [Finset.sum_range_succ']
      have := prefixOK_spec h.2 m (by simpa using hm) h.1
      simp only [List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      linarith

/-- The configuration of a strip and its value pass the head checks. -/
theorem Cell.cfg_spec {c : Cell} (hc : c.headOK = true) {i : ℕ} (hi : i < c.configs.length) :
    (c.configs.getD i noCfg).1.top + (c.configs.getD i noCfg).2.top ≤ 0 ∧
      prefixOK c.weights (c.values.getD i 0) 0 (c.configs.getD i noCfg).1.bins = true ∧
      prefixOK c.weights (c.values.getD i 0) 0 (c.configs.getD i noCfg).2.bins = true := by
  simp only [Cell.headOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Nat.beq_eq] at hc
  obtain ⟨⟨⟨-, htop⟩, hlen⟩, hval⟩ := hc
  have hget : c.configs.getD i noCfg = c.configs[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hi' : i < c.values.length := hlen ▸ hi
  have hvget : c.values.getD i 0 = c.values[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have hz : (c.configs[i], c.values[i]) ∈ c.configs.zip c.values := by
    have hlt : i < (c.configs.zip c.values).length := by simp [hi, hi']
    have := List.getElem_mem hlt
    rwa [List.getElem_zip] at this
  rw [hget, hvget]
  exact ⟨htop _ (List.getElem_mem hi), (hval _ hz).1, (hval _ hz).2⟩

/-- The two rays of a strip. -/
def stripRay (ρ : ℕ) : PhaseRay := ⟨1, 2, decide (ρ = 0)⟩

/-- **The phase bound of a trapezoid.** At a point where the facts hold and `ρ(s) < P(s)`,
the residual weights of the bin masses are at most half the strip sum. -/
theorem Cell.phase_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in (U : Filter ℕ), 420 ∣ n)
    (ha : 0 < a) (hcap : WindowPairCap P a) (hB : (5 * s - 1) / 11 < P s) {c : Cell}
    (hc : c.headOK = true) {pc : Piece} (hcomb : PieceComb c pc)
    (hf : PieceFacts c pc fun F => 0 ≤ F.val a s)
    (hE : ∀ i j, i ≤ j → j ≤ c.K → Ev c j ≤ Ev c i) (hEK : Ev c c.K = a)
    (hc₀ : (c.cutF pc 0).val a s = 0) (hcN : (c.cutF pc pc.cfgs.length).val a s = a) :
    ∑ r ∈ Finset.range c.K, (c.weights.getD r 0 : ℝ) / c.wden * (P (Ev c r) - P (Ev c (r + 1))) ≤
      ∑ k ∈ Finset.range pc.cfgs.length, (c.values.getD (pc.cfgs.getD k 0) 0 : ℝ) / c.wden *
        ((c.cutF pc (k + 1)).val a s - (c.cutF pc k).val a s) / 2 := by
  have hx := leastPositive_actualPeriod hP ha
  -- The two rays and their strips.
  set strip : ℕ → ℕ → RayStrip := fun k ρ =>
    (if ρ = 0 then (c.cfg pc k).1 else (c.cfg pc k).2).strip with hstrip
  have hden : ∀ ρ < 2, 0 < (stripRay ρ).den ∧ ∀ᶠ n in (U : Filter ℕ), (stripRay ρ).den ∣ n :=
    fun ρ _ => ⟨two_pos, h420.mono fun n hn => (by norm_num : 2 ∣ 420).trans hn⟩
  have hC : ∀ e ∈ [(0, 1)], e.1 < 2 → e.2 < 2 →
      PhaseConflict (U : Filter ℕ) (stripRay e.1) (stripRay e.2) := by
    intro e he _ _
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨rfl, rfl, 1, one_pos, Eventually.of_forall fun n => one_dvd n, rfl⟩
  have hG : ∀ f < c.holes.length,
      ForbiddenInterval (U : Filter ℕ) S (c.holeAt a s f).1 (c.holeAt a s f).2 := by
    intro f hf'
    have hmem : c.hole f ∈ c.holes := by
      simp only [Cell.hole, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf',
        Option.getD_some]
      exact List.getElem_mem hf'
    exact Hole.forbidden hP ha hcap hB (c.hole_h hc hf') (hf.holes _ hmem)
  have hholds : ∀ k < pc.cfgs.length, ∀ ρ < 2, (strip k ρ).Holds c.K (fun r => Ev c r)
      c.holes.length (c.holeAt a s)
      ((stripRay ρ).low a ((c.cutF pc k).val a s) ((c.cutF pc (k + 1)).val a s))
      ((stripRay ρ).high a ((c.cutF pc k).val a s) ((c.cutF pc (k + 1)).val a s)) := by
    intro k hk ρ hρ
    have h₀ := hcomb.2 k hk
    rcases ρ with _ | _ | ρ
    · have hlo : (stripRay 0).low a ((c.cutF pc k).val a s) ((c.cutF pc (k + 1)).val a s) =
          fun j : ℤ => ((Form.const 44).add (c.cutF pc k)).val a s + j * a := by
        funext j
        simp [stripRay, PhaseRay.low, PhaseRay.pos, PhaseRay.dir]
        ring
      have hhi : (stripRay 0).high a ((c.cutF pc k).val a s) ((c.cutF pc (k + 1)).val a s) =
          fun j : ℤ => ((Form.const 44).add (c.cutF pc (k + 1))).val a s + j * a := by
        funext j
        simp [stripRay, PhaseRay.high, PhaseRay.pos, PhaseRay.dir]
        ring
      rw [hlo, hhi]
      exact RayFacts.holds hc h₀.2.1 (hf.plus k hk) hEK
    · have hlo : (stripRay 1).low a ((c.cutF pc k).val a s) ((c.cutF pc (k + 1)).val a s) =
          fun j : ℤ => ((Form.const 44).sub (c.cutF pc (k + 1))).val a s + j * a := by
        funext j
        simp [stripRay, PhaseRay.low, PhaseRay.pos, PhaseRay.dir]
        ring
      have hhi : (stripRay 1).high a ((c.cutF pc k).val a s) ((c.cutF pc (k + 1)).val a s) =
          fun j : ℤ => ((Form.const 44).sub (c.cutF pc k)).val a s + j * a := by
        funext j
        simp [stripRay, PhaseRay.high, PhaseRay.pos, PhaseRay.dir]
        ring
      rw [hlo, hhi]
      exact RayFacts.holds hc h₀.2.2 (hf.minus k hk) hEK
    · omega
  have hwden : (0 : ℝ) < c.wden := by
    simp only [Cell.headOK, Bool.and_eq_true, Nat.ble_eq] at hc
    exact_mod_cast hc.1.1.1.1.1.1.2
  have hbound : ∀ k < pc.cfgs.length, ∀ m, StripFeasible [(0, 1)] (strip k) m →
      stripValue 2 (fun _ r => (c.weights.getD r 0 : ℝ) / (2 * c.wden)) (strip k) m ≤
        (c.values.getD (pc.cfgs.getD k 0) 0 : ℝ) / (2 * c.wden) := by
    intro k hk m ⟨hm, hconf⟩
    obtain ⟨htop, hp₀, hp₁⟩ := c.cfg_spec hc (hcomb.2 k hk).1
    have hconf' := hconf (0, 1) (List.mem_singleton_self _)
    simp only [hstrip, RayCfg.strip, ↓reduceIte, one_ne_zero] at hconf' hm
    simp only [stripValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hstrip, RayCfg.strip, ↓reduceIte, one_ne_zero, ← Finset.sum_div]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have hv₀ := prefixOK_spec hp₀ (m 0) ((hm 0).trans (by simp [Cell.cfg])) (Nat.cast_nonneg _)
    have hv₁ := prefixOK_spec hp₁ (m 1) ((hm 1).trans (by simp [Cell.cfg])) (Nat.cast_nonneg _)
    simp only [zero_add] at hv₀ hv₁
    have hc₀' : (∑ i ∈ Finset.range (m 0), (c.weights.getD ((c.cfg pc k).1.bins.getD i 0) 0 : ℝ))
        ≤ c.values.getD (pc.cfgs.getD k 0) 0 := by exact_mod_cast hv₀
    have hc₁' : (∑ i ∈ Finset.range (m 1), (c.weights.getD ((c.cfg pc k).2.bins.getD i 0) 0 : ℝ))
        ≤ c.values.getD (pc.cfgs.getD k 0) 0 := by exact_mod_cast hv₁
    rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
    · simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add]
      exact hc₁'
    rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
    · simp only [h1, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hc₀'
    have := hconf' h0 h1
    simp only [Cell.cfg] at this
    omega
  have key := rayPhase_le (l := (U : Filter ℕ)) hP.toIsProfile hx.mem hx.tendsto ha hP.omits
    (E := fun r => Ev c r) hE (by show (0 : ℝ) ≤ Ev c c.K; rw [hEK]; exact ha.le) hden hC hG
    (c := fun k => (c.cutF pc k).val a s) (fun k _ => by
      have := hf.cuts k (by assumption)
      simp only [Form.val_sub] at this
      linarith) hc₀ hcN hholds hbound
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at key
  convert key using 2 with r _ k _
  · field_simp
    ring
  · field_simp

/-! ## A trapezoid -/

/-- The edges decrease at a point where their steps are nonnegative. -/
theorem edges_anti {c : Cell} (h : ∀ r < c.K, 0 ≤ ((c.edge r).sub (c.edge (r + 1))).val a s) :
    ∀ i j, i ≤ j → j ≤ c.K → Ev c j ≤ Ev c i := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := h j (by omega)
    simp only [Form.val_sub] at this
    linarith [ih (by omega)]

/-- The weighted rows bound the bin masses their weighted coefficients select. -/
theorem rows_sum_le {c : Cell} {K : ℕ} {Δ : ℕ → ℝ} : ∀ rs : List (Row × ℕ),
    (∀ r ∈ rs, ∑ i ∈ Finset.range K, (r.1.coef i : ℝ) * Δ i ≤ costVal (r.1.cost c) a s / 48) →
    ∑ i ∈ Finset.range K, ((rs.foldr (fun w t => (w.2 : ℤ) * w.1.coef i + t) 0 : ℤ) : ℝ) * Δ i ≤
      rs.foldr (fun r t => (r.2 : ℝ) * costVal (r.1.cost c) a s + t) 0 / 48
  | [], _ => by simp
  | r :: rs, h => by
    have ih := rows_sum_le rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    have h₁ := mul_le_mul_of_nonneg_left (h r List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) r.2)
    simp only [List.foldr_cons]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [add_div]
    linarith

/-- The head of a list is its entry `0`. -/
theorem headD_eq_getD (l : List ℕ) (d : ℕ) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

/-- **Soundness of a checked trapezoid.** At a point `(a, s)` of a checked trapezoid of a
checked cell, along targets divisible by `420` with least scale `a`, with `s ≤ 1` and the pair
cap at `a`, the prefix mass at `s` is at most `(5s - 1)/11`. -/
theorem Cell.sound (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in (U : Filter ℕ), 420 ∣ n)
    (hs : s ≤ 1) (hcap : WindowPairCap P a) {c : Cell} (hc : c.headOK = true) {pc : Piece}
    (hpc : c.pieceOK pc = true) (hmem : pc.Mem a s) : P s ≤ (5 * s - 1) / 11 := by
  by_contra hB
  rw [not_le] at hB
  have hc' := hc
  simp only [Cell.headOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq,
    List.mem_range] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, he₀⟩, heK⟩, hrows⟩, -⟩, -⟩, hweights⟩, -⟩, -⟩, -⟩, -⟩ := hc'
  simp only [Cell.pieceOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at hpc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ₀, hQ₁⟩, -⟩, hL₀⟩, hL₁⟩, -⟩, -⟩, hcut₀⟩, hcutN⟩, hcorners⟩ := hpc
  have hQ : ∀ p ∈ pc.corners, 0 < p.Q := by
    simp only [Piece.corners, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> dsimp only <;> omega
  have hcf := fun p hp => Cell.cornerOK_facts hc (hcorners p hp)
  obtain ⟨w, hw⟩ := Piece.exists_mix hmem
  have hf := PieceFacts.of_corners hw hQ fun p hp => (hcf p hp).2.1
  have hcomb := (hcf _ List.mem_cons_self).1
  -- The scale is positive.
  have ha : 0 < a := by
    obtain ⟨ν, hν₀, hν₁, -, hl, -⟩ := hmem
    have h₀ : (0 : ℝ) < pc.L₀ / pc.Q₀ := by
      have : (1 : ℝ) ≤ pc.L₀ := by exact_mod_cast hL₀
      have : (1 : ℝ) ≤ pc.Q₀ := by exact_mod_cast hQ₀
      positivity
    have h₁ : (0 : ℝ) < pc.L₁ / pc.Q₁ := by
      have : (1 : ℝ) ≤ pc.L₁ := by exact_mod_cast hL₁
      have : (1 : ℝ) ≤ pc.Q₁ := by exact_mod_cast hQ₁
      positivity
    rcases hν₁.lt_or_eq with hν | rfl
    · nlinarith [mul_nonneg hν₀ h₁.le]
    · linarith
  -- The edges.
  have hE₀ : Ev c 0 = s := by
    rw [Form.eq_of_beq he₀, Form.val_mk]
    ring
  have hEK : Ev c c.K = a := by
    rw [Form.eq_of_beq heK, Form.val_mk]
    ring
  have hE := edges_anti hf.edges
  -- The rows.
  set Δ : ℕ → ℝ := fun r => P (Ev c r) - P (Ev c (r + 1)) with hΔ
  have hrow := rows_sum_le (c := c) (K := c.K) (Δ := Δ) c.rows fun r hr =>
    Row.sound hP h420 ha hs hcap hE hE₀ hEK (hrows r hr) (hf.rows r hr)
  -- The phase.
  have hc₀ : (c.cutF pc 0).val a s = 0 := by
    rw [Cell.cutF, ← headD_eq_getD, Form.eq_of_beq hcut₀, Form.val_zero]
  have hcN : (c.cutF pc pc.cfgs.length).val a s = a := by
    have hl : pc.cuts.getLastD 0 = pc.cuts.getD pc.cfgs.length 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hcomb.1,
        List.getD_eq_getElem?_getD]
      rfl
    rw [Cell.cutF, ← hl, Form.eq_of_beq hcutN, Form.val_scale]
    ring
  have hphase := c.phase_le hP h420 ha hcap hB hc hcomb hf hE hEK hc₀ hcN
  -- The bound at the point.
  set L := pc.cuts.map fun i => c.cuts.getD i Form.zero with hL
  have hbound : c.rowsVal a s + 24 * phaseVal c.values (L.map (·.val a s)) pc.cfgs ≤
      48 * c.wden * ((5 * s - 1) / 11) := by
    have hρ : (⟨-8, 0, 40⟩ : Form).val a s = (5 * s - 1) / 11 := by
      rw [Form.val_mk]
      ring
    have hcorner : ∀ p ∈ pc.corners, c.rowsVal p.a p.s +
        24 * phaseVal c.values (L.map (·.val p.a p.s)) pc.cfgs ≤
        48 * c.wden * (⟨-8, 0, 40⟩ : Form).val p.a p.s := by
      intro p hp
      have h := (hcf p hp).2.2
      have hm : (pc.cuts.map fun i => (c.cuts.getD i Form.zero).eval p) = L.map (·.eval p) := by
        rw [hL, List.map_map]
        rfl
      rw [hm] at h
      have h₀ : 2 * c.rowsCost p + 48 * phaseSum c.values (L.map (·.eval p)) pc.cfgs ≤
          96 * c.wden * (⟨-8, 0, 40⟩ : Form).eval p := by
        rw [Form.eval_mk]
        linarith
      have h' := (Int.cast_le (R := ℝ)).mpr h₀
      push_cast at h'
      rw [c.rowsCost_eq (hQ p hp), phaseSum_eq _ (hQ p hp), Form.eval_eq _ (hQ p hp)] at h'
      have hQp : (0 : ℝ) < 2 * 88 * p.Q := by have := hQ p hp; positivity
      nlinarith
    have h₁ := hw.rowsVal_le c
    have h₂ := hw.phaseVal_eq c.values L pc.cfgs
    have h₃ := hw.comb_le hcorner
    rw [← hρ, hw.2.2.2.2 ⟨-8, 0, 40⟩]
    simp only [Weights.comb] at h₁ h₂ h₃ ⊢
    linarith
  -- The bins telescope to `P(s)`.
  have hzero : P a = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have htel : ∑ r ∈ Finset.range c.K, Δ r = P s := by
    rw [hΔ, Finset.sum_range_sub' (fun r => P (Ev c r)), hE₀, hEK, hzero, sub_zero]
  have hwden : (0 : ℝ) < c.wden := by
    simp only [Cell.headOK, Bool.and_eq_true, Nat.ble_eq] at hc
    exact_mod_cast hc.1.1.1.1.1.1.2
  have hsplit : ∑ r ∈ Finset.range c.K, Δ r =
      ∑ r ∈ Finset.range c.K, (c.weights.getD r 0 : ℝ) / c.wden * Δ r +
        (∑ r ∈ Finset.range c.K, (c.rowsCoef r : ℝ) * Δ r) / c.wden := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have := hweights r (Finset.mem_range.mp hr)
    have h' : (c.weights.getD r 0 : ℝ) = c.wden - c.rowsCoef r := by exact_mod_cast this
    rw [h']
    field_simp
    ring
  -- The phase sum.
  have hps : ∑ k ∈ Finset.range pc.cfgs.length, (c.values.getD (pc.cfgs.getD k 0) 0 : ℝ) / c.wden *
      ((c.cutF pc (k + 1)).val a s - (c.cutF pc k).val a s) / 2 =
      phaseVal c.values (L.map (·.val a s)) pc.cfgs / (2 * c.wden) := by
    rw [phaseVal_eq_sum _ _ _ (by simp [hL, hcomb.1]), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hget (i : ℕ) (hi : i < pc.cuts.length) :
        (L.map (·.val a s)).getD i 0 = (c.cutF pc i).val a s := by
      simp [hL, Cell.cutF, List.getD_eq_getElem?_getD, hi]
    rw [hget k (by rw [hcomb.1]; omega), hget (k + 1) (by rw [hcomb.1]; omega)]
    field_simp
  simp only [Cell.rowsVal, Cell.rowsCoef] at hrow hbound hsplit
  rw [hps] at hphase
  have hfin : P s ≤ (c.rowsVal a s + 24 * phaseVal c.values (L.map (·.val a s)) pc.cfgs) /
      (48 * c.wden) := by
    rw [← htel, hsplit]
    simp only [Cell.rowsVal]
    have : (∑ r ∈ Finset.range c.K,
        ((c.rows.foldr (fun w t => (w.2 : ℤ) * w.1.coef r + t) 0 : ℤ) : ℝ) * Δ r) / c.wden ≤
        c.rows.foldr (fun r t => (r.2 : ℝ) * costVal (r.1.cost c) a s + t) 0 / 48 / c.wden :=
      div_le_div_of_nonneg_right hrow hwden.le
    rw [show (c.rows.foldr (fun r t => (r.2 : ℝ) * costVal (r.1.cost c) a s + t) 0 +
        24 * phaseVal c.values (L.map (·.val a s)) pc.cfgs) / (48 * c.wden) =
        c.rows.foldr (fun r t => (r.2 : ℝ) * costVal (r.1.cost c) a s + t) 0 / 48 / c.wden +
        phaseVal c.values (L.map (·.val a s)) pc.cfgs / (2 * c.wden) by field_simp; ring]
    linarith
  have : (c.rowsVal a s + 24 * phaseVal c.values (L.map (·.val a s)) pc.cfgs) / (48 * c.wden) ≤
      (5 * s - 1) / 11 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [Cell.rowsVal] at hbound ⊢
    linarith
  linarith

end Erdos361.Certificates.Row24Phase
