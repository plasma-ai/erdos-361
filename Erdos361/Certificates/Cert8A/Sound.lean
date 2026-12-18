module

public import Erdos361.Certificates.Cert8A.Holes
public import Erdos361.Certificates.Cert8A.Values
public import Erdos361.UpperBound.General.RayPhase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the phase cells of Certificates 8.A and 8.B

A passing cell bounds the prefix mass at the cutoff `s` by `B` at every least scale `a` in
`[lo, hi]`. Let `a` lie between the knots `x₀ < x₁` of a subcell, at `a = lerp μ x₀ x₁`. The
phase cuts, hole ends and bin edges at `a` are the interpolations of their knot values, so
the positions checked at both knots satisfy the strip data of `rayPhase_le` at `a`, every
hole is forbidden, and the configuration values bound the strip values. The rows bound the
masses that the residual weights leave out, and the row costs are convex,
so the knot bounds give the bound at `a`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.Cert8A

open Erdos361 Erdos361.Shared

/-- The phase ray of a ray. -/
def Ray.phase (r : Ray) : PhaseRay := ⟨r.num, r.den, r.plus⟩

/-- The strip data of a ray configuration. -/
def RayCfg.strip (rc : RayCfg) : RayStrip :=
  ⟨(rc.top : ℤ) - level, rc.bins, match rc.stop with
    | 0 => none
    | f + 1 => some f⟩

/-! ## One knot -/

/-- A checked lower comparison at a knot, over the reals. -/
theorem geLow_real {aQ O lA lS X t Q : ℕ} {x φ : ℝ} (hQ : 0 < Q) (hO : (O : ℝ) = Q * φ)
    (ha : (aQ : ℝ) = Q * x) (h : geLow aQ O lA lS X t = true) :
    (X : ℝ) / Q ≤ φ + ((lA : ℝ) - lS) / Q + ((t : ℝ) - level) * x := by
  unfold geLow at h
  have h' : ((X + level * aQ + lS : ℕ) : ℝ) ≤ ((O + lA + t * aQ : ℕ) : ℝ) := by
    exact_mod_cast (by simpa using h)
  push_cast at h'
  rw [hO, ha] at h'
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_le_iff₀ hQ']
  have : (φ + ((lA : ℝ) - lS) / Q + ((t : ℝ) - level) * x) * Q =
      Q * φ + lA - lS + (t - level) * (Q * x) := by
    field_simp
    ring
  rw [this]
  nlinarith

/-- A checked upper comparison at a knot, over the reals. -/
theorem leHigh_real {aQ O hA hS X t Q : ℕ} {x φ : ℝ} (hQ : 0 < Q) (hO : (O : ℝ) = Q * φ)
    (ha : (aQ : ℝ) = Q * x) (h : leHigh aQ O hA hS X t = true) :
    φ + ((hA : ℝ) - hS) / Q + ((t : ℝ) - level) * x ≤ (X : ℝ) / Q := by
  unfold leHigh at h
  have h' : ((O + hA + t * aQ : ℕ) : ℝ) ≤ ((X + level * aQ + hS : ℕ) : ℝ) := by
    exact_mod_cast (by simpa using h)
  push_cast at h'
  rw [hO, ha] at h'
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [le_div_iff₀ hQ']
  have : (φ + ((hA : ℝ) - hS) / Q + ((t : ℝ) - level) * x) * Q =
      Q * φ + hA - hS + (t - level) * (Q * x) := by
    field_simp
    ring
  rw [this]
  nlinarith

/-- The listed positions of a ray, by index. -/
theorem binsOK_get {K aQ O lA lS hA hS : ℕ} {E : List ℕ} : ∀ {t : ℕ} {bs : List ℕ},
    binsOK K aQ O lA lS hA hS E t bs = true → ∀ i < bs.length, bs.getD i 0 < K ∧
      geLow aQ O lA lS (E.getD (bs.getD i 0 + 1) 0) (t - i) = true ∧
      leHigh aQ O hA hS (E.getD (bs.getD i 0) 0) (t - i) = true
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | t, b :: bs, h, i, hi => by
    simp only [binsOK, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hb, hl⟩, hh⟩, hrest⟩ := h
    cases i with
    | zero => exact ⟨hb, hl, hh⟩
    | succ i =>
      have := binsOK_get hrest i (by simpa using hi)
      simp only [List.getD_cons_succ]
      rwa [show t - (i + 1) = t - 1 - i by omega]

/-- The positions of every ray, by index. -/
theorem raysOK_get {K : ℕ} {fr : Frame} {H : List (ℕ × ℕ)} {c₀ c₁ : ℕ} :
    ∀ {rays : List Ray} {cfgs : List RayCfg}, raysOK K fr H c₀ c₁ rays cfgs = true →
      cfgs.length = rays.length ∧
        ∀ ρ < rays.length, rayOK K fr H c₀ c₁ (rays.getD ρ noRay) (cfgs.getD ρ noCfg) = true
  | [], [], _ => ⟨rfl, fun ρ hρ => absurd hρ (Nat.not_lt_zero ρ)⟩
  | r :: rs, rc :: rcs, h => by
    simp only [raysOK, Bool.and_eq_true] at h
    obtain ⟨hlen, hget⟩ := raysOK_get h.2
    refine ⟨by simp [hlen], fun ρ hρ => ?_⟩
    cases ρ with
    | zero => exact h.1
    | succ ρ => exact hget ρ (by simpa using hρ)
  | [], _ :: _, h => by simp [raysOK] at h
  | _ :: _, [], h => by simp [raysOK] at h

/-! ## Two knots -/

/-- The least position over a strip at `a` interpolates its knot values. -/
theorem low_lerp (r : Ray) {μ a x₀ x₁ : ℝ} (hμa : a = lerp μ x₀ x₁) {Q₀ Q₁ u₀ u₁ v₀ v₁ : ℕ}
    (j : ℤ) : r.phase.low a (lerp μ ((u₀ : ℝ) / Q₀) ((v₀ : ℝ) / Q₁))
      (lerp μ ((u₁ : ℝ) / Q₀) ((v₁ : ℝ) / Q₁)) j =
    lerp μ ((r.num : ℝ) / r.den + (((cond r.plus u₀ 0 : ℕ) : ℝ) - (cond r.plus 0 u₁ : ℕ)) / Q₀ +
        j * x₀)
      ((r.num : ℝ) / r.den + (((cond r.plus v₀ 0 : ℕ) : ℝ) - (cond r.plus 0 v₁ : ℕ)) / Q₁ +
        j * x₁) := by
  subst hμa
  unfold PhaseRay.low PhaseRay.pos PhaseRay.dir Ray.phase lerp
  cases r.plus <;> simp <;> ring

/-- The greatest position over a strip at `a` interpolates its knot values. -/
theorem high_lerp (r : Ray) {μ a x₀ x₁ : ℝ} (hμa : a = lerp μ x₀ x₁) {Q₀ Q₁ u₀ u₁ v₀ v₁ : ℕ}
    (j : ℤ) : r.phase.high a (lerp μ ((u₀ : ℝ) / Q₀) ((v₀ : ℝ) / Q₁))
      (lerp μ ((u₁ : ℝ) / Q₀) ((v₁ : ℝ) / Q₁)) j =
    lerp μ ((r.num : ℝ) / r.den + (((cond r.plus u₁ 0 : ℕ) : ℝ) - (cond r.plus 0 u₀ : ℕ)) / Q₀ +
        j * x₀)
      ((r.num : ℝ) / r.den + (((cond r.plus v₁ 0 : ℕ) : ℝ) - (cond r.plus 0 v₀ : ℕ)) / Q₁ +
        j * x₁) := by
  subst hμa
  unfold PhaseRay.high PhaseRay.pos PhaseRay.dir Ray.phase lerp
  cases r.plus <;> simp <;> ring

/-- The facts of a knot used by the strips. -/
structure KnotFacts (fr : Frame) (r : Ray) : Prop where
  /-- The denominator is positive. -/
  Q_pos : 0 < fr.Q
  /-- The scale is exact. -/
  a_eq : (fr.a : ℝ) = fr.Q * fr.x.val
  /-- The origin is exact. -/
  origin : ((r.num * (fr.Q / r.den) : ℕ) : ℝ) = fr.Q * ((r.num : ℝ) / r.den)

/-- **One ray on one strip.** A ray configuration checked at both knots of a subcell satisfies
the strip data at `a`, against the interpolated edges and hole ends. -/
theorem rayOK_holds {K : ℕ} {f₀ f₁ : Frame} {H₀ H₁ : List (ℕ × ℕ)} {u₀ u₁ v₀ v₁ : ℕ}
    {r : Ray} {rc : RayCfg} (h₀ : rayOK K f₀ H₀ u₀ u₁ r rc = true)
    (h₁ : rayOK K f₁ H₁ v₀ v₁ r rc = true) (k₀ : KnotFacts f₀ r) (k₁ : KnotFacts f₁ r)
    {μ a : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hμa : a = lerp μ f₀.x.val f₁.x.val) {E : ℕ → ℝ}
    (hE : ∀ i ≤ K, E i = lerp μ ((f₀.edges.getD i 0 : ℝ) / f₀.Q) ((f₁.edges.getD i 0 : ℝ) / f₁.Q)) :
    rc.strip.Holds K E H₀.length
      (fun f => (lerp μ (((H₀.getD f (0, 0)).1 : ℝ) / f₀.Q) (((H₁.getD f (0, 0)).1 : ℝ) / f₁.Q),
        lerp μ (((H₀.getD f (0, 0)).2 : ℝ) / f₀.Q) (((H₁.getD f (0, 0)).2 : ℝ) / f₁.Q)))
      (r.phase.low a (lerp μ ((u₀ : ℝ) / f₀.Q) ((v₀ : ℝ) / f₁.Q))
        (lerp μ ((u₁ : ℝ) / f₀.Q) ((v₁ : ℝ) / f₁.Q)))
      (r.phase.high a (lerp μ ((u₀ : ℝ) / f₀.Q) ((v₀ : ℝ) / f₁.Q))
        (lerp μ ((u₁ : ℝ) / f₀.Q) ((v₁ : ℝ) / f₁.Q))) := by
  unfold rayOK at h₀ h₁
  simp only [Bool.and_eq_true, Nat.ble_eq] at h₀ h₁
  obtain ⟨⟨⟨hlen, habove₀⟩, hbins₀⟩, hstop₀⟩ := h₀
  obtain ⟨⟨⟨-, habove₁⟩, hbins₁⟩, hstop₁⟩ := h₁
  -- every comparison at both knots gives the comparison at `a`
  have hlow {X₀ X₁ t : ℕ}
      (g₀ : geLow f₀.a (r.num * (f₀.Q / r.den)) (cond r.plus u₀ 0) (cond r.plus 0 u₁) X₀ t = true)
      (g₁ : geLow f₁.a (r.num * (f₁.Q / r.den)) (cond r.plus v₀ 0) (cond r.plus 0 v₁) X₁ t = true)
      {j : ℤ} (hj : j = (t : ℤ) - level) :
      lerp μ ((X₀ : ℝ) / f₀.Q) ((X₁ : ℝ) / f₁.Q) ≤
        r.phase.low a (lerp μ ((u₀ : ℝ) / f₀.Q) ((v₀ : ℝ) / f₁.Q))
          (lerp μ ((u₁ : ℝ) / f₀.Q) ((v₁ : ℝ) / f₁.Q)) j := by
    rw [low_lerp r hμa j, hj]
    push_cast
    exact lerp_le hμ₀ hμ₁ (geLow_real k₀.Q_pos k₀.origin k₀.a_eq g₀)
      (geLow_real k₁.Q_pos k₁.origin k₁.a_eq g₁)
  have hhigh {X₀ X₁ t : ℕ}
      (g₀ : leHigh f₀.a (r.num * (f₀.Q / r.den)) (cond r.plus u₁ 0) (cond r.plus 0 u₀) X₀ t = true)
      (g₁ : leHigh f₁.a (r.num * (f₁.Q / r.den)) (cond r.plus v₁ 0) (cond r.plus 0 v₀) X₁ t = true)
      {j : ℤ} (hj : j = (t : ℤ) - level) :
      r.phase.high a (lerp μ ((u₀ : ℝ) / f₀.Q) ((v₀ : ℝ) / f₁.Q))
          (lerp μ ((u₁ : ℝ) / f₀.Q) ((v₁ : ℝ) / f₁.Q)) j ≤
        lerp μ ((X₀ : ℝ) / f₀.Q) ((X₁ : ℝ) / f₁.Q) := by
    rw [high_lerp r hμa j, hj]
    push_cast
    exact lerp_le hμ₀ hμ₁ (leHigh_real k₀.Q_pos k₀.origin k₀.a_eq g₀)
      (leHigh_real k₁.Q_pos k₁.origin k₁.a_eq g₁)
  have hlast : ((rc.top - rc.bins.length : ℕ) : ℤ) - level =
      (rc.top : ℤ) - level - rc.bins.length := by
    rw [Nat.cast_sub hlen]
    ring
  have hst : rc.strip.top = (rc.top : ℤ) - level := rfl
  have hsb : rc.strip.bins = rc.bins := rfl
  refine ⟨?_, fun i hi => ?_, fun hs => ?_, fun f hs => ?_⟩
  · rw [hE 0 (Nat.zero_le _), hst]
    exact hlow habove₀ habove₁ (by push_cast; ring)
  · rw [hsb] at hi ⊢
    rw [hst]
    obtain ⟨hb, hl₀, hh₀⟩ := binsOK_get hbins₀ i hi
    obtain ⟨-, hl₁, hh₁⟩ := binsOK_get hbins₁ i hi
    have hj : ((rc.top - i : ℕ) : ℤ) - level = (rc.top : ℤ) - level - i := by
      rw [Nat.cast_sub (by omega)]
      ring
    refine ⟨hb, ?_, ?_⟩
    · rw [hE (_ + 1) hb]
      exact hlow hl₀ hl₁ hj.symm
    · rw [hE _ hb.le]
      exact hhigh hh₀ hh₁ hj.symm
  · have h0 : rc.stop = 0 := by
      unfold RayCfg.strip at hs
      split at hs <;> simp_all
    rw [h0] at hstop₀ hstop₁
    simp only at hstop₀ hstop₁
    rw [hE K le_rfl, hst, hsb]
    exact hhigh hstop₀ hstop₁ hlast.symm
  · have hf : rc.stop = f + 1 := by
      unfold RayCfg.strip at hs
      split at hs <;> simp_all
    rw [hf] at hstop₀ hstop₁
    simp only [Bool.and_eq_true, Nat.blt_eq] at hstop₀ hstop₁
    rw [hst, hsb]
    exact ⟨hstop₀.1.1, hlow hstop₀.1.2 hstop₁.1.2 hlast.symm,
      hhigh hstop₀.2 hstop₁.2 hlast.symm⟩


/-! ## Lists -/

/-- The strips of a subcell, by index. -/
theorem stripsOK_get {K : ℕ} {rays : List Ray} {configs : List (List RayCfg)} {f₀ f₁ : Frame}
    {H₀ H₁ : List (ℕ × ℕ)} : ∀ {cuts : List (ℕ × ℕ)} {cfgs : List ℕ},
    stripsOK K rays configs f₀ f₁ H₀ H₁ cuts cfgs = true →
      cuts.length = cfgs.length + 1 ∧ ∀ k < cfgs.length,
        (cuts.getD k (0, 0)).1 ≤ (cuts.getD (k + 1) (0, 0)).1 ∧
        (cuts.getD k (0, 0)).2 ≤ (cuts.getD (k + 1) (0, 0)).2 ∧
        cfgs.getD k 0 < configs.length ∧
        raysOK K f₀ H₀ (cuts.getD k (0, 0)).1 (cuts.getD (k + 1) (0, 0)).1 rays
          (configs.getD (cfgs.getD k 0) []) = true ∧
        raysOK K f₁ H₁ (cuts.getD k (0, 0)).2 (cuts.getD (k + 1) (0, 0)).2 rays
          (configs.getD (cfgs.getD k 0) []) = true
  | [_], [], _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | u :: v :: cs, i :: is, h => by
    simp only [stripsOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨huv₁, huv₂⟩, hi⟩, h₀⟩, h₁⟩, hrest⟩ := h
    obtain ⟨hlen, hget⟩ := stripsOK_get hrest
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨huv₁, huv₂, hi, h₀, h₁⟩
    | succ k => simpa using hget k (by simpa using hk)
  | [], _, h => by simp [stripsOK] at h
  | [_], _ :: _, h => by simp [stripsOK] at h
  | _ :: _ :: _, [], h => by simp [stripsOK] at h

/-- The strip sum at one knot. -/
theorem phaseSum_eq (values : List ℕ) : ∀ (us is : List ℕ), us.length = is.length + 1 →
    (∀ k < is.length, us.getD k 0 ≤ us.getD (k + 1) 0) →
      (phaseSum values us is : ℝ) = ∑ k ∈ Finset.range is.length,
        (values.getD (is.getD k 0) 0 : ℝ) * ((us.getD (k + 1) 0 : ℝ) - us.getD k 0)
  | [_], [], _, _ => by simp [phaseSum]
  | v :: v' :: vs, i :: is, hlen, hmono => by
    have h0 := hmono 0 (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
    have ih := phaseSum_eq values (v' :: vs) is (by simpa using hlen)
      (fun k hk => by simpa using hmono (k + 1) (by simpa using hk))
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [phaseSum, List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq,
      Nat.sub_eq]
    push_cast [Nat.cast_sub h0]
    rw [ih]
    simp only [List.getD_cons_succ]
    ring
  | [], _, h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h

/-- The sum of the weights of all rays. -/
theorem sv_foldr_sadd (f : Ray → Signed) : ∀ rays : List Ray,
    sv (rays.foldr (fun ray t => sadd (f ray) t) (0, 0)) =
      ∑ ρ ∈ Finset.range rays.length, sv (f (rays.getD ρ noRay))
  | [] => by simp [sv]
  | r :: rs => by
    rw [List.foldr_cons, sv_sadd, sv_foldr_sadd f rs, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- A chain checked on consecutive entries, by index. -/
theorem chain_get {α : Type} {q : α → α → Bool} : ∀ {l : List α},
    (l.zip l.tail).all (fun tt => q tt.1 tt.2) = true → ∀ (d : α) (i : ℕ), i + 1 < l.length →
      q (l.getD i d) (l.getD (i + 1) d) = true
  | [], _, _, i, hi => absurd hi (by simp)
  | [_], _, _, i, hi => absurd hi (by simp)
  | x :: y :: l, h, d, i, hi => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      simpa using chain_get (l := y :: l) (by simpa using h.2) d i (by simpa using hi)

/-- The last entry of a list. -/
theorem getLastD_eq_getD {α : Type} (l : List α) (d : α) :
    l.getLastD d = l.getD (l.length - 1) d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- The first components of a list of pairs, by index. -/
theorem getD_map_fst (l : List (ℕ × ℕ)) (k : ℕ) :
    (l.map Prod.fst).getD k 0 = (l.getD k (0, 0)).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

/-- The second components of a list of pairs, by index. -/
theorem getD_map_snd (l : List (ℕ × ℕ)) (k : ℕ) :
    (l.map Prod.snd).getD k 0 = (l.getD k (0, 0)).2 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

/-- Interpolation commutes with sums. -/
theorem lerp_sum (μ : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, lerp μ (f k) (g k) =
      lerp μ (∑ k ∈ Finset.range n, f k) (∑ k ∈ Finset.range n, g k) := by
  simp only [lerp, Finset.sum_add_distrib, Finset.mul_sum]

/-! ## Knots and subcells -/

/-- The checks of a knot, over the reals. -/
theorem Cell.frameOK_real {c : Cell} {s B : NQ} {fr : Frame} (h : c.frameOK s B fr = true) :
    0 < fr.Q ∧ (fr.a : ℝ) = fr.Q * fr.x.val ∧ (∀ r ∈ c.rays, fr.Q % r.den = 0) ∧
      (∀ r ≤ c.hosts.length + c.k, (fr.edges.getD r 0 : ℝ) / fr.Q = (c.edge s r).real fr.x.val) ∧
      holesOK s B fr.x fr.Q c.holes fr.pieces = true ∧
      ∀ w ∈ c.rows, ∀ g ∈ w.1.gates s c.M c.k, 0 ≤ g.real fr.x.val := by
  unfold Cell.frameOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, NQ.le_iff, SQ.le_iff, List.all_eq_true,
    List.mem_range, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hQ, ha₁⟩, ha₂⟩, hden⟩, -⟩, hedges⟩, hholes⟩, hgates⟩ := h
  have hQ' : (0 : ℝ) < fr.Q := by exact_mod_cast hQ
  refine ⟨hQ, ?_, hden, fun r hr => ?_, hholes, fun w hw g hg => ?_⟩
  · have := le_antisymm ha₁ ha₂
    rw [NQ.val_ofNat, NQ.val_nsmul] at this
    have := congrArg (Rat.cast (K := ℝ)) this
    push_cast at this
    exact this
  · obtain ⟨h₁, h₂⟩ := hedges r (Nat.lt_succ_of_le hr)
    have := le_antisymm h₁ h₂
    rw [SQ.val_ofNat, SQ.val_nsmul] at this
    have := congrArg (Rat.cast (K := ℝ)) this
    push_cast at this
    rw [this, Aff.eval_val, mul_div_cancel_left₀ _ hQ'.ne']
  · have := (Rat.cast_le (K := ℝ)).mpr (hgates w hw g hg)
    rw [SQ.val_ofNat, Aff.eval_val] at this
    push_cast at this
    exact this

/-- A subcell holding a scale `a` of the cell. -/
theorem exists_subcell {c : Cell} {s B : NQ} {a : ℝ} {d : Frame} :
    ∀ {fs : List Frame} {ss : List Subcell}, c.subcellsOK s B fs ss = true →
      (fs.zip fs.tail).all (fun ff => NQ.lt ff.1.x ff.2.x) = true →
      ((fs.headD d).x.val : ℝ) ≤ a → a ≤ ((fs.getLastD d).x.val : ℝ) →
      ((fs.headD d).x.val : ℝ) < ((fs.getLastD d).x.val : ℝ) →
      ∃ f₀ ∈ fs, ∃ f₁ ∈ fs, ∃ sub, c.subcellOK s B f₀ f₁ sub = true ∧
        (f₀.x.val : ℝ) < f₁.x.val ∧ (f₀.x.val : ℝ) ≤ a ∧ a ≤ (f₁.x.val : ℝ)
  | [_], [], _, _, _, _, hlt => by simp at hlt
  | f₀ :: f₁ :: fs, sub :: ss, h, hsort, h₀, h₁, _ => by
    simp only [Cell.subcellsOK, Bool.and_eq_true] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      NQ.lt_iff] at hsort
    have hlt : (f₀.x.val : ℝ) < f₁.x.val := (Rat.cast_lt (K := ℝ)).mpr hsort.1
    rw [List.getLastD_cons] at h₁
    rcases le_or_gt a f₁.x.val with ha | ha
    · exact ⟨f₀, by simp, f₁, by simp, sub, h.1, hlt, h₀, ha⟩
    · obtain ⟨g₀, hg₀, g₁, hg₁, sub', hsub, hrest⟩ := exists_subcell (fs := f₁ :: fs) h.2
        (by simpa using hsort.2) ha.le h₁ (ha.trans_le h₁)
      exact ⟨g₀, List.mem_cons_of_mem _ hg₀, g₁, List.mem_cons_of_mem _ hg₁, sub', hsub, hrest⟩
  | [], _, h, _, _, _, _ => by simp [Cell.subcellsOK] at h
  | [_], _ :: _, h, _, _, _, _ => by simp [Cell.subcellsOK] at h
  | _ :: _ :: _, [], h, _, _, _, _ => by simp [Cell.subcellsOK] at h

/-- The edge `r` of all bins, at a real scale. -/
theorem Cell.edge_real (c : Cell) (s : NQ) (a : ℝ) (r : ℕ) :
    (c.edge s r).real a = if r < c.hosts.length then
      ((c.hosts.getD r (NQ.ofNat 0)).val : ℝ) else
      (edgeAff s c.M c.k (r - c.hosts.length)).real a := by
  unfold Cell.edge
  by_cases h : r < c.hosts.length
  · rw [ite_eq_left h, Nat.blt_eq.mpr h, Bool.cond_true, Aff.real_const, SQ.val_ofNQ]
  · have : Nat.blt r c.hosts.length = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      exact h
    rw [ite_eq_right h, this, Bool.cond_false]

/-- The value of a row coefficient sum. -/
theorem rowsCoef_cons (M : ℕ) (w : Row × NQ) (ws : List (Row × NQ)) (r : ℕ) :
    ((rowsCoef M (w :: ws) r).val : ℝ) = w.2.val * (w.1.coef M r).val + (rowsCoef M ws r).val := by
  change ((SQ.add (SQ.mul (SQ.ofNQ w.2) (w.1.coef M r)) (rowsCoef M ws r)).val : ℝ) = _
  rw [SQ.val_add, SQ.val_mul, SQ.val_ofNQ]
  push_cast
  rfl

/-- The weighted rows bound the masses their coefficients weight. -/
theorem rowsCoef_le {s : NQ} {M k : ℕ} {a : ℝ} {Δ : ℕ → ℝ} : ∀ {rows : List (Row × NQ)},
    (∀ w ∈ rows, ∑ i ∈ Finset.range k, ((w.1.coef M i).val : ℝ) * Δ i ≤
      costReal (w.1.cost s M k) a) →
    ∑ i ∈ Finset.range k, ((rowsCoef M rows i).val : ℝ) * Δ i ≤ rowsCostReal s M k a rows
  | [], _ => by simp [rowsCoef, rowsCostReal, SQ.val_ofNat]
  | w :: ws, h => by
    simp only [rowsCoef_cons, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left (h w (List.mem_cons_self ..))
      (by exact_mod_cast NQ.val_nonneg w.2 : (0 : ℝ) ≤ w.2.val)
    have h₂ := rowsCoef_le (rows := ws) (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))
    simp only [rowsCostReal, List.map_cons, List.sum_cons] at h₂ ⊢
    linarith


/-- A claimed configuration value bounds its best value. -/
theorem valuesOK_get {c : Cell} (h : c.valuesOK = true) {i : ℕ} (hi : i < c.configs.length) :
    sv (c.configValue (c.configs.getD i [])) ≤ (c.values.getD i 0 : ℤ) := by
  unfold Cell.valuesOK at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hi' : i < c.values.length := hlen ▸ hi
  have hmem : (c.configs.getD i [], c.values.getD i 0) ∈ c.configs.zip c.values := by
    rw [getD_of_lt _ _ hi, getD_of_lt _ _ hi']
    have := List.getElem_mem (l := c.configs.zip c.values) (by simp; omega : i < _)
    rwa [List.getElem_zip] at this
  have := (hall _ hmem).2
  dsimp only at this
  unfold sv
  omega

/-! ## A cell -/

/-- The phase cut `k` of a subcell at the scale `lerp μ x₀ x₁`. -/
noncomputable def cutReal (μ : ℝ) (f₀ f₁ : Frame) (cuts : List (ℕ × ℕ)) (k : ℕ) : ℝ :=
  lerp μ (((cuts.getD k (0, 0)).1 : ℝ) / f₀.Q) (((cuts.getD k (0, 0)).2 : ℝ) / f₁.Q)

/-- The ends of the hole `f` at the scale `lerp μ x₀ x₁`. -/
noncomputable def holeReal (μ : ℝ) (f₀ f₁ : Frame) (f : ℕ) : ℝ × ℝ :=
  (lerp μ ((((holeEnds f₀).getD f (0, 0)).1 : ℝ) / f₀.Q)
      ((((holeEnds f₁).getD f (0, 0)).1 : ℝ) / f₁.Q),
    lerp μ ((((holeEnds f₀).getD f (0, 0)).2 : ℝ) / f₀.Q)
      ((((holeEnds f₁).getD f (0, 0)).2 : ℝ) / f₁.Q))

/-- The strip data of ray `ρ` on strip `k`. -/
def Cell.stripAt (c : Cell) (cfgs : List ℕ) (k ρ : ℕ) : RayStrip :=
  ((c.configs.getD (cfgs.getD k 0) []).getD ρ noCfg).strip

/-- The weight of ray `ρ` on bin `r`. -/
noncomputable def Cell.weightReal (c : Cell) (ρ r : ℕ) : ℝ :=
  (sv ((c.weights.getD (c.rays.getD ρ noRay).group []).getD r (0, 0)) : ℝ) / c.wden

/-- The residual identity of the weights on one bin. -/
theorem Cell.weightReal_sum {c : Cell} (hw : 1 ≤ c.wden) {r : ℕ} {lam : SQ}
    (h₁ : SQ.le (SQ.nsmul c.wden lam)
      (SQ.sub (SQ.ofNat (c.rays.foldr (fun ray t =>
          sadd ((c.weights.getD ray.group []).getD r (0, 0)) t) (0, 0)).1)
        (SQ.ofNat (c.rays.foldr (fun ray t =>
          sadd ((c.weights.getD ray.group []).getD r (0, 0)) t) (0, 0)).2)) = true)
    (h₂ : SQ.le (SQ.sub (SQ.ofNat (c.rays.foldr (fun ray t =>
          sadd ((c.weights.getD ray.group []).getD r (0, 0)) t) (0, 0)).1)
        (SQ.ofNat (c.rays.foldr (fun ray t =>
          sadd ((c.weights.getD ray.group []).getD r (0, 0)) t) (0, 0)).2))
      (SQ.nsmul c.wden lam) = true) :
    ∑ ρ ∈ Finset.range c.rays.length, c.weightReal ρ r = lam.val := by
  have heq := le_antisymm ((SQ.le_iff _ _).mp h₁) ((SQ.le_iff _ _).mp h₂)
  rw [SQ.val_nsmul, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNat] at heq
  have heq' := congrArg (Rat.cast (K := ℝ)) heq
  push_cast at heq'
  have hsv := congrArg (Int.cast (R := ℝ))
    (sv_foldr_sadd (fun ray => (c.weights.getD ray.group []).getD r (0, 0)) c.rays)
  unfold sv at hsv
  push_cast at hsv
  have hw' : (0 : ℝ) < c.wden := by exact_mod_cast hw
  unfold Cell.weightReal
  rw [← Finset.sum_div, div_eq_iff hw'.ne']
  unfold sv
  push_cast
  linarith

/-- **The phase bound of a subcell.** At a scale `a` between the knots of a checked subcell,
the residual weights of the bin masses are at most the interpolated strip sums. -/
theorem Cell.phase_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P) {D : ℕ}
    (hD : ∀ᶠ n in U, D ∣ n) {c : Cell} {s B : NQ} (hB : (B.val : ℝ) < P s.val)
    (hhead : c.headOK s D = true) (hvalues : c.valuesOK = true)
    (hE : ∀ i j, i ≤ j → j ≤ c.hosts.length + c.k → (c.edge s j).real a ≤ (c.edge s i).real a)
    (hEK : 0 ≤ (c.edge s (c.hosts.length + c.k)).real a) {f₀ f₁ : Frame} {sub : Subcell}
    (hsub : c.subcellOK s B f₀ f₁ sub = true) (h₀ : c.frameOK s B f₀ = true)
    (h₁ : c.frameOK s B f₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ f₀.x.val f₁.x.val) :
    ∑ r ∈ Finset.range (c.hosts.length + c.k),
        (∑ ρ ∈ Finset.range c.rays.length, c.weightReal ρ r) *
          (P ((c.edge s r).real a) - P ((c.edge s (r + 1)).real a)) ≤
      lerp μ ((phaseSum c.values (sub.cuts.map Prod.fst) sub.cfgs : ℝ) / (c.wden * f₀.Q))
        ((phaseSum c.values (sub.cuts.map Prod.snd) sub.cfgs : ℝ) / (c.wden * f₁.Q)) := by
  unfold Cell.subcellOK at hsub
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsub
  obtain ⟨⟨⟨⟨⟨⟨hc₀₁, hc₀₂⟩, hcN₁⟩, hcN₂⟩, hstrips⟩, -⟩, -⟩ := hsub
  obtain ⟨hQ₀, ha₀, hden₀, hedge₀, hholes₀, -⟩ := Cell.frameOK_real h₀
  obtain ⟨hQ₁, ha₁, hden₁, hedge₁, hholes₁, -⟩ := Cell.frameOK_real h₁
  unfold Cell.headOK at hhead
  simp only [Bool.and_eq_true] at hhead
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrays⟩, hconf⟩, helim⟩, -⟩, hwden⟩, -⟩,
    -⟩ := hhead
  rw [List.all_eq_true] at hrays hconf
  have hQ₀' : (0 : ℝ) < f₀.Q := by exact_mod_cast hQ₀
  have hQ₁' : (0 : ℝ) < f₁.Q := by exact_mod_cast hQ₁
  have hw : (0 : ℝ) < c.wden := by exact_mod_cast Nat.le_of_ble_eq_true hwden
  obtain ⟨hlen, hget⟩ := stripsOK_get hstrips
  -- the rays
  have hray (ρ : ℕ) (hρ : ρ < c.rays.length) : c.rays.getD ρ noRay ∈ c.rays := by
    rw [getD_of_lt _ _ hρ]
    exact List.getElem_mem hρ
  have hrayden (ρ : ℕ) (hρ : ρ < c.rays.length) :
      1 ≤ (c.rays.getD ρ noRay).den ∧ D % (c.rays.getD ρ noRay).den = 0 := by
    have := hrays _ (hray ρ hρ)
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at this
    exact ⟨this.1.1, this.1.2⟩
  have knot (f : Frame) (hQ : 0 < f.Q) (haf : (f.a : ℝ) = f.Q * f.x.val)
      (hdenf : ∀ r ∈ c.rays, f.Q % r.den = 0) (ρ : ℕ) (hρ : ρ < c.rays.length) :
      KnotFacts f (c.rays.getD ρ noRay) := by
    refine ⟨hQ, haf, ?_⟩
    obtain ⟨hd, -⟩ := hrayden ρ hρ
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero (hdenf _ (hray ρ hρ))
    rw [ht, Nat.mul_div_cancel_left _ (by omega : 0 < (c.rays.getD ρ noRay).den)]
    have : (0 : ℝ) < (c.rays.getD ρ noRay).den := by exact_mod_cast hd
    push_cast
    field_simp
  -- the edges, holes and cuts at `a`
  have hEl : ∀ i ≤ c.hosts.length + c.k, (c.edge s i).real a =
      lerp μ ((f₀.edges.getD i 0 : ℝ) / f₀.Q) ((f₁.edges.getD i 0 : ℝ) / f₁.Q) := by
    intro i hi
    rw [hedge₀ i hi, hedge₁ i hi, hμa, Aff.real_lerp]
  have hF : (holeEnds f₀).length = c.holes.length := by
    rw [holeEnds, List.length_map, (holesOK_get hholes₀).1]
  have hden : ∀ ρ < c.rays.length, 0 < ((c.rays.getD ρ noRay).phase).den ∧
      ∀ᶠ n in (U : Filter ℕ), ((c.rays.getD ρ noRay).phase).den ∣ n := by
    intro ρ hρ
    obtain ⟨hd, hmod⟩ := hrayden ρ hρ
    exact ⟨hd, hD.mono fun n hn => (Nat.dvd_of_mod_eq_zero hmod).trans hn⟩
  have hC : ∀ e ∈ c.conflicts.map (fun cf => (cf.1, cf.2.1)), e.1 < c.rays.length →
      e.2 < c.rays.length →
      PhaseConflict U ((c.rays.getD e.1 noRay).phase) ((c.rays.getD e.2 noRay).phase) := by
    intro e he _ _
    obtain ⟨cf, hcf, rfl⟩ := List.mem_map.mp he
    have := hconf cf hcf
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hd⟩, hmod⟩, hp₁⟩, hp₂⟩, hid⟩ := this
    exact ⟨hp₁, hp₂, cf.2.2, hd, hD.mono fun n hn => (Nat.dvd_of_mod_eq_zero hmod).trans hn, hid⟩
  have hG : ∀ f < (holeEnds f₀).length,
      ForbiddenInterval U S (holeReal μ f₀ f₁ f).1 (holeReal μ f₀ f₁ f).2 := fun f hf =>
    hole_forbidden hP ha hcaps hB hQ₀ hQ₁ hholes₀ hholes₁ hμ₀ hμ₁ hμa (hF ▸ hf)
  have hc : ∀ k < sub.cfgs.length,
      cutReal μ f₀ f₁ sub.cuts k ≤ cutReal μ f₀ f₁ sub.cuts (k + 1) := by
    intro k hk
    obtain ⟨h₁, h₂, -⟩ := hget k hk
    exact lerp_le hμ₀ hμ₁ (div_le_div_of_nonneg_right (by exact_mod_cast h₁) hQ₀'.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast h₂) hQ₁'.le)
  have hc₀ : cutReal μ f₀ f₁ sub.cuts 0 = 0 := by
    have : sub.cuts.getD 0 (0, 0) = sub.cuts.headD (1, 1) := by
      cases h : sub.cuts with
      | nil =>
        rw [h] at hlen
        simp at hlen
      | cons u _ => rfl
    simp only [cutReal, this, hc₀₁, hc₀₂]
    simp [lerp]
  have hcN : cutReal μ f₀ f₁ sub.cuts sub.cfgs.length = a := by
    have h := getLastD_eq_getD sub.cuts (0, 0)
    rw [hlen, Nat.add_sub_cancel] at h
    simp only [cutReal, ← h, hcN₁, hcN₂]
    rw [ha₀, ha₁, mul_div_cancel_left₀ _ hQ₀'.ne', mul_div_cancel_left₀ _ hQ₁'.ne', hμa]
  have hholds : ∀ k < sub.cfgs.length, ∀ ρ < c.rays.length,
      (c.stripAt sub.cfgs k ρ).Holds (c.hosts.length + c.k) (fun r => (c.edge s r).real a)
        (holeEnds f₀).length (holeReal μ f₀ f₁)
        (((c.rays.getD ρ noRay).phase).low a (cutReal μ f₀ f₁ sub.cuts k)
          (cutReal μ f₀ f₁ sub.cuts (k + 1)))
        (((c.rays.getD ρ noRay).phase).high a (cutReal μ f₀ f₁ sub.cuts k)
          (cutReal μ f₀ f₁ sub.cuts (k + 1))) := by
    intro k hk ρ hρ
    obtain ⟨-, -, -, hr₀, hr₁⟩ := hget k hk
    exact rayOK_holds ((raysOK_get hr₀).2 ρ hρ) ((raysOK_get hr₁).2 ρ hρ)
      (knot f₀ hQ₀ ha₀ hden₀ ρ hρ) (knot f₁ hQ₁ ha₁ hden₁ ρ hρ) hμ₀ hμ₁ hμa hEl
  have hbound : ∀ k < sub.cfgs.length, ∀ m,
      StripFeasible (c.conflicts.map fun cf => (cf.1, cf.2.1)) (c.stripAt sub.cfgs k) m →
      stripValue c.rays.length c.weightReal (c.stripAt sub.cfgs k) m ≤
        (c.values.getD (sub.cfgs.getD k 0) 0 : ℝ) / c.wden := by
    intro k hk m ⟨hm, hfeas⟩
    obtain ⟨-, -, hi, hr₀, -⟩ := hget k hk
    have hcv := c.configValue_sound (raysOK_get hr₀).1 helim (m := m) (fun ρ => hm ρ)
      (fun cf hcf h₁ h₂ => by
        have := hfeas _ (List.mem_map_of_mem hcf) h₁ h₂
        simp only [Cell.stripAt, RayCfg.strip] at this
        omega)
    have hv := valuesOK_get hvalues hi
    unfold stripValue Cell.weightReal
    simp only [← Finset.sum_div]
    rw [div_le_div_iff_of_pos_right hw]
    have := (Int.cast_le (R := ℝ)).mpr (hcv.trans hv)
    push_cast at this
    exact this
  have key := rayPhase_le (l := (U : Filter ℕ)) (E := fun r => (c.edge s r).real a)
    (ray := fun ρ => (c.rays.getD ρ noRay).phase) (C := c.conflicts.map fun cf => (cf.1, cf.2.1))
    (G := holeReal μ f₀ f₁) (c := cutReal μ f₀ f₁ sub.cuts) (strip := c.stripAt sub.cfgs)
    (w := c.weightReal) (g := fun k => (c.values.getD (sub.cfgs.getD k 0) 0 : ℝ) / c.wden)
    hP.toIsProfile (by simpa using (actualPeriod_mul hP ha (p := 1) le_rfl).mem) hP.scale ha
    hP.omits hE hEK hden hC hG hc hc₀ hcN hholds hbound
  refine key.trans (le_of_eq ?_)
  have hph₀ := phaseSum_eq c.values (sub.cuts.map Prod.fst) sub.cfgs (by simp [hlen])
    (fun k hk => by rw [getD_map_fst, getD_map_fst]; exact (hget k hk).1)
  have hph₁ := phaseSum_eq c.values (sub.cuts.map Prod.snd) sub.cfgs (by simp [hlen])
    (fun k hk => by rw [getD_map_snd, getD_map_snd]; exact (hget k hk).2.1)
  simp only [getD_map_fst, getD_map_snd] at hph₀ hph₁
  rw [hph₀, hph₁, Finset.sum_div, Finset.sum_div, ← lerp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hQ₀ne : (f₀.Q : ℝ) ≠ 0 := hQ₀'.ne'
  have hQ₁ne : (f₁.Q : ℝ) ≠ 0 := hQ₁'.ne'
  have hwne : (c.wden : ℝ) ≠ 0 := hw.ne'
  simp only [cutReal, lerp]
  field_simp
  ring


/-- **Soundness of a phase cell.** A cell checked at the cutoff `s`, the benchmark `B` and the
divisor `D` bounds the prefix mass at `s` by `B` at every least scale in `[lo, hi]`, along
targets divisible by `D` where the period caps hold. -/
theorem Cell.sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hcaps : PeriodCaps U S P) {D : ℕ} (hD : ∀ᶠ n in U, D ∣ n)
    {c : Cell} {s B : NQ} (hok : c.ok s B D = true) (hlo : (c.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (c.hi.val : ℝ)) : P s.val ≤ B.val := by
  by_contra! hB
  simp only [Cell.ok, Cell.headAll, Bool.and_eq_true, NQ.le_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhead, hx₀⟩, -⟩, -⟩, hx₁⟩, hsort⟩, hframes⟩, hvalues⟩, hsubs⟩ := hok
  rw [List.all_eq_true] at hframes
  have hhead' := hhead
  unfold Cell.headOK at hhead'
  simp only [Bool.and_eq_true, NQ.le_iff, NQ.lt_iff, Nat.ble_eq, NQ.val_ofNat, Nat.cast_zero,
    NQ.val_add, NQ.val_divNat, NQ.val_nsmul] at hhead'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo0, hlohi⟩, hM⟩, hk⟩, hmesh₁⟩, hmesh₂⟩, hhosts⟩, hchain⟩, -⟩, -⟩, -⟩,
    hrows⟩, -⟩, -⟩, hres⟩ := hhead'
  rw [List.all_eq_true] at hhosts hrows hres
  -- the scale and the mesh
  have hlo0' := (Rat.cast_lt (K := ℝ)).mpr hlo0
  rw [Rat.cast_zero] at hlo0'
  have ha : 0 < a := hlo0'.trans_le hlo
  have hM' : (0 : ℝ) < c.M := by exact_mod_cast hM
  have hlow : (s.val : ℝ) - c.k * a / c.M ≤ a := by
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hmesh₁
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at h₁
    have : (c.k : ℝ) * c.lo.val / c.M ≤ c.k * a / c.M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)) hM'.le
    linarith
  have hhigh : a ≤ (s.val : ℝ) - ((c.k - 1 : ℕ) : ℝ) * a / c.M := by
    have h₂ := (Rat.cast_le (K := ℝ)).mpr hmesh₂
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at h₂
    have : ((c.k - 1 : ℕ) : ℝ) * a / c.M ≤ ((c.k - 1 : ℕ) : ℝ) * c.hi.val / c.M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)) hM'.le
    linarith
  -- the edges decrease to `a`
  have hstep : ∀ r < c.hosts.length + c.k,
      (c.edge s (r + 1)).real a ≤ (c.edge s r).real a := by
    intro r hr
    rw [Cell.edge_real, Cell.edge_real]
    by_cases h₁ : r + 1 < c.hosts.length
    · rw [ite_eq_left h₁, ite_eq_left (by omega : r < c.hosts.length)]
      have := chain_get (q := fun x y => NQ.le y x) hchain (NQ.ofNat 0) r h₁
      exact (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp this)
    rw [ite_eq_right h₁]
    by_cases h₂ : r < c.hosts.length
    · rw [ite_eq_left h₂, show r + 1 - c.hosts.length = 0 by omega, edgeAff_real s hM,
        ite_eq_left (by omega : 0 < c.k)]
      have := hhosts (c.hosts.getD r (NQ.ofNat 0))
        (by rw [getD_of_lt _ _ h₂]; exact List.getElem_mem h₂)
      have := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp this)
      simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
      exact this.le
    · rw [ite_eq_right h₂, show r + 1 - c.hosts.length = r - c.hosts.length + 1 by omega]
      exact edgeAff_anti hM ha hhigh (Nat.le_succ _)
  have hE : ∀ i j, i ≤ j → j ≤ c.hosts.length + c.k →
      (c.edge s j).real a ≤ (c.edge s i).real a := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (hstep j (by omega)).trans (ih (by omega))
  have hedge (i : ℕ) : (c.edge s (c.hosts.length + i)).real a = (edgeAff s c.M c.k i).real a := by
    rw [Cell.edge_real, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hEK : 0 ≤ (c.edge s (c.hosts.length + c.k)).real a := by
    rw [hedge, edgeAff_real s hM, ite_eq_right (lt_irrefl _)]
    exact ha.le
  -- a subcell holding `a`
  have hx₀' := (Rat.cast_le (K := ℝ)).mpr hx₀
  have hx₁' := (Rat.cast_le (K := ℝ)).mpr hx₁
  have hlohi' := (Rat.cast_lt (K := ℝ)).mpr hlohi
  obtain ⟨f₀, hf₀, f₁, hf₁, sub, hsub, hlt, ha₀, ha₁⟩ := exists_subcell hsubs hsort
    (hx₀'.trans hlo) (hhi.trans hx₁') (hx₀'.trans_lt (hlohi'.trans_le hx₁'))
  set μ := (a - f₀.x.val) / ((f₁.x.val : ℝ) - f₀.x.val) with hμ
  have hd : (0 : ℝ) < (f₁.x.val : ℝ) - f₀.x.val := sub_pos.mpr hlt
  have hμ₀ : 0 ≤ μ := div_nonneg (sub_nonneg.mpr ha₀) hd.le
  have hμ₁ : μ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hμa : a = lerp μ f₀.x.val f₁.x.val := by
    rw [hμ, lerp]
    field_simp
    ring
  have hphase := Cell.phase_le hP ha hcaps hD hB hhead hvalues hE hEK hsub (hframes f₀ hf₀)
    (hframes f₁ hf₁) hμ₀ hμ₁ hμa
  -- the residual weights
  rw [Finset.sum_range_add] at hphase
  have hhosts0 : ∑ r ∈ Finset.range c.hosts.length,
      (∑ ρ ∈ Finset.range c.rays.length, c.weightReal ρ r) *
        (P ((c.edge s r).real a) - P ((c.edge s (r + 1)).real a)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have := hres r (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at this
    rw [Cell.weightReal_sum (Nat.le_of_ble_eq_true (by
      unfold Cell.headOK at hhead
      simp only [Bool.and_eq_true] at hhead
      exact hhead.1.1.2)) this.1 this.2, Nat.blt_eq.mpr hr', Bool.cond_true, SQ.val_ofNat]
    simp
  have hwden : 1 ≤ c.wden := by
    unfold Cell.headOK at hhead
    simp only [Bool.and_eq_true] at hhead
    exact Nat.le_of_ble_eq_true hhead.1.1.2
  have hphys : ∑ i ∈ Finset.range c.k,
      (∑ ρ ∈ Finset.range c.rays.length, c.weightReal ρ (c.hosts.length + i)) *
        (P ((c.edge s (c.hosts.length + i)).real a) -
          P ((c.edge s (c.hosts.length + i + 1)).real a)) =
      ∑ i ∈ Finset.range c.k, (1 - ((rowsCoef c.M c.rows i).val : ℝ)) *
        (P ((edgeAff s c.M c.k i).real a) - P ((edgeAff s c.M c.k (i + 1)).real a)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have := hres (c.hosts.length + i) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at this
    have hblt : Nat.blt (c.hosts.length + i) c.hosts.length = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      omega
    rw [Cell.weightReal_sum hwden this.1 this.2, hblt, Bool.cond_false, SQ.val_sub,
      SQ.val_ofNat, Nat.add_sub_cancel_left, hedge, add_assoc, hedge]
    push_cast
    rfl
  rw [hhosts0, zero_add, hphys] at hphase
  -- the rows
  have hgates (fr : Frame) (hfr : fr ∈ c.frames) :=
    (Cell.frameOK_real (hframes fr hfr)).2.2.2.2.2
  have hrowsle := rowsCoef_le (s := s) (M := c.M) (k := c.k) (a := a)
    (Δ := fun i => P ((edgeAff s c.M c.k i).real a) - P ((edgeAff s c.M c.k (i + 1)).real a))
    (rows := c.rows) fun w hw => Row.sound hP ha hcaps hD hM hlow hhigh (hrows w hw)
      fun g hg => by
        rw [hμa, Aff.real_lerp, ← lerp_const μ 0]
        exact lerp_le hμ₀ hμ₁ (hgates f₀ hf₀ w hw g hg) (hgates f₁ hf₁ w hw g hg)
  have hcost := rowsCostReal_lerp_le s c.M c.k c.rows hμ₀ hμ₁ f₀.x.val f₁.x.val
  rw [← hμa] at hcost
  -- the bounds at both knots
  unfold Cell.subcellOK at hsub
  simp only [Bool.and_eq_true] at hsub
  have hknot (fr : Frame) (hfr : fr ∈ c.frames) (cuts : List ℕ)
      (hb : c.boundOK s B fr cuts sub.cfgs = true) :
      rowsCostReal s c.M c.k fr.x.val c.rows +
        (phaseSum c.values cuts sub.cfgs : ℝ) / (c.wden * fr.Q) ≤ B.val := by
    have hQ := (Cell.frameOK_real (hframes fr hfr)).1
    have hb' := (Rat.cast_le (K := ℝ)).mpr ((SQ.le_iff _ _).mp hb)
    rw [SQ.val_add, SQ.val_ofNQ, SQ.val_ofNQ, NQ.val_ofFrac _ (Nat.mul_pos (by omega) hQ),
      Rat.cast_add, rowsCost_val] at hb'
    push_cast at hb'
    exact hb'
  have hb₀ := hknot f₀ hf₀ _ hsub.1.2
  have hb₁ := hknot f₁ hf₁ _ hsub.2
  -- the telescoping sum of the physical bins is the prefix mass at the cutoff
  have htel := Finset.sum_range_sub' (fun i => P ((edgeAff s c.M c.k i).real a)) c.k
  rw [edgeAff_real s hM, edgeAff_real s hM, ite_eq_left (by omega : 0 < c.k),
    ite_eq_right (lt_irrefl _), Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a
      le_rfl] at htel
  simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, Finset.sum_sub_distrib] at htel
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at hphase
  have hfin := lerp_le hμ₀ hμ₁ hb₀ hb₁
  rw [lerp_add, lerp_const] at hfin
  linarith

end Erdos361.Certificates.Cert8A
