module

public import Erdos361.Exact.FifthsBridgeHoles
public import Erdos361.Certificates.Row6Mid.Sound
public import Erdos361.Certificates.Row5Mid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict signed-phase bounds

Apply the phase estimate with the open holes at equality. The benchmark
changes only for the two cost comparisons at the ends of each subcell.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.Row6Mid.Fifths

open Erdos361 Erdos361.Shared
open Cert8A (Aff Frame Subcell holeEnds holesOK_get KnotFacts holeReal cutReal stripsOK_get
  raysOK_get rayOK_holds noCfg RayCfg level sv getD_of_lt getLastD_eq_getD phaseSum phaseSum_eq
  getD_map_fst getD_map_snd lerp lerp_le lerp_sum actualPeriod_mul costReal lerp_add lerp_const)
open T7Phase (Group configValue prefix_le_configValue rayAt rays)

private theorem phase_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {s B : NQ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (ha1 : a < 1) (hcaps : ShortCaps U S P)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : (B.val : ℝ) ≤ P s.val)
    (hBs : 2 * (B.val : ℝ) < s.val)
    {g : Group} {c : Cell} (hshape : strictHoles g.holes = true)
    (hcfg : g.configs.all (fun cfg => Nat.beq cfg.length 2 &&
      cfg.all fun rc => Nat.ble rc.top level) = true)
    (hwden : 1 ≤ c.wden)
    (hvalues : (g.configs.zip c.values).all (fun cv =>
      Nat.ble (configValue c.weights cv.1).1 (cv.2 + (configValue c.weights cv.1).2)) = true)
    (hvlen : c.values.length = g.configs.length)
    (hE : ∀ i j, i ≤ j → j ≤ g.K → (g.edge j).real a ≤ (g.edge i).real a)
    (hEK : 0 ≤ (g.edge g.K).real a) {f₀ f₁ : Frame} {sub : Subcell}
    (hsub : g.subcellOK f₀ f₁ sub = true) (h₀ : frameOKAt s B g f₀ = true)
    (h₁ : frameOKAt s B g f₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ f₀.x.val f₁.x.val) :
    ∑ r ∈ Finset.range g.K, (∑ _ρ ∈ Finset.range 2, c.weightReal r) *
        (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) ≤
      lerp μ ((phaseSum c.values (sub.cuts.map Prod.fst) sub.cfgs : ℝ) / (c.wden * f₀.Q))
        ((phaseSum c.values (sub.cuts.map Prod.snd) sub.cfgs : ℝ) / (c.wden * f₁.Q)) := by
  unfold T7Phase.Group.subcellOK at hsub
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsub
  obtain ⟨⟨⟨⟨hc₀₁, hc₀₂⟩, hcN₁⟩, hcN₂⟩, hstrips⟩ := hsub
  obtain ⟨hQ₀, h2₀, ha₀, hedge₀, hholes₀⟩ := frameOK_real h₀
  obtain ⟨hQ₁, h2₁, ha₁, hedge₁, hholes₁⟩ := frameOK_real h₁
  have hQ₀' : (0 : ℝ) < f₀.Q := by exact_mod_cast hQ₀
  have hQ₁' : (0 : ℝ) < f₁.Q := by exact_mod_cast hQ₁
  have hw : (0 : ℝ) < c.wden := by exact_mod_cast hwden
  obtain ⟨hlen, hget⟩ := stripsOK_get hstrips
  have hR : rays.length = 2 := rfl
  -- the rays
  have knot (f : Frame) (hQ : 0 < f.Q) (h2 : f.Q % 2 = 0) (haf : (f.a : ℝ) = f.Q * f.x.val)
      (ρ : ℕ) (hρ : ρ < 2) : KnotFacts f (rayAt ρ) := by
    refine ⟨hQ, haf, ?_⟩
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h2
    interval_cases ρ <;>
    · simp only [rayAt, rays, List.getD_cons_zero, List.getD_cons_succ]
      rw [ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      push_cast
      ring
  have hEl : ∀ i ≤ g.K, (g.edge i).real a =
      lerp μ ((f₀.edges.getD i 0 : ℝ) / f₀.Q) ((f₁.edges.getD i 0 : ℝ) / f₁.Q) := by
    intro i hi
    rw [hedge₀ i hi, hedge₁ i hi, hμa, Aff.real_lerp]
  have hF : (holeEnds f₀).length = g.holes.length := by
    rw [holeEnds, List.length_map, (holesOK_get hholes₀).1]
  have hden : ∀ ρ < 2,
      0 < (rayAt ρ).phase.den ∧ ∀ᶠ n in (U : Filter ℕ), (rayAt ρ).phase.den ∣ n := by
    intro ρ hρ
    have h2 : (rayAt ρ).phase.den = 2 := by interval_cases ρ <;> rfl
    rw [h2]
    exact ⟨by norm_num, h420.mono fun n hn => (by norm_num : (2 : ℕ) ∣ 420).trans hn⟩
  have hC : ∀ e ∈ [((0 : ℕ), (1 : ℕ))], e.1 < 2 → e.2 < 2 →
      PhaseConflict U ((rayAt e.1).phase) ((rayAt e.2).phase) := by
    intro e he _ _
    rw [List.mem_singleton] at he
    subst he
    exact ⟨rfl, rfl, 1, one_pos, Eventually.of_forall fun n => one_dvd n, rfl⟩
  have hG : ∀ f < (holeEnds f₀).length,
      ForbiddenInterval U S (holeReal μ f₀ f₁ f).1 (holeReal μ f₀ f₁ f).2 := fun f hf =>
    hole_forbidden_eq hP ha ha1 hcaps hB hBs hQ₀ hQ₁ hholes₀ hholes₁ hμ₀ hμ₁ hμa (hF ▸ hf)
      hshape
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
  have hholds : ∀ k < sub.cfgs.length, ∀ ρ < 2,
      (g.stripAt sub.cfgs k ρ).Holds g.K (fun r => (g.edge r).real a)
        (holeEnds f₀).length (holeReal μ f₀ f₁)
        ((rayAt ρ).phase.low a (cutReal μ f₀ f₁ sub.cuts k)
          (cutReal μ f₀ f₁ sub.cuts (k + 1)))
        ((rayAt ρ).phase.high a (cutReal μ f₀ f₁ sub.cuts k)
          (cutReal μ f₀ f₁ sub.cuts (k + 1))) := by
    intro k hk ρ hρ
    obtain ⟨-, -, -, hr₀, hr₁⟩ := hget k hk
    exact rayOK_holds ((raysOK_get hr₀).2 ρ (hR ▸ hρ)) ((raysOK_get hr₁).2 ρ (hR ▸ hρ))
      (knot f₀ hQ₀ h2₀ ha₀ ρ hρ) (knot f₁ hQ₁ h2₁ ha₁ ρ hρ) hμ₀ hμ₁ hμa hEl
  have hbound : ∀ k < sub.cfgs.length, ∀ m,
      StripFeasible [(0, 1)] (g.stripAt sub.cfgs k) m →
      stripValue 2 (fun _ r => c.weightReal r) (g.stripAt sub.cfgs k) m ≤
        (c.values.getD (sub.cfgs.getD k 0) 0 : ℝ) / c.wden := by
    intro k hk m ⟨hm, hfeas⟩
    obtain ⟨-, -, hi, hr₀, -⟩ := hget k hk
    obtain ⟨cfg, hcfgdef⟩ : ∃ cfg, g.configs.getD (sub.cfgs.getD k 0) [] = cfg := ⟨_, rfl⟩
    have hst (ρ : ℕ) : g.stripAt sub.cfgs k ρ = (cfg.getD ρ noCfg).strip := by
      rw [T7Phase.Group.stripAt, hcfgdef]
    -- the configuration has two rays at or below the origin level
    have hcfgmem : cfg ∈ g.configs := by
      rw [← hcfgdef, getD_of_lt _ _ hi]
      exact List.getElem_mem hi
    rw [List.all_eq_true] at hcfg
    have hc' := hcfg cfg hcfgmem
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at hc'
    have htop (ρ : ℕ) (hρ : ρ < 2) : (cfg.getD ρ noCfg).top ≤ level := by
      rw [getD_of_lt _ _ (by omega)]
      exact hc'.2 _ (List.getElem_mem _)
    -- one ray at most holds a nonempty segment
    have hone : m 0 = 0 ∨ m 1 = 0 := by
      by_contra hne
      rw [not_or] at hne
      have := hfeas (0, 1) (List.mem_singleton_self _) (Nat.pos_of_ne_zero hne.1)
        (Nat.pos_of_ne_zero hne.2)
      have h0 := htop 0 (by norm_num)
      have h1 := htop 1 (by norm_num)
      rw [hst, hst] at this
      simp only [RayCfg.strip, level] at this
      unfold level at h0 h1
      omega
    -- the value of the segment
    have hv : ∀ ρ < 2, (∑ i ∈ Finset.range (m ρ),
        sv (c.weights.getD ((cfg.getD ρ noCfg).bins.getD i 0) (0, 0)) : ℤ) ≤
          (c.values.getD (sub.cfgs.getD k 0) 0 : ℤ) := by
      intro ρ hρ
      have h₁ := prefix_le_configValue c.weights cfg hρ (m := m ρ) (by
        have := hm ρ
        rw [hst] at this
        simpa [RayCfg.strip] using this)
      have hvi : (sub.cfgs.getD k 0) < c.values.length := hvlen ▸ hi
      rw [List.all_eq_true] at hvalues
      have hmem : (cfg, c.values.getD (sub.cfgs.getD k 0) 0) ∈ g.configs.zip c.values := by
        rw [← hcfgdef, getD_of_lt _ _ hi, getD_of_lt _ _ hvi]
        have := List.getElem_mem (l := g.configs.zip c.values)
          (by rw [List.length_zip]; exact lt_min hi hvi : sub.cfgs.getD k 0 < _)
        rwa [List.getElem_zip] at this
      have h₂ := hvalues _ hmem
      simp only [Nat.ble_eq] at h₂
      unfold sv at h₁ ⊢
      omega
    unfold stripValue Cell.weightReal
    simp only [← Finset.sum_div, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [div_le_div_iff_of_pos_right hw]
    simp only [hst, RayCfg.strip]
    rcases hone with h | h
    · rw [h, Finset.sum_range_zero, zero_add]
      exact_mod_cast hv 1 (by norm_num)
    · rw [h, Finset.sum_range_zero, add_zero]
      exact_mod_cast hv 0 (by norm_num)
  have key := rayPhase_le (l := (U : Filter ℕ)) (E := fun r => (g.edge r).real a)
    (ray := fun ρ => (rayAt ρ).phase) (C := [(0, 1)]) (G := holeReal μ f₀ f₁)
    (c := cutReal μ f₀ f₁ sub.cuts) (strip := g.stripAt sub.cfgs)
    (w := fun _ r => c.weightReal r)
    (g := fun k => (c.values.getD (sub.cfgs.getD k 0) 0 : ℝ) / c.wden)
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

private theorem cell_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {s B : NQ}
    (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : (s.val : ℝ) < 1) (hBs : 2 * (B.val : ℝ) < s.val)
    {g : Group} {c : Cell} (hg : groupOKAt s B g = true) (hc : c.okAt s B g = true)
    (hcosts : strictCost (g, c) = true) (hB : (B.val : ℝ) ≤ P s.val)
    (hlo : (g.lo.val : ℝ) ≤ a) (hhi : a ≤ (g.hi.val : ℝ))
    (hrows : ∀ r ∈ c.rows, r.1.HoldsAt (s.val : ℝ) g c P a) :
    P (s.val : ℝ) ≤ (strictBench.val : ℝ) := by
  simp only [strictCost, Bool.and_eq_true] at hcosts
  have hg' := hg
  simp only [groupOKAt, Bool.and_eq_true] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo0, hlohi⟩, -⟩, -⟩, -⟩, hx₀⟩, -⟩, -⟩, hx₁⟩, hsort⟩, -⟩, hframes⟩, hcfg⟩,
    hsubs⟩ := hg'
  rw [List.all_eq_true] at hframes
  have hc' := hc
  simp only [Cell.okAt, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨hrowsok, hwden⟩, -⟩, hres⟩, hvlen⟩, hvalues⟩, -⟩ := hc'
  have hwden' := Nat.le_of_ble_eq_true hwden
  have hw : (0 : ℝ) < c.wden := by exact_mod_cast hwden'
  -- the scale
  have ha : 0 < a := by
    have := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hlo0)
    rw [NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero] at this
    exact this.trans_le hlo
  have hzero : ∀ z ≤ a, P z = 0 := fun z hz =>
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  obtain ⟨hE0, hEK, hE⟩ := edges_real hg hlo hhi
  have ha1 : a < 1 := by
    have := hE 0 g.K (Nat.zero_le _) le_rfl
    rw [hE0, hEK] at this
    exact this.trans_lt hs₁
  -- a subcell holding `a`
  have hx₀' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hx₀)
  have hx₁' := (Rat.cast_le (K := ℝ)).mpr ((NQ.le_iff _ _).mp hx₁)
  have hlohi' := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hlohi)
  obtain ⟨f₀, hf₀, f₁, hf₁, sub, hsub, -, hlt, ha₀, ha₁, hb⟩ :=
    exists_subcell (B := strictBench) hsubs hsort
      (hx₀'.trans hlo) (hhi.trans hx₁') (hx₀'.trans_lt (hlohi'.trans_le hx₁'))
  obtain ⟨hb₀, hb₁⟩ := hb c hcosts.2
  set μ := (a - f₀.x.val) / ((f₁.x.val : ℝ) - f₀.x.val) with hμ
  have hd : (0 : ℝ) < (f₁.x.val : ℝ) - f₀.x.val := sub_pos.mpr hlt
  have hμ₀ : 0 ≤ μ := div_nonneg (sub_nonneg.mpr ha₀) hd.le
  have hμ₁ : μ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hμa : a = lerp μ f₀.x.val f₁.x.val := by
    rw [hμ, lerp]
    field_simp
    ring
  -- the residual weights
  have hphase := phase_eq hP ha ha1 hcaps h420 hB hBs hcosts.1 hcfg hwden' hvalues
    (Nat.eq_of_beq_eq_true hvlen) hE (by rw [hEK]; exact ha.le) hsub (hframes f₀ hf₀)
    (hframes f₁ hf₁) hμ₀ hμ₁ hμa
  have hwsum : ∀ r < g.K,
      ∑ _ρ ∈ Finset.range 2, c.weightReal r = 1 - ((c.rowsCoef r).val : ℝ) := by
    intro r hr
    have h := (List.all_eq_true.mp hres) r (List.mem_range.mpr hr)
    simp only [Bool.and_eq_true, SQ.le_iff] at h
    have heq := le_antisymm h.1 h.2
    rw [SQ.val_nsmul, SQ.val_nsmul, SQ.val_sub, SQ.val_sub, SQ.val_ofNat, SQ.val_ofNat,
      SQ.val_ofNat] at heq
    have heq' := congrArg (Rat.cast (K := ℝ)) heq
    push_cast at heq'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Cell.weightReal, sv]
    push_cast
    field_simp
    linarith
  rw [Finset.sum_congr rfl fun r hr => by rw [hwsum r (Finset.mem_range.mp hr)]] at hphase
  simp only [Cell.rowsCoef_val, sub_mul, one_mul, Finset.sum_sub_distrib] at hphase
  -- the rows
  have hrowsle := sum_rows_le (K := g.K)
    (Δ := fun r => P ((g.edge r).real a) - P ((g.edge (r + 1)).real a))
    (C := fun w => costReal (w.1.cost g) a) (rs := c.rows)
    fun w hw => Row.sound hg hzero hlo hhi ((List.all_eq_true.mp hrowsok) w hw) (hrows w hw)
  beta_reduce at hrowsle
  -- the bounds at both knots
  have hknot {fr : Frame} (hfr : fr ∈ g.frames) {cuts : List ℕ}
      (hb : c.boundOKAt strictBench g fr cuts sub.cfgs = true) :
      (c.rows.map fun r => (r.2.val : ℝ) * costReal (r.1.cost g) fr.x.val).sum +
          (phaseSum c.values cuts sub.cfgs : ℝ) / (c.wden * fr.Q) ≤ strictBench.val := by
    simp only [Cell.boundOKAt, SQ.le_iff] at hb
    have hQ := (frameOK_real (hframes fr hfr)).1
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    rw [SQ.val_add, SQ.val_ofNQ, SQ.val_ofNQ, NQ.val_ofFrac _ (Nat.mul_pos hwden' hQ),
      Rat.cast_add, Cell.rowsCost_val] at hb'
    push_cast at hb'
    exact hb'
  have hk₀ := hknot hf₀ hb₀
  have hk₁ := hknot hf₁ hb₁
  have hcost := rows_lerp_le g (x₀ := f₀.x) (x₁ := f₁.x) hμ₀ hμ₁ c.rows
  rw [← hμa] at hcost
  -- the bins telescope to the prefix mass at the cutoff
  have htel := Finset.sum_range_sub' (fun r => P ((g.edge r).real a)) g.K
  simp only [hE0, hEK, hzero a le_rfl, sub_zero, Finset.sum_sub_distrib] at htel
  have hfin := lerp_le hμ₀ hμ₁ hk₀ hk₁
  rw [lerp_add, lerp_const] at hfin
  linarith

open Row5Mid

/-- No checked tiling with strict endpoint costs supports an equality profile. -/
theorem strict {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {lo hi : NQ} {tq dq : Option ℕ} {cells : List (Group × Cell)}
    (ht : TilingAt phaseCutoff phaseBound lo hi tq dq cells) (hs : cells.all strictCost = true)
    (hm : P (59 / 140) = 1 / 10)
    (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ (hi.val : ℝ))
    (hrows : ∀ (g : Group) (c : Cell), groupOKAt phaseCutoff phaseBound g = true → c.okAt phaseCutoff phaseBound g = true → c.tq = tq →
      c.dq = dq → (g.lo.val : ℝ) ≤ a → a ≤ (g.hi.val : ℝ) → ∀ r ∈ c.rows,
        r.1.HoldsAt phaseCutoff.val g c P a) : False := by
  have hcut : (phaseCutoff.val : ℝ) = 59 / 140 := by norm_num [phaseCutoff, NQ.val, NQ.den]
  have hb : (phaseBound.val : ℝ) = 1 / 10 := by norm_num [phaseBound, NQ.val, NQ.den]
  obtain ⟨lh, hmem, h₁, h₂⟩ := chainCovers_mem ht.2 hlo hhi
  obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hg, hc, htq, hdq⟩ := ht.1 gc hgc
  have h := cell_eq (s := phaseCutoff) (B := phaseBound) hP hcaps h420 (by norm_num [hcut])
    (by norm_num [hb, hcut]) hg hc (List.all_eq_true.mp hs gc hgc)
    (by rw [hb, hcut, hm]) h₁ h₂ (hrows _ _ hg hc htq hdq h₁ h₂)
  rw [hcut, hm] at h
  norm_num [strictBench, NQ.val, NQ.den] at h

end Erdos361.Certificates.Row6Mid.Fifths
