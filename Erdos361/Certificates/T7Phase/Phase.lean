module

public import Erdos361.Certificates.Cert8A.Sound
public import Erdos361.Certificates.T7Phase.Checker
import Mathlib.Tactic.IntervalCases

/-! # The phase bound of a subcell

At a scale `a` between the knots `x₀ < x₁` of a checked subcell, at `a = lerp μ x₀ x₁`, the
phase cuts, hole ends and bin edges at `a` are the interpolations of their knot values. The
positions of the two rays checked at both knots satisfy the strip data of `rayPhase_le` at `a`
(`Cert8A.rayOK_holds`), every hole is forbidden (`Cert8A.hole_forbidden`), and the two rays
conflict, so a feasible choice of top segments takes one ray only and the configuration values
bound the strip values. Hence the residual weights of the bin masses are at most the
interpolated strip sums. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Certificates.T7Phase

open Erdos361 Erdos361.Shared Cert8A

/-- The checks of a knot, over the reals. -/
theorem Group.frameOK_real {g : Group} {fr : Frame} (h : g.frameOK fr = true) :
    0 < fr.Q ∧ fr.Q % 2 = 0 ∧ (fr.a : ℝ) = fr.Q * fr.x.val ∧
      (∀ r ≤ g.K, (fr.edges.getD r 0 : ℝ) / fr.Q = (g.edge r).real fr.x.val) ∧
      holesOK cutoff bench fr.x fr.Q g.holes fr.pieces = true := by
  unfold Group.frameOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, NQ.le_iff, SQ.le_iff, List.all_eq_true,
    List.mem_range, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hQ, h2⟩, ha₁⟩, ha₂⟩, -⟩, hedges⟩, hholes⟩ := h
  have hQ' : (0 : ℝ) < fr.Q := by exact_mod_cast hQ
  refine ⟨hQ, h2, ?_, fun r hr => ?_, hholes⟩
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

/-- A subcell holding a scale `a` of the group. -/
theorem Group.exists_subcell {g : Group} {a : ℝ} {d : Frame} :
    ∀ {fs : List Frame} {ss : List Subcell}, g.subcellsOK fs ss = true →
      (fs.zip fs.tail).all (fun ff => NQ.lt ff.1.x ff.2.x) = true →
      ((fs.headD d).x.val : ℝ) ≤ a → a ≤ ((fs.getLastD d).x.val : ℝ) →
      ((fs.headD d).x.val : ℝ) < ((fs.getLastD d).x.val : ℝ) →
      ∃ f₀ ∈ fs, ∃ f₁ ∈ fs, ∃ sub, g.subcellOK f₀ f₁ sub = true ∧ sub ∈ ss ∧
        (f₀.x.val : ℝ) < f₁.x.val ∧ (f₀.x.val : ℝ) ≤ a ∧ a ≤ (f₁.x.val : ℝ) ∧
        ∀ c : Cell, c.boundsOK g fs ss = true →
          c.boundOK g f₀ (sub.cuts.map Prod.fst) sub.cfgs = true ∧
            c.boundOK g f₁ (sub.cuts.map Prod.snd) sub.cfgs = true
  | [_], [], _, _, _, _, hlt => by simp at hlt
  | f₀ :: f₁ :: fs, sub :: ss, h, hsort, h₀, h₁, _ => by
    simp only [Group.subcellsOK, Bool.and_eq_true] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      NQ.lt_iff] at hsort
    have hlt : (f₀.x.val : ℝ) < f₁.x.val := (Rat.cast_lt (K := ℝ)).mpr hsort.1
    rw [List.getLastD_cons] at h₁
    rcases le_or_gt a f₁.x.val with ha | ha
    · refine ⟨f₀, by simp, f₁, by simp, sub, h.1, by simp, hlt, h₀, ha, fun c hc => ?_⟩
      simp only [Cell.boundsOK, Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2⟩
    · obtain ⟨g₀, hg₀, g₁, hg₁, sub', hsub, hmem, hlt', hle₀, hle₁, hb⟩ :=
        Group.exists_subcell (fs := f₁ :: fs) h.2 (by simpa using hsort.2) ha.le h₁
          (ha.trans_le h₁)
      refine ⟨g₀, List.mem_cons_of_mem _ hg₀, g₁, List.mem_cons_of_mem _ hg₁, sub', hsub,
        List.mem_cons_of_mem _ hmem, hlt', hle₀, hle₁, fun c hc => hb c ?_⟩
      simp only [Cell.boundsOK, Bool.and_eq_true] at hc
      exact hc.2
  | [], _, h, _, _, _, _ => by simp [Group.subcellsOK] at h
  | [_], _ :: _, h, _, _, _, _ => by simp [Group.subcellsOK] at h
  | _ :: _ :: _, [], h, _, _, _, _ => by simp [Group.subcellsOK] at h

/-- The weight of either ray on the bin `r`. -/
noncomputable def Cell.weightReal (c : Cell) (r : ℕ) : ℝ :=
  (sv (c.weights.getD r (0, 0)) : ℝ) / c.wden

/-- The best top segment of either ray bounds every top segment of one ray. -/
theorem prefix_le_configValue (w : List Signed) (cfg : List RayCfg) {ρ m : ℕ} (hρ : ρ < 2)
    (hm : m ≤ (cfg.getD ρ noCfg).bins.length) :
    ∑ i ∈ Finset.range m, sv (w.getD ((cfg.getD ρ noCfg).bins.getD i 0) (0, 0)) ≤
      sv (configValue w cfg) := by
  have key (bins : List ℕ) (hm : m ≤ bins.length) :
      ∑ i ∈ Finset.range m, sv (w.getD (bins.getD i 0) (0, 0)) ≤
        sv (listMax (prefixValues w (0, 0) bins)) := by
    have h := sv_prefixValues w bins (0, 0) m hm
    have hmem : (prefixValues w (0, 0) bins).getD m (0, 0) ∈ prefixValues w (0, 0) bins := by
      rw [getD_of_lt _ _ (by rw [length_prefixValues]; omega)]
      exact List.getElem_mem _
    have := le_listMax hmem
    simp only [sv, Nat.cast_zero, sub_zero, zero_add] at h this ⊢
    omega
  unfold configValue
  rw [sv_smax]
  interval_cases ρ
  · exact (key _ (by simpa [noCfg] using hm)).trans (le_max_left _ _)
  · exact (key _ (by simpa [noCfg] using hm)).trans (le_max_right _ _)

/-- The ray `ρ` of a group. -/
def rayAt (ρ : ℕ) : Ray := rays.getD ρ noRay

/-- The strip data of ray `ρ` on strip `k`. -/
def Group.stripAt (g : Group) (cfgs : List ℕ) (k ρ : ℕ) : RayStrip :=
  ((g.configs.getD (cfgs.getD k 0) []).getD ρ noCfg).strip

/-- **The phase bound of a subcell.** At a scale `a` between the knots of a checked subcell,
the residual weights of the bin masses are at most the interpolated strip sums. -/
theorem Group.phase_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : PeriodCaps U S P)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : (bench.val : ℝ) < P cutoff.val) {g : Group} {c : Cell}
    (hcfg : g.configs.all (fun cfg => Nat.beq cfg.length 2 &&
      cfg.all fun rc => Nat.blt rc.top level) = true)
    (hwden : 1 ≤ c.wden)
    (hvalues : (g.configs.zip c.values).all (fun cv =>
      Nat.ble (configValue c.weights cv.1).1 (cv.2 + (configValue c.weights cv.1).2)) = true)
    (hvlen : c.values.length = g.configs.length)
    (hE : ∀ i j, i ≤ j → j ≤ g.K → (g.edge j).real a ≤ (g.edge i).real a)
    (hEK : 0 ≤ (g.edge g.K).real a) {f₀ f₁ : Frame} {sub : Subcell}
    (hsub : g.subcellOK f₀ f₁ sub = true) (h₀ : g.frameOK f₀ = true)
    (h₁ : g.frameOK f₁ = true) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hμa : a = lerp μ f₀.x.val f₁.x.val) :
    ∑ r ∈ Finset.range g.K, (∑ _ρ ∈ Finset.range 2, c.weightReal r) *
        (P ((g.edge r).real a) - P ((g.edge (r + 1)).real a)) ≤
      lerp μ ((phaseSum c.values (sub.cuts.map Prod.fst) sub.cfgs : ℝ) / (c.wden * f₀.Q))
        ((phaseSum c.values (sub.cuts.map Prod.snd) sub.cfgs : ℝ) / (c.wden * f₁.Q)) := by
  unfold Group.subcellOK at hsub
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsub
  obtain ⟨⟨⟨⟨hc₀₁, hc₀₂⟩, hcN₁⟩, hcN₂⟩, hstrips⟩ := hsub
  obtain ⟨hQ₀, h2₀, ha₀, hedge₀, hholes₀⟩ := Group.frameOK_real h₀
  obtain ⟨hQ₁, h2₁, ha₁, hedge₁, hholes₁⟩ := Group.frameOK_real h₁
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
      rw [Group.stripAt, hcfgdef]
    -- the configuration has two rays below the origin level
    have hcfgmem : cfg ∈ g.configs := by
      rw [← hcfgdef, getD_of_lt _ _ hi]
      exact List.getElem_mem hi
    rw [List.all_eq_true] at hcfg
    have hc' := hcfg cfg hcfgmem
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at hc'
    have htop (ρ : ℕ) (hρ : ρ < 2) : (cfg.getD ρ noCfg).top < level := by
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

end Erdos361.Certificates.T7Phase
