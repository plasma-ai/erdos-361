module

public import Erdos361.Certificates.Cert8A.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the configuration values of Certificates 8.A and 8.B

A choice of top segments takes `m ρ` listed positions of each ray. Its value is the sum of the
prefix sums of the weights. Eliminating a ray `c` into its parent `p` adds to each option of
`p` the best option of `c` compatible with it, and a choice that respects the conflict between
`c` and `p` picks compatible options. So the sum over the rays still alive of their table
entries at the choice never decreases, and at the end it is at most the sum of the row
maxima: the configuration value. -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert8A

/-- The integer value `pos - neg` of a signed integer. -/
def sv (u : Signed) : ℤ := u.1 - u.2

/-- The value of a sum. -/
theorem sv_sadd (u v : Signed) : sv (sadd u v) = sv u + sv v := by
  simp only [sv, sadd, Nat.add_eq]
  push_cast
  ring

/-- The value of the larger. -/
theorem sv_smax (u v : Signed) : sv (smax u v) = max (sv u) (sv v) := by
  unfold smax sv
  cases h : Nat.ble (Nat.add u.1 v.2) (Nat.add v.1 u.2)
  · have hlt : ¬ Nat.add u.1 v.2 ≤ Nat.add v.1 u.2 := by
      rw [← Nat.ble_eq, h]
      exact Bool.false_ne_true
    simp only [Nat.add_eq] at hlt
    rw [Bool.cond_false, max_eq_left (by omega)]
  · have hle : Nat.add u.1 v.2 ≤ Nat.add v.1 u.2 := by rw [← Nat.ble_eq]; exact h
    simp only [Nat.add_eq] at hle
    rw [Bool.cond_true, max_eq_right (by omega)]

/-- The default configuration of a ray. -/
def noCfg : RayCfg := ⟨0, [], 0⟩

/-- The default ray. -/
def noRay : Ray := ⟨0, 1, false, 0⟩

/-! ## Folds -/

/-- A fold of `smax` bounds its start and every element. -/
theorem foldl_smax_ge : ∀ (l : List Signed) (init : Signed),
    sv init ≤ sv (l.foldl smax init) ∧ ∀ x ∈ l, sv x ≤ sv (l.foldl smax init)
  | [], init => ⟨le_rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  | y :: l, init => by
    obtain ⟨h₁, h₂⟩ := foldl_smax_ge l (smax init y)
    rw [sv_smax] at h₁
    refine ⟨(le_max_left _ _).trans h₁, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h₁
    · exact h₂ x hx

/-- The largest entry bounds every entry. -/
theorem le_listMax {l : List Signed} {x : Signed} (hx : x ∈ l) : sv x ≤ sv (listMax l) :=
  (foldl_smax_ge l _).2 x hx

/-- A conditional fold of `smax` bounds its start and every element meeting the condition. -/
theorem foldl_cond_smax_ge (q : ℕ → Bool) : ∀ (l : List (ℕ × Signed)) (init : Signed),
    sv init ≤ sv (l.foldl (fun acc ov => cond (q ov.1) (smax acc ov.2) acc) init) ∧
      ∀ ov ∈ l, q ov.1 = true →
        sv ov.2 ≤ sv (l.foldl (fun acc ov => cond (q ov.1) (smax acc ov.2) acc) init)
  | [], init => ⟨le_rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  | y :: l, init => by
    simp only [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := foldl_cond_smax_ge q l (cond (q y.1) (smax init y.2) init)
    cases hy : q y.1
    · rw [hy, Bool.cond_false] at h₁ h₂
      refine ⟨h₁, fun ov hov hq => ?_⟩
      rcases List.mem_cons.mp hov with rfl | hov
      · rw [hy] at hq
        exact absurd hq Bool.false_ne_true
      · exact h₂ ov hov hq
    · rw [hy, Bool.cond_true] at h₁ h₂
      have h₃ := h₁
      rw [sv_smax] at h₃
      refine ⟨(le_max_left _ _).trans h₃, fun ov hov hq => ?_⟩
      rcases List.mem_cons.mp hov with rfl | hov
      · exact (le_max_right _ _).trans h₃
      · exact h₂ ov hov hq

/-- An entry within range. -/
theorem getD_of_lt {α : Type} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The entries of a list indexed by `range`. -/
theorem getElem_range_zip {α : Type} (l : List α) {o : ℕ} (ho : o < l.length) :
    ((List.range l.length).zip l)[o]'(by simpa using ho) = (o, l[o]) := by
  simp [List.getElem_zip, List.getElem_range]

/-- An entry of a list, with its index, lies in the list indexed by `range`. -/
theorem mem_range_zip {α : Type} (l : List α) (d : α) {o : ℕ} (ho : o < l.length) :
    (o, l.getD o d) ∈ (List.range l.length).zip l := by
  rw [getD_of_lt _ _ ho, ← getElem_range_zip l ho]
  exact List.getElem_mem _

/-- A list sum over the list indexed by `range` is a sum over the indices. -/
theorem sum_range_zip {α : Type} (l : List α) (d : α) (F : ℕ × α → ℤ) :
    (((List.range l.length).zip l).map F).sum =
      ∑ o ∈ Finset.range l.length, F (o, l.getD o d) := by
  rw [← Fin.sum_univ_eq_sum_range (fun o => F (o, l.getD o d)), ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro o h₁ h₂
  simp only [List.getElem_map, List.getElem_ofFn]
  have ho : o < l.length := by simpa using h₂
  rw [getElem_range_zip l ho, getD_of_lt _ _ ho]

/-! ## Tables -/

/-- An entry of the prefix sums: the start plus the weights of the first `m` bins. -/
theorem sv_prefixValues (w : List Signed) : ∀ (bins : List ℕ) (t : Signed) (m : ℕ),
    m ≤ bins.length → sv ((prefixValues w t bins).getD m (0, 0)) =
      sv t + ∑ i ∈ Finset.range m, sv (w.getD (bins.getD i 0) (0, 0))
  | [], t, m, hm => by
    rw [List.length_nil, Nat.le_zero] at hm
    subst hm
    simp [prefixValues]
  | b :: bs, t, 0, _ => by simp [prefixValues]
  | b :: bs, t, m + 1, hm => by
    simp only [prefixValues, List.getD_cons_succ]
    rw [sv_prefixValues w bs _ m (by simpa using hm), sv_sadd, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- The prefix sums have one entry more than the bins. -/
theorem length_prefixValues (w : List Signed) : ∀ (bins : List ℕ) (t : Signed),
    (prefixValues w t bins).length = bins.length + 1
  | [], _ => rfl
  | _ :: bs, t => by simp [prefixValues, length_prefixValues w bs]

/-- The rows of an elimination step. -/
theorem getD_elimStep (cfg : List RayCfg) (tab : List (List Signed)) (c p ρ : ℕ)
    (hp : p < tab.length) : (elimStep cfg tab c p).getD ρ [] =
      if ρ = p then ((List.range (tab.getD p []).length).zip (tab.getD p [])).map
        (fun ov => sadd ov.2 (bestCompat cfg tab c p ov.1)) else tab.getD ρ [] := by
  unfold elimStep
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h₁ h₂ h₂
  · simp [hp]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rw [List.getD_eq_getElem?_getD]

/-- An elimination step keeps the number of rows. -/
theorem length_elimStep (cfg : List RayCfg) (tab : List (List Signed)) (c p : ℕ) :
    (elimStep cfg tab c p).length = tab.length := by
  simp [elimStep]

/-! ## The elimination invariant -/

section Invariant

variable (R : ℕ) (cfg : List RayCfg) (m : ℕ → ℕ)

/-- The table has a row of the right length for every ray, and the alive rays' entries at the
choice sum to at least `base`. -/
def ElimInv (base : ℤ) (tab : List (List Signed)) (dead : List ℕ) : Prop :=
  tab.length = R ∧ (∀ ρ < R, (tab.getD ρ []).length = (cfg.getD ρ noCfg).bins.length + 1) ∧
    base ≤ ∑ ρ ∈ Finset.range R, if ρ ∈ dead then 0 else sv ((tab.getD ρ []).getD (m ρ) (0, 0))

variable {R cfg m}

/-- One elimination step keeps the invariant. -/
theorem ElimInv.step {conflicts : List (ℕ × ℕ × ℕ)}
    (hm : ∀ ρ, m ρ ≤ (cfg.getD ρ noCfg).bins.length)
    (hfeas : ∀ cf ∈ conflicts, 0 < m cf.1 → 0 < m cf.2.1 →
      m cf.1 + m cf.2.1 + 2 * level ≤ (cfg.getD cf.1 noCfg).top + (cfg.getD cf.2.1 noCfg).top + 1)
    {base : ℤ} {tab : List (List Signed)} {dead : List ℕ} {c p : ℕ}
    (hinv : ElimInv R cfg m base tab dead) (hc : c < R) (hp : p < R) (hcp : c ≠ p)
    (hcd : c ∉ dead) (hpd : p ∉ dead)
    (hcf : ∃ cf ∈ conflicts, (cf.1 = c ∧ cf.2.1 = p) ∨ (cf.1 = p ∧ cf.2.1 = c)) :
    ElimInv R cfg m base (elimStep cfg tab c p) (c :: dead) := by
  obtain ⟨hlen, hrow, hbase⟩ := hinv
  have hpt : p < tab.length := hlen ▸ hp
  refine ⟨by rw [length_elimStep, hlen], fun ρ hρ => ?_, ?_⟩
  · rw [getD_elimStep cfg tab c p ρ hpt]
    split_ifs with h
    · subst h
      rw [List.length_map, List.length_zip, List.length_range, min_self]
      exact hrow _ hρ
    · exact hrow ρ hρ
  -- the best compatible option of `c` bounds its entry at the choice
  have hcompat : compat cfg c (m c) p (m p) = true := by
    unfold compat
    rw [show (⟨0, [], 0⟩ : RayCfg) = noCfg from rfl]
    simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
    by_cases h₁ : m c = 0
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : m p = 0
    · exact Or.inl (Or.inr h₂)
    refine Or.inr ?_
    obtain ⟨cf, hcf, h | h⟩ := hcf
    · have := hfeas cf hcf (by rw [h.1]; omega) (by rw [h.2]; omega)
      rw [h.1, h.2] at this
      exact this
    · have := hfeas cf hcf (by rw [h.1]; omega) (by rw [h.2]; omega)
      rw [h.1, h.2] at this
      omega
  have hbest : sv ((tab.getD c []).getD (m c) (0, 0)) ≤
      sv (bestCompat cfg tab c p (m p)) := by
    have hmc : m c < (tab.getD c []).length := by rw [hrow c hc]; exact Nat.lt_succ_of_le (hm c)
    exact (foldl_cond_smax_ge (fun o => compat cfg c o p (m p)) _ _).2 _
      (mem_range_zip _ _ hmc) hcompat
  have hmp : m p < (tab.getD p []).length := by rw [hrow p hp]; exact Nat.lt_succ_of_le (hm p)
  have hnew : (((List.range (tab.getD p []).length).zip (tab.getD p [])).map
      (fun ov => sadd ov.2 (bestCompat cfg tab c p ov.1))).getD (m p) (0, 0) =
      sadd ((tab.getD p []).getD (m p) (0, 0)) (bestCompat cfg tab c p (m p)) := by
    rw [getD_of_lt _ _ (by simpa using hmp), List.getElem_map, getElem_range_zip _ hmp,
      getD_of_lt _ _ hmp]
  -- compare the two sums term by term
  refine hbase.trans ?_
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add c p hcp]
  · simp only [List.mem_cons, ↓reduceIte, hcd, getD_elimStep cfg tab c p _ hpt, hpd, or_false,
      hcp.symm, hnew, sv_sadd]
    linarith
  · intro ρ _ hρ
    simp only [List.mem_cons, getD_elimStep cfg tab c p _ hpt, hρ.1, hρ.2, false_or, ↓reduceIte]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr hc) h
  · intro h
    exact absurd (Finset.mem_range.mpr hp) h

/-- The whole elimination keeps the invariant. -/
theorem ElimInv.fold {conflicts : List (ℕ × ℕ × ℕ)}
    (hm : ∀ ρ, m ρ ≤ (cfg.getD ρ noCfg).bins.length)
    (hfeas : ∀ cf ∈ conflicts, 0 < m cf.1 → 0 < m cf.2.1 →
      m cf.1 + m cf.2.1 + 2 * level ≤ (cfg.getD cf.1 noCfg).top + (cfg.getD cf.2.1 noCfg).top + 1)
    {base : ℤ} : ∀ (es : List (ℕ × ℕ)) (tab : List (List Signed)) (dead : List ℕ),
      elimOK R conflicts dead es = true → ElimInv R cfg m base tab dead →
      ElimInv R cfg m base (es.foldl (fun t e => elimStep cfg t e.1 e.2) tab)
        ((es.map Prod.fst).reverse ++ dead)
  | [], tab, dead, _, hinv => by simpa using hinv
  | e :: es, tab, dead, hok, hinv => by
    simp only [elimOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨hc, hp⟩, hcp⟩, hcd⟩, hpd⟩, hcf⟩, hrest⟩ := hok
    have hcf' : ∃ cf ∈ conflicts, (cf.1 = e.1 ∧ cf.2.1 = e.2) ∨ (cf.1 = e.2 ∧ cf.2.1 = e.1) := by
      simpa [List.any_eq_true, Nat.beq_eq] using hcf
    have hstep := hinv.step hm hfeas (Nat.blt_eq.mp hc) (Nat.blt_eq.mp hp)
      (Nat.ne_of_beq_eq_false hcp) (by simpa using hcd) (by simpa using hpd) hcf'
    have := ElimInv.fold hm hfeas es _ _ hrest hstep
    simpa using this

end Invariant

/-- The configuration value, as a sum over the rays still alive of their row maxima. -/
theorem sv_configValue_foldl (q : ℕ → Bool) (g : List Signed → Signed) :
    ∀ (L : List (ℕ × List Signed)) (init : Signed),
      sv (L.foldl (fun acc rt => cond (q rt.1) acc (sadd acc (g rt.2))) init) =
        sv init + (L.map fun rt => if q rt.1 = true then 0 else sv (g rt.2)).sum
  | [], init => by simp
  | rt :: L, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [sv_configValue_foldl q g L]
    cases h : q rt.1
    · simp [sv_sadd]
      ring
    · simp

/-- **Configuration values.** Every choice of top segments that respects the witnessed
conflicts has weight sum at most the configuration value. -/
theorem Cell.configValue_sound (c : Cell) {cfg : List RayCfg}
    (hlen : cfg.length = c.rays.length)
    (helim : elimOK c.rays.length c.conflicts [] c.elim = true) {m : ℕ → ℕ}
    (hm : ∀ ρ, m ρ ≤ (cfg.getD ρ noCfg).bins.length)
    (hfeas : ∀ cf ∈ c.conflicts, 0 < m cf.1 → 0 < m cf.2.1 →
      m cf.1 + m cf.2.1 + 2 * level ≤ (cfg.getD cf.1 noCfg).top + (cfg.getD cf.2.1 noCfg).top + 1) :
    ∑ ρ ∈ Finset.range c.rays.length, ∑ i ∈ Finset.range (m ρ),
      sv ((c.weights.getD (c.rays.getD ρ noRay).group []).getD
        ((cfg.getD ρ noCfg).bins.getD i 0) (0, 0)) ≤ sv (c.configValue cfg) := by
  set R := c.rays.length
  set tab₀ := (c.rays.zip cfg).map (fun rr =>
    prefixValues (c.weights.getD rr.1.group []) (0, 0) rr.2.bins) with htab₀
  have hrow₀ (ρ : ℕ) (hρ : ρ < R) : tab₀.getD ρ [] =
      prefixValues (c.weights.getD (c.rays.getD ρ noRay).group []) (0, 0)
        (cfg.getD ρ noCfg).bins := by
    have hρ' : ρ < c.rays.length := hρ
    have hρc : ρ < cfg.length := by rw [hlen]; exact hρ
    have hz : ρ < tab₀.length := by simp [tab₀, hρ', hρc]
    rw [getD_of_lt _ _ hz]
    simp only [tab₀, List.getElem_map, List.getElem_zip]
    rw [getD_of_lt _ _ hρ', getD_of_lt _ _ hρc]
  have hinv₀ : ElimInv R cfg m (∑ ρ ∈ Finset.range R, ∑ i ∈ Finset.range (m ρ),
      sv ((c.weights.getD (c.rays.getD ρ noRay).group []).getD
        ((cfg.getD ρ noCfg).bins.getD i 0) (0, 0))) tab₀ [] := by
    refine ⟨by simp [tab₀, hlen, R], fun ρ hρ => by rw [hrow₀ ρ hρ, length_prefixValues], ?_⟩
    refine le_of_eq (Finset.sum_congr rfl fun ρ hρ => ?_)
    rw [ite_eq_right List.not_mem_nil, hrow₀ ρ (Finset.mem_range.mp hρ),
      sv_prefixValues _ _ _ _ (hm ρ)]
    simp [sv]
  obtain ⟨hlen', hrow', hbase⟩ := ElimInv.fold hm hfeas c.elim tab₀ [] helim hinv₀
  set tab := c.elim.foldl (fun t e => elimStep cfg t e.1 e.2) tab₀ with htab
  refine hbase.trans ?_
  dsimp only [Cell.configValue]
  rw [← htab₀, ← htab, sv_configValue_foldl (fun ρ => c.elim.any fun e => Nat.beq e.1 ρ) listMax,
    sv, sum_range_zip tab [] _, hlen']
  simp only [Nat.cast_zero, sub_zero, zero_add]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  have hmem : (ρ ∈ (c.elim.map Prod.fst).reverse ++ []) ↔
      (c.elim.any fun e => Nat.beq e.1 ρ) = true := by
    rw [List.append_nil, List.mem_reverse, List.mem_map, List.any_eq_true]
    simp only [Nat.beq_eq]
  by_cases h : (c.elim.any fun e => Nat.beq e.1 ρ) = true
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hmem.mp h')), ite_eq_right h]
    apply le_listMax
    have hmρ : m ρ < (tab.getD ρ []).length := by
      rw [hrow' ρ (Finset.mem_range.mp hρ)]
      exact Nat.lt_succ_of_le (hm ρ)
    rw [getD_of_lt _ _ hmρ]
    exact List.getElem_mem _

end Erdos361.Certificates.Cert8A
