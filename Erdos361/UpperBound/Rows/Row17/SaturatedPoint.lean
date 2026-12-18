module

public import Erdos361.Certificates.Row17Saturated.Physical
public import Erdos361.Certificates.Row17Saturated.Supports
public import Erdos361.UpperBound.Rows.Row17.SaturatedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Apply the normalized small-order duals to an actual label profile -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row17

variable {k : ℕ}


open Shared Certificates.Row17Saturated

private noncomputable def point (z m : Fin k → ℝ) (Z s : ℝ) (i : Coord k) : ℝ :=
  if h : i.val < k then z ⟨i.val, h⟩
  else if h' : i.val < 2 * k then m ⟨i.val - k, by omega⟩
  else if i = zero then Z else s

@[simp] private theorem point_least (z m : Fin k → ℝ) (Z s : ℝ) (i : Fin k) :
    point z m Z s (least i) = z i := by simp [point, least, i.isLt]

@[simp] private theorem point_mass (z m : Fin k → ℝ) (Z s : ℝ) (i : Fin k) :
    point z m Z s (mass i) = m i := by
  have hi := i.isLt
  simp [point, mass, show ¬ k + i.val < k by omega, show k + i.val < 2 * k by omega]

@[simp] private theorem point_zero (z m : Fin k → ℝ) (Z s : ℝ) : point z m Z s zero = Z := by
  simp [point, zero, show ¬ 2 * k < k by omega]

@[simp] private theorem point_cutoff (z m : Fin k → ℝ) (Z s : ℝ) : point z m Z s cutoff = s := by
  have h : (cutoff : Coord k) ≠ zero := by intro hc; have := congrArg Fin.val hc; simp [cutoff, zero] at this
  simp [point, cutoff, zero, show ¬ 2 * k + 1 < k by omega, show ¬ 2 * k + 1 < 2 * k by omega]

private theorem point_box {z m : Fin k → ℝ} {Z s : ℝ} {phase : Phase k}
    (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 1 / 2) (hZ₀ : 0 ≤ Z) (hZ₁ : Z ≤ s)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ s) (hm : ∀ i, 0 ≤ m i ∧ m i ≤ s)
    (habsent : ∀ i, phase i = 0 → m i = 0) :
    ∀ i, (lower6 i : ℝ) ≤ 6 * point z m Z s i ∧ 6 * point z m Z s i ≤ (upper6 phase i : ℝ) := by
  intro i
  by_cases h₁ : i.val < k
  · obtain ⟨t, rfl⟩ : ∃ j : Fin k, least j = i := ⟨⟨i.val, h₁⟩, Fin.ext rfl⟩
    have hcut : least t ≠ (cutoff : Coord k) := by
      intro h; have hv := congrArg Fin.val h; simp [least, cutoff] at hv; omega
    rw [point_least, show lower6 (least t) = 0 by simp [lower6, hcut],
      show upper6 phase (least t) = 3 by simp [upper6, least, show ¬ k ≤ t.val by omega]]
    norm_num
    constructor <;> linarith [(hz t).1, (hz t).2]
  by_cases h₂ : i.val < 2 * k
  · obtain ⟨t, rfl⟩ : ∃ j : Fin k, mass j = i :=
      ⟨⟨i.val - k, by omega⟩, Fin.ext (by simp [mass]; omega)⟩
    have hcut : mass t ≠ (cutoff : Coord k) := by
      intro h; have hv := congrArg Fin.val h; simp [mass, cutoff] at hv; omega
    have ht : k + t.val < 2 * k := by omega
    rw [point_mass, show lower6 (mass t) = 0 by simp [lower6, hcut]]
    by_cases h₀ : phase t = 0
    · rw [show upper6 phase (mass t) = 0 by simp [upper6, mass, ht, h₀], habsent t h₀]
      norm_num
    · rw [show upper6 phase (mass t) = 3 by simp [upper6, mass, ht, h₀]]
      norm_num
      constructor <;> linarith [(hm t).1, (hm t).2]
  rcases (show i = zero ∨ i = cutoff by
    have hv := i.isLt
    rcases (show i.val = 2 * k ∨ i.val = 2 * k + 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)) with rfl | rfl
  · have hcut : (zero : Coord k) ≠ cutoff := by
      intro h; have hv := congrArg Fin.val h; simp [zero, cutoff] at hv
    rw [point_zero, show lower6 (zero : Coord k) = 0 by simp [lower6, hcut],
      show upper6 phase zero = 3 by simp [upper6, zero]]
    norm_num
    constructor <;> linarith
  · rw [point_cutoff, show lower6 (cutoff : Coord k) = 2 by simp [lower6],
      show upper6 phase cutoff = 3 by simp [upper6, cutoff]]
    norm_num
    constructor <;> linarith

private theorem objective_point (e : ℕ) (z m : Fin k → ℝ) (Z s : ℝ) :
    dot (point z m Z s) (objective e) = (14 - 6 * (e : ℝ)) * s - 14 * Z + 14 * ∑ i, m i := by
  classical
  let emb : Fin k ↪ Coord k := ⟨mass, fun _ _ h => Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp [mass] at hv
    omega)⟩
  let M := Finset.univ.map emb
  have hcz : (cutoff : Coord k) ≠ zero := by
    intro h; have hv := congrArg Fin.val h; simp [cutoff, zero] at hv
  have hhigh (i : Coord k) (hi : i ∈ M) : k ≤ i.val ∧ i.val < 2 * k := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    change k ≤ k + j.val ∧ k + j.val < 2 * k
    omega
  have hzM : (zero : Coord k) ∉ M := fun h => by have := (hhigh zero h).2; simp [zero] at this
  have hcM : (cutoff : Coord k) ∉ M := fun h => by have := (hhigh cutoff h).2; simp [cutoff] at this
  have hcMz : (cutoff : Coord k) ∉ insert zero M := by simpa [hcz] using hcM
  let f := fun i : Coord k => (objective e i : ℝ) * point z m Z s i
  have hf (i : Coord k) (hi : i ∉ insert cutoff (insert zero M)) : f i = 0 := by
    have hge : ¬ k ≤ i.val := by
      intro h
      have hj : i.val < 2 * k := by
        have hi' := i.isLt
        by_contra! hbad
        rcases (show i.val = 2 * k ∨ i.val = 2 * k + 1 by omega) with hb | hb
        · have hEq : i = zero := Fin.ext hb
          exact hi (by simp [hEq])
        · have hEq : i = cutoff := Fin.ext hb
          exact hi (by simp [hEq])
      have hz : emb ⟨i.val - k, by omega⟩ = i := Fin.ext (by change k + (i.val - k) = i.val; omega)
      exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, by simp, hz⟩)))
    have hcut : i ≠ cutoff := fun he => hi (by simp [he])
    have hz : i ≠ zero := fun he => hi (by simp [he])
    simp [f, objective, hcut, hz, hge]
  change (∑ i, f i) = _
  rw [← Finset.sum_subset (Finset.subset_univ (insert cutoff (insert zero M))) (fun i _ hi => hf i hi),
    Finset.sum_insert hcMz, Finset.sum_insert hzM]
  have hfM (i : Coord k) (hi : i ∈ M) : (objective e i : ℝ) = 14 := by
    have hc : i ≠ cutoff := fun hh => hcM (hh ▸ hi)
    have hz : i ≠ zero := fun hh => hzM (hh ▸ hi)
    simp [objective, hc, hz, (hhigh i hi).1]
  have hsum : ∑ i ∈ M, f i = 14 * ∑ i, m i := by
    calc ∑ i ∈ M, f i = ∑ i ∈ M, 14 * point z m Z s i :=
          Finset.sum_congr rfl (fun i hi => by simp only [f, hfM i hi])
      _ = _ := by
        rw [← Finset.mul_sum]
        dsimp only [M]
        rw [Finset.sum_map]
        change 14 * (∑ i, point z m Z s (mass i)) = 14 * ∑ i, m i
        simp only [point_mass]
  rw [hsum]
  simp [f, objective, hcz.symm]
  ring

/-- A normalized context and a checked table bound the profile under the corresponding half tails. -/
theorem saturated_context_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {ctx : Context k} {table : Array (Cert k)}
    (hP : StandingProfile U S P a) (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 1 / 2)
    (he : 0 < ctx.order) (hctx : ContextFacts ctx) (hcheck : TableOK ctx table)
    (f : ZMod ctx.order ≃+ ZMod ctx.order)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod ctx.order) = f ctx.target)
    (htail : ∀ c ∈ supportSet ctx, LabelTail U S ctx.order (f c) (1 / 2)) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  classical
  have hs : 0 ≤ s := by linarith
  let : NeZero ctx.order := ⟨he.ne'⟩
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs ctx.order
  let r (i : Fin k) := f (ctx.label i)
  let m (i : Fin k) := μ (r i)
  let z (i : Fin k) := if 0 < m i then lam (r i) else 0
  let Z := s - μ 0
  let H (i : Fin k) := (ctx.arity i : ℝ) * z i
  let phase (i : Fin k) : Fin 4 :=
    if 0 < m i then if H i + s ≤ 1 then 1 else if H i ≤ 1 then 2 else 3 else 0
  let x := point z m Z s
  have hzero : μ 0 ≤ s := by
    have hw := labelMass_le_width he hP hs hL (0 : ZMod ctx.order)
    exact hw.trans (max_le hs (by linarith))
  have hm (i : Fin k) : 0 ≤ m i ∧ m i ≤ s := ⟨labelMass_nonneg hL _,
    (labelMass_le_width he hP hs hL (r i)).trans (max_le hs (by linarith))⟩
  have hz (i : Fin k) : 0 ≤ z i ∧ z i ≤ s := by
    by_cases h : 0 < m i
    · have hp := labelPacking he hP hs hL h
      simpa [z, h] using (show 0 ≤ lam (r i) ∧ lam (r i) ≤ s from ⟨ha.trans hp.2, by linarith⟩)
    · simp [z, h, hs]
  have habsent (i : Fin k) (hp : phase i = 0) : m i = 0 := by
    by_cases hm' : 0 < m i
    · simp only [phase, hm', ite_true] at hp
      split_ifs at hp <;> contradiction
    · exact le_antisymm (le_of_not_gt hm') (hm i).1
  have hactive (i : Fin k) (hp : phase i ≠ 0) : 0 < m i := by
    by_contra! hm'
    exact hp (by simp [phase, not_lt_of_ge hm'])
  have hpure (i : Fin k) : ctx.arity i • r i = f ctx.target := by
    change ctx.arity i • f (ctx.label i) = f ctx.target
    rw [← map_nsmul, (hctx.2.2.2 i).2]
  have hphysical : Physical ctx phase x := by
    constructor
    · simpa [x] using hs₀
    · simpa [x] using hs₁
    · simp [x, Z, labelMass_nonneg hL]
    · intro i hi
      have hp := hactive i hi
      have hpack := (labelPacking he hP hs hL hp).1
      simp [x, z, hp, m]
      linarith
    · intro c hc word htarget hph
      let letters (j : Fin word.length) := r word[j.val]
      have hphase (j : Fin word.length) : 0 < μ (letters j) := hactive _ (hph _ (List.get_mem _ _))
      have hnat : ((c : ZMod ctx.order) + ∑ j : Fin word.length, (ctx.label word[j.val] : ZMod ctx.order)) =
          ctx.target := by
        rw [← List.sum_ofFn, show List.ofFn (fun j : Fin word.length => (ctx.label word[j.val] : ZMod ctx.order)) =
          (word.map ctx.label).map (fun a : ℕ => (a : ZMod ctx.order)) by
            rw [List.map_map]
            exact List.ofFn_getElem_eq_map word (fun i => (ctx.label i : ZMod ctx.order))]
        rw [← Nat.cast_list_sum, ← Nat.cast_add, ← ZMod.natCast_mod, htarget]
      have hword : f (c : ZMod ctx.order) + ∑ j, letters j = f ctx.target := by
        change f (c : ZMod ctx.order) + ∑ j : Fin word.length, f (ctx.label word[j.val]) = _
        rw [← map_sum, ← map_add, hnat]
      have hc' : (c : ZMod ctx.order) ∈ supportSet ctx := by
        simp only [supportSet, List.mem_toFinset, List.mem_map]
        exact ⟨c, hc, rfl⟩
      have hw := saturated_word_cost hP hL hb (htail _ hc') letters hphase hword
      simp only [x, point_least]
      rw [← List.ofFn_getElem_eq_map word z, List.sum_ofFn]
      refine hw.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      simp [z, hphase i, letters, m]
    · exact fun i => (hctx.2.2.2 i).1
    · intro i hi
      have hp := hactive i (by simp [hi])
      simp only [phase, hp, ite_true] at hi
      split_ifs at hi with h₁ h₂ <;> simp_all [x, H]
    · intro i hi
      have hp := hactive i (by simp [hi])
      simp only [phase, hp, ite_true] at hi
      split_ifs at hi with h₁ h₂ <;> simp_all [x, H]
      linarith
    · intro i hi
      have hp := hactive i (by simp [hi])
      simp only [phase, hp, ite_true] at hi
      split_ifs at hi with h₁ h₂ <;> simp_all [x, H]
      linarith
    · intro i hi
      have hp := hactive i hi
      have href := saturated_zero_reflection hP hL he hs hb hp (hpure i)
      simpa [x, Z, z, hp] using href
    · intro i hi
      have hp := hactive i hi
      have hc := saturated_early_charge hP hL he hs hb hp
        (show 1 ≤ ctx.arity i from le_trans (by decide) (hctx.2.2.2 i).1) (hpure i)
      simpa [x, z, m, Z, hp] using hc
  have hbox := point_box hs₀ hs₁ (sub_nonneg.mpr hzero) (sub_le_self s (labelMass_nonneg hL 0)) hz hm habsent
  have hdual := physical_bound hcheck hphysical hbox
  change dot (point z m Z s) _ + (ctx.order : ℝ) ≤ 0 at hdual
  rw [objective_point] at hdual
  let em : Fin k ↪ ZMod ctx.order := ⟨r, fun i j hh => hctx.2.1 i j (f.injective hh)⟩
  let F := Finset.univ.map em
  have hzF : (0 : ZMod ctx.order) ∉ F := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp h
    change f (ctx.label i) = 0 at hi
    exact hctx.1 i (f.injective (hi.trans f.map_zero.symm))
  have hμF (u : ZMod ctx.order) (hu : u ∉ insert 0 F) : μ u = 0 := by
    by_contra! h
    have hpos : 0 < μ u := lt_of_le_of_ne (labelMass_nonneg hL _) (Ne.symm h)
    have huz : f.symm u ≠ 0 := by
      intro h'
      exact hu (Finset.mem_insert.mpr (Or.inl (by simpa using congrArg f h')))
    have helig (c : ZMod ctx.order) (hc : c ∈ supportSet ctx) : c + f.symm u ≠ ctx.target := by
      intro hbad
      have hword : f c + ∑ _i : Fin 1, u = f ctx.target := by
        simpa only [map_add, AddEquiv.apply_symm_apply, Fin.sum_univ_one] using congrArg f hbad
      have hcost := saturated_word_cost hP hL hb (htail _ hc) (fun _ : Fin 1 => u) (fun _ => hpos) hword
      simp only [Fin.sum_univ_one] at hcost
      linarith [(labelPacking he hP hs hL hpos).1]
    obtain ⟨i, hi⟩ := hctx.2.2.1 (f.symm u) huz helig
    have heq : em i = u := by change f (ctx.label i) = u; rw [hi, AddEquiv.apply_symm_apply]
    exact hu (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, by simp, heq⟩))
  have hmass := sum_labelMass hP.toIsProfile hL
  rw [← Finset.sum_subset (Finset.subset_univ (insert 0 F)) (fun u _ hu => hμF u hu),
    Finset.sum_insert hzF, Finset.sum_map] at hmass
  change μ 0 + ∑ i, m i = (ctx.order : ℝ) * P s at hmass
  have he' : (0 : ℝ) < ctx.order := by exact_mod_cast he
  apply le_of_mul_le_mul_left ?_ he'
  dsimp [Z] at hdual
  nlinarith only [hdual, hmass]

end Erdos361.Row17
